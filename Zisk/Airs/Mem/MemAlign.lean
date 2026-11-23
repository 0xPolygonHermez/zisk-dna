import Mathlib.Tactic.IntervalCases
import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.Permutation
import PilLean.Std.Fixed
import PilLean.Utils.ZMod
import PilLean.Utils.ByteRuns
import Zisk.Airs.Mem.Mem
import Zisk.OperationChannel
import Zisk.Airs.Mem.MemAlignRom
import Zisk.Airs.DualRange

/-!
# MemAlign

MemAlign proves the memory accesses that are not an aligned word: a width of 1, 2 or 4 bytes, or a
word at an offset in its word. It proves each from aligned accesses to the one or two words it
touches, which Mem proves, by running one of the four programs of its ROM (`Zisk.MemAlignRom`):

* `RV`: read the word (`R`), then give the value (`V`);
* `RWV`: read the word, write it back with the value in it (`W`), then give the value;
* `RVR`: read the first word, give the value, read the second;
* `RWVWR`: read and write the first word, give the value, write and read the second.

A row is one line of a program. It holds the 8 bytes `reg` of a word: the word read or written on
an aligned line, the bytes of the access on the value line. The ROM's selectors say which bytes a
line passes on: an `R` or `W` line of the first word (`sel_up_to_down`) to the line after it, one
of the second word (`sel_down_to_up`) to the line before it. Reads and the value are at the
access's step, writes one step later.

On the memory bus, an aligned line pulls its word, `[op, addr * 8, step, 8, ...value]`, which Mem
pushes, and the value line pushes the access, `[op, addr * 8 + offset, step, width, ...value]`,
which Main pulls: the multiplicity is `is_non_aligned_op - is_aligned_op`.

What it proves (`MemAlignSpec`): an instance is a list of valid accesses (`AlignOp.Valid`). It
pushes their messages and pulls the words they read and write, up to order. A read's value is
the bytes of the words from its offset, zero past its width. A write leaves the bytes it writes,
the value modulo `256 ^ width`, in place of those it found, and the other bytes as they were.
The proof splits the trace into programs: each value row owns the aligned rows of its program
(`Lines.member`, `Lines.owner`, `Lines.owner_unique`). It reads each program's shape off the ROM
(`line_rv`, `line_rwv`, `line_rvr`, `line_rwvwr`).
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

namespace MemAlign

/-! Witness columns: `addr` (0), `offset` (1), `width` (2), `wr` (3), `pc` (4), `reset` (5),
`sel_up_to_down` (6), `sel_down_to_up` (7), `is_non_aligned_op` (8), `sel_w_lt8` (9),
`sel_w_lt4` (10), `sel_w_lt2` (11), `reg` (12–19), `sel` (20–27), `step` (28), `delta_addr` (29)
and `value` (30–31). -/

/-- `addr` -/
def addr (r : ℤ := 0) : Expr := .witness 0 r
/-- `offset` -/
def offset : Expr := .witness 1 0
/-- `width` -/
def width : Expr := .witness 2 0
/-- `wr` -/
def wr (r : ℤ := 0) : Expr := .witness 3 r
/-- `pc` -/
def pc (r : ℤ := 0) : Expr := .witness 4 r
/-- `reset` -/
def reset : Expr := .witness 5 0
/-- `sel_up_to_down` -/
def upToDown (r : ℤ := 0) : Expr := .witness 6 r
/-- `sel_down_to_up` -/
def downToUp (r : ℤ := 0) : Expr := .witness 7 r
/-- `is_non_aligned_op` -/
def nonAligned : Expr := .witness 8 0
/-- `sel_w_lt8` -/
def wlt8 : Expr := .witness 9 0
/-- `sel_w_lt4` -/
def wlt4 : Expr := .witness 10 0
/-- `sel_w_lt2` -/
def wlt2 : Expr := .witness 11 0
/-- `reg[j]` -/
def reg (j : ℕ) (r : ℤ := 0) : Expr := .witness (12 + j) r
/-- `sel[j]` -/
def sel (j : ℕ) : Expr := .witness (20 + j) 0
/-- `step` -/
def step (r : ℤ := 0) : Expr := .witness 28 r
/-- `delta_addr` -/
def deltaAddr : Expr := .witness 29 0
/-- `value[k]` -/
def value (k : ℕ) : Expr := .witness (30 + k) 0

/-- `get_L1()` -/
def L1 : Expr := .fixed 0 0

/-- `x * (1 - x) === 0` -/
def boolean (x : Expr) : Expr := x * (1 - x)

/-- `(reg[j]' - reg[j]) * sel[j] * sel_up_to_down === 0`: an aligned line of the first word passes
its selected bytes on to the next line. -/
def copyDown (j : ℕ) : Expr := (reg j 1 - reg j) * sel j * upToDown

/-- `('reg[j] - reg[j]) * sel[j] * sel_down_to_up === 0`: an aligned line of the second word takes
its selected bytes from the line before. -/
def copyUp (j : ℕ) : Expr := (reg j (-1) - reg j) * sel j * downToUp

/-- `aligned_wr = wr * (sel_up_to_down + sel_down_to_up)`: an aligned write, one step later. -/
def alignedWr (r : ℤ := 0) : Expr := wr r * (upToDown r + downToUp r)

/-- `(1 - reset) * ((step - aligned_wr) - ('step - 'aligned_wr)) === 0` -/
def stepConst : Expr := (1 - reset) * ((step - alignedWr) - (step (-1) - alignedWr (-1)))

/-- `L1 * pc === 0`: the trace starts with a program. -/
def firstPc : Expr := L1 * pc

/-- `flags`: the selectors, packed as the ROM packs them. -/
def flags : Expr :=
  sel 0 + 2 * sel 1 + 4 * sel 2 + 8 * sel 3 + 16 * sel 4 + 32 * sel 5 + 64 * sel 6 + 128 * sel 7 +
    256 * wr + 512 * reset + 1024 * upToDown + 2048 * downToUp + 4096 * nonAligned +
    8192 * wlt8 + 16384 * wlt4 + 32768 * wlt2

/-- `delta_addr <== (addr - 'addr) * (1 - reset)` -/
def deltaAddrDef : Expr := deltaAddr - (addr - addr (-1)) * (1 - reset)

/-- `is_aligned_op = sel_up_to_down + sel_down_to_up` -/
def isAligned : Expr := upToDown + downToUp

/-- `aligned_val[k]`: the word in the registers, half `k`. -/
def alignedVal (k : ℕ) : Expr :=
  reg (4 * k) + 256 * reg (4 * k + 1) + 65536 * reg (4 * k + 2) + 16777216 * reg (4 * k + 3)

/-- The bytes `o .. o + 3` of the registers, around the word: `reg[(o + k) % 8]`. -/
def window (o : ℕ) : Expr :=
  reg (o % 8) + 256 * reg ((o + 1) % 8) + 65536 * reg ((o + 2) % 8) + 16777216 * reg ((o + 3) % 8)

/-- `non_aligned_val[k] = Σ_o sel[o] * window(o + 4k)`: the registers read from the offset the
value line selects. -/
def nonAlignedVal (k : ℕ) : Expr :=
  sel 0 * window (4 * k) + sel 1 * window (1 + 4 * k) + sel 2 * window (2 + 4 * k) +
    sel 3 * window (3 + 4 * k) + sel 4 * window (4 + 4 * k) + sel 5 * window (5 + 4 * k) +
    sel 6 * window (6 + 4 * k) + sel 7 * window (7 + 4 * k)

/-- `value[k] === is_non_aligned_op * non_aligned_val[k] + is_aligned_op * aligned_val[k]` -/
def valueDef (k : ℕ) : Expr := value k - (nonAligned * nonAlignedVal k + isAligned * alignedVal k)

/-- `vbyte[k] = Σ_o sel[o] * reg[(o + k) % 8]`: byte `k` of the value. -/
def vbyte (k : ℕ) : Expr :=
  sel 0 * reg (k % 8) + sel 1 * reg ((1 + k) % 8) + sel 2 * reg ((2 + k) % 8) +
    sel 3 * reg ((3 + k) % 8) + sel 4 * reg ((4 + k) % 8) + sel 5 * reg ((5 + k) % 8) +
    sel 6 * reg ((6 + k) % 8) + sel 7 * reg ((7 + k) % 8)

/-- `range_dual_byte(reg[j], reg[j + 1])` -/
def rangeRegs (j : ℕ) : BusTerm := rangeDualByte (reg j) (reg (j + 1))

/-- `lookup_assumes(MEMORY_ALIGN_ROM_ID, [pc, delta_pc, delta_addr, offset, width, flags])`, with
`delta_pc = pc' - pc`. -/
def readRom : BusTerm := memAlignRomLookup pc (pc 1 - pc) deltaAddr offset width flags

/-- `wr * (MEMORY_STORE_OP - MEMORY_LOAD_OP) + MEMORY_LOAD_OP` -/
def memOp : Expr := wr * ((MEMORY_STORE_OP : ℤ) - MEMORY_LOAD_OP) + (MEMORY_LOAD_OP : ℤ)

/-- `permutation(MEMORY_ID, [op, addr * 8 + offset, step, width, ...value],
sel: is_non_aligned_op - is_aligned_op)`: the value line pushes the access, an aligned line pulls
its word. -/
def access : BusTerm :=
  permutationProves MEMORY_BUS_ID [memOp, addr * 8 + offset, step, width, value 0, value 1]
    (nonAligned - isAligned)

end MemAlign

open MemAlign in
/-- ZisK's MemAlign, with its default `2¹⁰` rows. -/
def memAlignAir : Air where
  name := "MemAlign"
  N := 2 ^ 10
  witness := ["addr", "offset", "width", "wr", "pc", "reset", "sel_up_to_down", "sel_down_to_up",
    "is_non_aligned_op", "sel_w_lt8", "sel_w_lt4", "sel_w_lt2"] ++
    (List.range 8).map (s!"reg[{·}]") ++ (List.range 8).map (s!"sel[{·}]") ++
    ["step", "delta_addr", "value[0]", "value[1]"]
  fixed := [firstRow]
  constraints :=
    (List.range 8).map copyDown ++ (List.range 8).map copyUp ++ [stepConst, firstPc] ++
    (List.range 8).map (fun j => boolean (sel j)) ++
    [boolean wr, boolean reset, boolean upToDown, boolean downToUp, boolean nonAligned,
      boolean wlt8, boolean wlt4, boolean wlt2, deltaAddrDef, valueDef 0, valueDef 1,
      wlt8 * value 1, wlt4 * vbyte 3, wlt4 * vbyte 2, wlt2 * vbyte 1]
  busTerms := [rangeRegs 0, rangeRegs 2, rangeRegs 4, rangeRegs 6, readRom, access]

/-! ## What MemAlign proves

An *align op* is one access MemAlign proves: a read or a write of `width` bytes at byte `offset` of
the word at address `addr`, at `step`, with the `value` it pushes. It reads `before`, the 16 bytes
of the words `addr` and `addr + 1` (the second only if the access reaches it), and leaves `after`
there.
-/

section
variable {p : ℕ}

/-- An access MemAlign proves. -/
structure AlignOp (p : ℕ) where
  /-- Whether it writes. -/
  write : Bool
  /-- The address of the first word it touches. -/
  addr : ZMod p
  /-- The byte of that word it starts at. -/
  offset : ℕ
  /-- The bytes it reads or writes: 1, 2, 4 or 8. -/
  width : ℕ
  /-- The step of the access. -/
  step : ZMod p
  /-- The value it pushes, in two 32-bit limbs. -/
  value : ZMod p × ZMod p
  /-- The 16 bytes of the words `addr` and `addr + 1` before the access, little-endian. -/
  before : ℕ
  /-- The 16 bytes after it. -/
  after : ℕ

namespace AlignOp

/-- Whether the access reaches the second word. -/
def twoWords (op : AlignOp p) : Prop := 8 < op.offset + op.width

/-- Whether an access reaches the second word is decidable. -/
instance (op : AlignOp p) : Decidable op.twoWords := by unfold twoWords; infer_instance

/-- A word in two 32-bit limbs. -/
def limbsOf (v : ℕ) : ZMod p × ZMod p := (((v % 2 ^ 32 : ℕ) : ZMod p), ((v / 2 ^ 32 : ℕ) : ZMod p))

/-- The op code of a read or a write. -/
def opCode (write : Bool) : ZMod p :=
  if write then (MEMORY_STORE_OP : ZMod p) else (MEMORY_LOAD_OP : ZMod p)

/-- An aligned access to word `a`, of the word `v`. -/
def wordMsg (write : Bool) (a step : ZMod p) (v : ℕ) : Array (ZMod p) :=
  #[opCode write, a * 8, step, 8, (limbsOf v).1, (limbsOf v).2]

/-- The access it proves, which it pushes: `[op, addr * 8 + offset, step, width, ...value]`. -/
def msg (op : AlignOp p) : Array (ZMod p) :=
  #[opCode op.write, op.addr * 8 + (op.offset : ZMod p), op.step, (op.width : ZMod p),
    op.value.1, op.value.2]

/-- The aligned accesses it pulls, in the order of its program: it reads each word it touches at
its step, and, if it writes, writes them one step later. -/
def wordMsgs (op : AlignOp p) : List (Array (ZMod p)) :=
  let r1 := wordMsg false op.addr op.step (op.before % 2 ^ 64)
  let w1 := wordMsg true op.addr (op.step + 1) (op.after % 2 ^ 64)
  let r2 := wordMsg false (op.addr + 1) op.step (op.before / 2 ^ 64)
  let w2 := wordMsg true (op.addr + 1) (op.step + 1) (op.after / 2 ^ 64)
  if op.twoWords then (if op.write then [r1, w1, w2, r2] else [r1, r2])
  else (if op.write then [r1, w1] else [r1])

/-- **What an access means.** Its offset is a byte of a word and its width one the ROM serves, not
an aligned word; it touches the bytes of one or two words; and its value is the bytes it reads, or
the bytes it writes in place of those it found. -/
structure Valid (op : AlignOp p) : Prop where
  /-- The offset is a byte of the word. -/
  offset : op.offset < 8
  /-- The width is 1, 2, 4 or 8 bytes. -/
  width : op.width = 1 ∨ op.width = 2 ∨ op.width = 4 ∨ op.width = 8
  /-- The access is not an aligned word. -/
  nonAligned : op.width < 8 ∨ op.offset ≠ 0
  /-- The access ends within the second word. -/
  reach : op.offset + op.width ≤ 16
  /-- Both limbs of the value are below `2³²`. -/
  value : op.value.1.val < 2 ^ 32 ∧ op.value.2.val < 2 ^ 32
  /-- The bytes before the access fit in the one or two words it touches. -/
  before : op.before < 2 ^ (if op.twoWords then 128 else 64)
  /-- The same for the bytes after it. -/
  after : op.after < 2 ^ (if op.twoWords then 128 else 64)
  /-- A read returns the `width` bytes from the offset, and leaves the words as they were. -/
  read : op.write = false →
    limbs op.value.1 op.value.2 = op.before / 256 ^ op.offset % 256 ^ op.width ∧
      op.after = op.before
  /-- A write replaces the `width` bytes from the offset with the low bytes of its value, and leaves
  the others as they were. -/
  written : op.write = true →
    op.after + op.before / 256 ^ op.offset % 256 ^ op.width * 256 ^ op.offset =
      op.before + limbs op.value.1 op.value.2 % 256 ^ op.width * 256 ^ op.offset

/-- **What an access means, on bytes.** An access is valid when it is a byte window of bytes:
its 16 (or 8) bytes before are `x` and after are `y`; its value is the 8 bytes `z`; on a read, `z`
holds the bytes of `x` from the offset, then zeros, and `y` is `x`; on a write, `y` holds the
bytes of `z` in the window and the bytes of `x` around it. -/
theorem valid_of_bytes (op : AlignOp p) {x y z : ℕ → ℕ} {n : ℕ}
    (hn : n = if op.twoWords then 16 else 8)
    (hx : ∀ k < n, x k < 256) (hy : ∀ k < n, y k < 256) (hz : ∀ t < 8, z t < 256)
    (hbefore : op.before = bytesN x n) (hafter : op.after = bytesN y n)
    (hoff : op.offset < 8) (hwid : op.width = 1 ∨ op.width = 2 ∨ op.width = 4 ∨ op.width = 8)
    (hna : op.width < 8 ∨ op.offset ≠ 0) (hreach : op.offset + op.width ≤ n)
    (hvb : op.value.1.val < 2 ^ 32 ∧ op.value.2.val < 2 ^ 32)
    (hval : limbs op.value.1 op.value.2 = bytesN z 8)
    (hread : op.write = false → (∀ t < op.width, z t = x (op.offset + t)) ∧
      (∀ t, op.width ≤ t → t < 8 → z t = 0) ∧ ∀ k < n, y k = x k)
    (hwritten : op.write = true → (∀ t < op.width, y (op.offset + t) = z t) ∧
      ∀ k < n, (k < op.offset ∨ op.offset + op.width ≤ k) → y k = x k) : op.Valid := by
  have hw8 : op.width ≤ 8 := by omega
  have hn16 : n ≤ 16 := by rw [hn]; split_ifs <;> norm_num
  have hpow (m : ℕ) : (256 : ℕ) ^ m = 2 ^ (8 * m) := by rw [pow_mul]; norm_num
  -- the low `w` bytes of the value
  have hzw : bytesN z 8 % 256 ^ op.width = bytesN z op.width := by
    have := bytesN_window (x := z) (o := 0) (w := op.width) hz (by omega)
    simpa using this
  refine ⟨hoff, hwid, hna, by omega, hvb, ?_, ?_, ?_, ?_⟩
  · rw [hbefore]
    have := bytesN_lt hx
    split_ifs at hn ⊢ <;> subst hn <;> [rw [show 128 = 8 * 16 by rfl, ← hpow];
      rw [show 64 = 8 * 8 by rfl, ← hpow]] <;> exact this
  · rw [hafter]
    have := bytesN_lt hy
    split_ifs at hn ⊢ <;> subst hn <;> [rw [show 128 = 8 * 16 by rfl, ← hpow];
      rw [show 64 = 8 * 8 by rfl, ← hpow]] <;> exact this
  · intro hr
    obtain ⟨hzx, hz0, hyx⟩ := hread hr
    refine ⟨?_, by rw [hafter, hbefore]; exact bytesN_congr hyx⟩
    -- the value is its low `w` bytes, the window of `x`
    have hz8 : bytesN z 8 = bytesN z op.width := by
      rw [show (8 : ℕ) = op.width + (8 - op.width) by omega, bytesN_split,
        bytesN_zeros (x := fun k => z (op.width + k)) (n := 8 - op.width)
          (fun k hk => hz0 _ (by omega) (by omega))]
      simp
    rw [hval, hbefore, bytesN_window hx hreach, hz8]
    exact bytesN_congr hzx
  · intro hw
    obtain ⟨hyz, hyx⟩ := hwritten hw
    rw [hafter, hbefore, bytesN_replace hx hreach hyx, hval, hzw,
      bytesN_congr (n := op.width) (fun t ht => hyz t ht)]

/-- `valid_of_bytes`, on an access given by its fields. -/
theorem valid_mk {write : Bool} {addr step : ZMod p} {offset width before after : ℕ}
    {value : ZMod p × ZMod p} {x y z : ℕ → ℕ} {n : ℕ}
    (hn : n = if 8 < offset + width then 16 else 8)
    (hx : ∀ k < n, x k < 256) (hy : ∀ k < n, y k < 256) (hz : ∀ t < 8, z t < 256)
    (hbefore : before = bytesN x n) (hafter : after = bytesN y n)
    (hoff : offset < 8) (hwid : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (hna : width < 8 ∨ offset ≠ 0) (hreach : offset + width ≤ n)
    (hvb : value.1.val < 2 ^ 32 ∧ value.2.val < 2 ^ 32)
    (hval : limbs value.1 value.2 = bytesN z 8)
    (hread : write = false → (∀ t < width, z t = x (offset + t)) ∧
      (∀ t, width ≤ t → t < 8 → z t = 0) ∧ ∀ k < n, y k = x k)
    (hwritten : write = true → (∀ t < width, y (offset + t) = z t) ∧
      ∀ k < n, (k < offset ∨ offset + width ≤ k) → y k = x k) :
    (⟨write, addr, offset, width, step, value, before, after⟩ : AlignOp p).Valid :=
  valid_of_bytes _ hn hx hy hz hbefore hafter hoff hwid hna hreach hvb hval hread hwritten

end AlignOp

end

/-! ## Reading a row -/

section
variable {p : ℕ} [Fact p.Prime]

/-- Row `i` is line `ℓ` of the ROM: its program counter, the step to the next row's, its address
step, offset and width, and its selectors are the line's, and its registers are bytes. -/
structure RowLine (inst : Instance (ZMod p)) (i ℓ : ℕ) : Prop where
  /-- `ℓ` is a line of the ROM. -/
  line : ℓ < MEM_ALIGN_ROM_SIZE
  /-- The row's `pc` is the line's. -/
  pc : inst.witness 4 i = (PC ℓ : ZMod p)
  /-- The next row's `pc` is the line's step `DELTA_PC` away. -/
  pcNext : inst.witness 4 (rowAt memAlignAir.N i 1) - inst.witness 4 i = (DELTA_PC ℓ : ZMod p)
  /-- The row's `delta_addr` is the line's. -/
  deltaAddr : inst.witness 29 i = (DELTA_ADDR ℓ : ZMod p)
  /-- The row's `offset` is the line's. -/
  offset : inst.witness 1 i = (OFFSET ℓ : ZMod p)
  /-- The row's `width` is the line's. -/
  width : inst.witness 2 i = (WIDTH ℓ : ZMod p)
  /-- The row's byte selectors `sel[j]` are the line's. -/
  sel : ∀ j < 8, inst.witness (20 + j) i = (selBit (memAlignLine ℓ) j : ZMod p)
  /-- The row's `wr` is the line's. -/
  wr : inst.witness 3 i = ((memAlignLine ℓ).wr : ZMod p)
  /-- The row's `reset` is the line's. -/
  reset : inst.witness 5 i = ((memAlignLine ℓ).reset : ZMod p)
  /-- The row's `sel_up_to_down` is the line's. -/
  upToDown : inst.witness 6 i = ((memAlignLine ℓ).upToDown : ZMod p)
  /-- The row's `sel_down_to_up` is the line's. -/
  downToUp : inst.witness 7 i = ((memAlignLine ℓ).downToUp : ZMod p)
  /-- The row's `is_non_aligned_op` is the line's. -/
  nonAligned : inst.witness 8 i = ((memAlignLine ℓ).nonAligned : ZMod p)
  /-- The row's `sel_w_lt8` is the line's. -/
  wlt8 : inst.witness 9 i = (wltOf (memAlignLine ℓ) (WIDTH ℓ) 8 : ZMod p)
  /-- The row's `sel_w_lt4` is the line's. -/
  wlt4 : inst.witness 10 i = (wltOf (memAlignLine ℓ) (WIDTH ℓ) 4 : ZMod p)
  /-- The row's `sel_w_lt2` is the line's. -/
  wlt2 : inst.witness 11 i = (wltOf (memAlignLine ℓ) (WIDTH ℓ) 2 : ZMod p)
  /-- The row's registers `reg[j]` are bytes. -/
  regs : ∀ j < 8, (inst.witness (12 + j) i).val < 2 ^ 8

/-- A bit of the field is the cast of its value, 0 or 1. -/
theorem bit_cast {x : ZMod p} (h : x = 0 ∨ x = 1) (hp : 1 < p) :
    x.val ≤ 1 ∧ x = ((x.val : ℕ) : ZMod p) := by
  have : Fact (1 < p) := ⟨hp⟩
  rcases h with rfl | rfl <;> simp [ZMod.val_one]

open MemAlign in
/-- **A row is a line of the ROM.** On every row of a MemAlign instance whose constraints hold and
whose lookups of the ROM and of bytes get their guarantees, the columns hold a line of the ROM. -/
theorem memAlignAir_rowLine {channels : Channels (ZMod p)}
    (h_rom : channels MEMORY_ALIGN_ROM_BUS_ID = memAlignRom.toRaw)
    (h_byte : channels DUAL_RANGE_BYTE_BUS_ID = dualByte.toRaw) (hp : 2 ^ 16 < p)
    {publics : ℕ → ZMod p} {inst : Instance (ZMod p)} {buses : List ℕ}
    (hc : memAlignAir.ConstraintsHold publics inst)
    (hg : memAlignAir.Guarantees channels buses publics inst)
    (hrom : MEMORY_ALIGN_ROM_BUS_ID ∈ buses) (hbyte : DUAL_RANGE_BYTE_BUS_ID ∈ buses)
    {i : ℕ} (hi : i < memAlignAir.N) : ∃ ℓ, RowLine inst i ℓ := by
  have hi' : i < memAlignAir.N := hi
  have ev (c : ℕ) : (Expr.witness c 0).eval (memAlignAir.env publics inst) i = inst.witness c i :=
    Air.eval_witness_cur _ _ hi'
  -- the line the row looks up
  obtain ⟨ℓ, hℓ, epc, edpc, eda, eoff, ewid, efl⟩ := memAlignRomLookup_guarantees h_rom
    (Air.guarantees_of_rowTerm hg (t := readRom) (by simp [Air.rowTerms, memAlignAir, readRom])
      (by simpa [readRom] using hrom) hi')
  simp only [pc, deltaAddr, offset, width, Expr.eval_sub, ev] at epc edpc eda eoff ewid
  -- the selectors are bits
  have bool (c : ℕ) (hm : boolean (.witness c 0) ∈ memAlignAir.constraints) :
      inst.witness c i = 0 ∨ inst.witness c i = 1 := by
    have h := hc _ hm i hi'
    simp only [boolean, Expr.eval_mul, Expr.eval_sub, Expr.eval_one, ev, mul_eq_zero,
      sub_eq_zero] at h
    exact h.imp id Eq.symm
  have bsel (j : ℕ) (hj : j < 8) := bool (20 + j) (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))
  have last (x : Expr) (hx : x ∈ [boolean wr, boolean reset, boolean upToDown, boolean downToUp,
      boolean nonAligned, boolean wlt8, boolean wlt4, boolean wlt2]) :
      x ∈ memAlignAir.constraints :=
    List.mem_append_right _ (by simp only [List.mem_cons] at hx ⊢; tauto)
  have b3 := bool 3 (last _ (by simp [wr]))
  have b5 := bool 5 (last _ (by simp [reset]))
  have b6 := bool 6 (last _ (by simp [upToDown]))
  have b7 := bool 7 (last _ (by simp [downToUp]))
  have b8 := bool 8 (last _ (by simp [nonAligned]))
  have b9 := bool 9 (last _ (by simp [wlt8]))
  have b10 := bool 10 (last _ (by simp [wlt4]))
  have b11 := bool 11 (last _ (by simp [wlt2]))
  -- every selector is the cast of its value, a bit
  have hp1 : 1 < p := by omega
  obtain ⟨v0, e0⟩ := bit_cast (bsel 0 (by norm_num)) hp1
  obtain ⟨v1, e1⟩ := bit_cast (bsel 1 (by norm_num)) hp1
  obtain ⟨v2, e2⟩ := bit_cast (bsel 2 (by norm_num)) hp1
  obtain ⟨v3, e3⟩ := bit_cast (bsel 3 (by norm_num)) hp1
  obtain ⟨v4, e4⟩ := bit_cast (bsel 4 (by norm_num)) hp1
  obtain ⟨v5, e5⟩ := bit_cast (bsel 5 (by norm_num)) hp1
  obtain ⟨v6, e6⟩ := bit_cast (bsel 6 (by norm_num)) hp1
  obtain ⟨v7, e7⟩ := bit_cast (bsel 7 (by norm_num)) hp1
  simp only [Nat.reduceAdd] at v0 v1 v2 v3 v4 v5 v6 v7 e0 e1 e2 e3 e4 e5 e6 e7
  obtain ⟨u3, f3⟩ := bit_cast b3 hp1
  obtain ⟨u5, f5⟩ := bit_cast b5 hp1
  obtain ⟨u6, f6⟩ := bit_cast b6 hp1
  obtain ⟨u7, f7⟩ := bit_cast b7 hp1
  obtain ⟨u8, f8⟩ := bit_cast b8 hp1
  obtain ⟨u9, f9⟩ := bit_cast b9 hp1
  obtain ⟨u10, f10⟩ := bit_cast b10 hp1
  obtain ⟨u11, f11⟩ := bit_cast b11 hp1
  -- the packed selectors, as a number, are `FLAGS`: they read back bit by bit
  set S := (inst.witness 20 i).val + 2 * (inst.witness 21 i).val + 4 * (inst.witness 22 i).val +
    8 * (inst.witness 23 i).val + 16 * (inst.witness 24 i).val + 32 * (inst.witness 25 i).val +
    64 * (inst.witness 26 i).val + 128 * (inst.witness 27 i).val + 256 * (inst.witness 3 i).val +
    512 * (inst.witness 5 i).val + 1024 * (inst.witness 6 i).val + 2048 * (inst.witness 7 i).val +
    4096 * (inst.witness 8 i).val + 8192 * (inst.witness 9 i).val +
    16384 * (inst.witness 10 i).val + 32768 * (inst.witness 11 i).val with hS
  clear_value S
  have eS : ((S : ℕ) : ZMod p) = (FLAGS ℓ : ZMod p) := by
    rw [← efl, hS]
    simp only [flags, sel, wr, reset, upToDown, downToUp, nonAligned, wlt8, wlt4, wlt2,
      Expr.eval_add, Expr.eval_mul, Expr.eval_ofNat, ev, Nat.reduceAdd]
    push_cast
    simp only [ZMod.natCast_zmod_val]
  have hF := (memAlignLine_bounds ℓ hℓ).2.2.2.2.2.2
  have hSlt : S < 2 ^ 16 := by rw [hS]; omega
  have hS' : S = FLAGS ℓ := natCast_inj (by omega) (by omega) eS
  have sb (j : ℕ) : selBit (memAlignLine ℓ) j ≤ 1 := by unfold selBit; split_ifs <;> omega
  have wb (k : ℕ) : wltOf (memAlignLine ℓ) (WIDTH ℓ) k ≤ 1 := by unfold wltOf; split_ifs <;> omega
  obtain ⟨lw, lr, lu, ld, ln⟩ := memAlignLine_bits ℓ hℓ
  have := sb 0; have := sb 1; have := sb 2; have := sb 3; have := sb 4; have := sb 5
  have := sb 6; have := sb 7; have := wb 8; have := wb 4; have := wb 2
  rw [FLAGS, flagsOf] at hS'
  -- each column is its bit
  have cast_of {x : ZMod p} {n : ℕ} (hx : x = ((x.val : ℕ) : ZMod p)) (h : x.val = n) :
      x = (n : ZMod p) := by rw [hx, h]
  -- the registers: bytes, by their lookups
  have regs (j : ℕ) (hj : j < 4) : (inst.witness (12 + 2 * j) i).val < 2 ^ 8 ∧
      (inst.witness (12 + (2 * j + 1)) i).val < 2 ^ 8 := by
    have g := rangeDualByte_guarantees h_byte (a := reg (2 * j)) (b := reg (2 * j + 1)) (sel := 1)
      (by simp) (Air.guarantees_of_rowTerm hg (t := rangeRegs (2 * j))
        (by interval_cases j <;> simp [Air.rowTerms, memAlignAir, rangeRegs])
        (by simpa [rangeRegs] using hbyte) hi')
    simpa [reg, ev] using g
  have s0 : inst.witness 20 i = (selBit (memAlignLine ℓ) 0 : ZMod p) := cast_of e0 (by omega)
  have s1 : inst.witness 21 i = (selBit (memAlignLine ℓ) 1 : ZMod p) := cast_of e1 (by omega)
  have s2 : inst.witness 22 i = (selBit (memAlignLine ℓ) 2 : ZMod p) := cast_of e2 (by omega)
  have s3 : inst.witness 23 i = (selBit (memAlignLine ℓ) 3 : ZMod p) := cast_of e3 (by omega)
  have s4 : inst.witness 24 i = (selBit (memAlignLine ℓ) 4 : ZMod p) := cast_of e4 (by omega)
  have s5 : inst.witness 25 i = (selBit (memAlignLine ℓ) 5 : ZMod p) := cast_of e5 (by omega)
  have s6 : inst.witness 26 i = (selBit (memAlignLine ℓ) 6 : ZMod p) := cast_of e6 (by omega)
  have s7 : inst.witness 27 i = (selBit (memAlignLine ℓ) 7 : ZMod p) := cast_of e7 (by omega)
  refine ⟨ℓ, hℓ, epc, edpc, eda, eoff, ewid, fun j hj => ?_, cast_of f3 (by omega),
    cast_of f5 (by omega), cast_of f6 (by omega), cast_of f7 (by omega), cast_of f8 (by omega),
    cast_of f9 (by omega), cast_of f10 (by omega), cast_of f11 (by omega), fun j hj => ?_⟩
  · rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
    · have := (regs k (by omega)).1
      rwa [show 12 + j = 12 + 2 * k by omega]
    · have := (regs k (by omega)).2
      rwa [show 12 + j = 12 + (2 * k + 1) by omega]

/-! ## How the rows chain -/

omit [Fact p.Prime] in
/-- MemAlign has rows. -/
theorem memAlignAir_pos : 0 < memAlignAir.N := Nat.two_pow_pos 10

/-- The rows of an instance and their lines: row `i` is line `L i`. -/
structure Lines (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) (L : ℕ → ℕ) : Prop where
  /-- Every row `i` is line `L i` of the ROM. -/
  row : ∀ i < memAlignAir.N, RowLine inst i (L i)
  /-- The constraints of the instance hold. -/
  constraints : memAlignAir.ConstraintsHold publics inst

variable {publics : ℕ → ZMod p} {inst : Instance (ZMod p)} {L : ℕ → ℕ}

/-- The program counter goes from row to row: the next row's line has the `PC` this row's jumps
to. -/
theorem Lines.pc_next (hL : Lines publics inst L) (hp : 2 ^ 16 < p) {i : ℕ}
    (hi : i < memAlignAir.N) :
    (PC (L (rowAt memAlignAir.N i 1)) : ℤ) = PC (L i) + DELTA_PC (L i) := by
  have hr : rowAt memAlignAir.N i 1 < memAlignAir.N := by
    simp only [rowAt]
    have := memAlignAir_pos
    have := Int.emod_lt_of_pos ((i : ℤ) + 1) (show (0 : ℤ) < memAlignAir.N by omega)
    have := Int.emod_nonneg ((i : ℤ) + 1) (show (memAlignAir.N : ℤ) ≠ 0 by omega)
    omega
  have a := hL.row i hi
  have b := hL.row _ hr
  have e := a.pcNext
  rw [a.pc, b.pc] at e
  have bounds := memAlignLine_bounds _ a.line
  have bounds' := memAlignLine_bounds _ b.line
  apply intCast_inj (p := p)
  · push_cast
    rw [← e]
    ring
  · rw [abs_lt]
    simp only [MEM_ALIGN_ROM_SIZE] at bounds bounds'
    constructor <;> omega

/-- The trace starts with a program: row 0 has `PC = 0`. -/
theorem Lines.pc_zero (hL : Lines publics inst L) (hp : 2 ^ 16 < p) : PC (L 0) = 0 := by
  have a := hL.row 0 memAlignAir_pos
  have h := hL.constraints MemAlign.firstPc (by simp [memAlignAir]) 0 memAlignAir_pos
  have h1 : MemAlign.L1.eval (memAlignAir.env publics inst) 0 = 1 := by
    simp [MemAlign.L1, Air.env, memAlignAir, firstRow]
  have hw : (Expr.witness 4 0).eval (memAlignAir.env publics inst) 0 = inst.witness 4 0 :=
    Air.eval_witness_cur _ _ (show 0 < memAlignAir.N from memAlignAir_pos)
  simp only [MemAlign.firstPc, MemAlign.pc, Expr.eval_mul, h1, one_mul, hw, a.pc] at h
  have := (memAlignLine_bounds _ a.line).1
  exact natCast_inj (p := p) (by simp only [MEM_ALIGN_ROM_SIZE] at this; omega) (by omega)
    (by simpa using h)

/-- **The next line.** A row whose line goes on to the next line is not the last row, and the
next row is that line. -/
theorem Lines.next (hL : Lines publics inst L) (hp : 2 ^ 16 < p) {i : ℕ} (hi : i < memAlignAir.N)
    (h : (PC (L i) : ℤ) + DELTA_PC (L i) = L i) (h1 : 1 ≤ L i) :
    i + 1 < memAlignAir.N ∧ L (i + 1) = L i + 1 := by
  have e := hL.pc_next hp hi
  have hi1 : i + 1 < memAlignAir.N := by
    by_contra hn
    have : i = memAlignAir.N - 1 := by omega
    subst this
    rw [rowAt_last_one memAlignAir_pos, hL.pc_zero hp] at e
    omega
  rw [rowAt_one hi1, h] at e
  refine ⟨hi1, ?_⟩
  rcases line_pc _ (hL.row _ hi1).line with ⟨h0, -⟩ | ⟨h2, -⟩ <;> omega

/-- **The line before.** A row whose line is not a program's first line is not the first row, and
the row before is the line before. -/
theorem Lines.prev (hL : Lines publics inst L) (hp : 2 ^ 16 < p) {i : ℕ} (hi : i < memAlignAir.N)
    (h : 1 ≤ PC (L i)) : 1 ≤ i ∧ L (i - 1) = L i - 1 := by
  have hi1 : 1 ≤ i := by
    by_contra h0
    have : i = 0 := by omega
    subst this
    rw [hL.pc_zero hp] at h
    omega
  refine ⟨hi1, ?_⟩
  have e := hL.pc_next hp (i := i - 1) (by omega)
  rw [rowAt_one (by omega), show i - 1 + 1 = i by omega] at e
  have hpc := line_pc _ (hL.row i hi).line
  rcases line_next _ (hL.row (i - 1) (by omega)).line with h0 | ⟨h2, -, -⟩
  · omega
  · rcases hpc with ⟨h0', -⟩ | ⟨h3, -⟩ <;> omega

/-! ## What a row says, on numbers -/

/-- Byte `j` of the registers of row `i`. -/
def rb (inst : Instance (ZMod p)) (i j : ℕ) : ℕ := (inst.witness (12 + j) i).val

/-- A constraint of MemAlign, on row `i`. -/
theorem Lines.cst (hL : Lines publics inst L) {i : ℕ} (hi : i < memAlignAir.N) {e : Expr}
    (he : e ∈ memAlignAir.constraints) : e.eval (memAlignAir.env publics inst) i = 0 :=
  hL.constraints e he i hi

/-- Four bytes in the field, as the number they make. -/
theorem cast_bytes4 (a b c d : ZMod p) : a + 256 * b + 65536 * c + 16777216 * d =
    ((a.val + 256 * b.val + 65536 * c.val + 16777216 * d.val : ℕ) : ZMod p) := by
  push_cast
  simp only [ZMod.natCast_zmod_val]

/-- The two limbs of eight bytes. -/
theorem limbsOf_bytesN {f : ℕ → ℕ} (hf : ∀ t < 8, f t < 256) :
    AlignOp.limbsOf (p := p) (bytesN f 8) =
      (((f 0 + 256 * f 1 + 65536 * f 2 + 16777216 * f 3 : ℕ) : ZMod p),
        ((f 4 + 256 * f 5 + 65536 * f 6 + 16777216 * f 7 : ℕ) : ZMod p)) := by
  have := hf 0 (by norm_num); have := hf 1 (by norm_num); have := hf 2 (by norm_num)
  have := hf 3 (by norm_num); have := hf 4 (by norm_num); have := hf 5 (by norm_num)
  have := hf 6 (by norm_num); have := hf 7 (by norm_num)
  simp only [AlignOp.limbsOf, bytesN]
  congr 2 <;> omega

/-- The register bytes of a row are bytes. -/
theorem Lines.rb_lt (hL : Lines publics inst L) {i : ℕ} (hi : i < memAlignAir.N) :
    ∀ j < 8, rb inst i j < 256 :=
  fun j hj => (hL.row i hi).regs j hj

/-- The row's constraint `value[k] === …`, with the row's selectors. -/
theorem Lines.valueDef (hL : Lines publics inst L) {i : ℕ} (hi : i < memAlignAir.N) (k : ℕ)
    (hk : k < 2) :
    inst.witness (30 + k) i =
      ((memAlignLine (L i)).nonAligned : ZMod p) *
        (MemAlign.nonAlignedVal k).eval (memAlignAir.env publics inst) i +
      (((memAlignLine (L i)).upToDown : ZMod p) + ((memAlignLine (L i)).downToUp : ZMod p)) *
        (MemAlign.alignedVal k).eval (memAlignAir.env publics inst) i := by
  have hi' : i < memAlignAir.N := hi
  have a := hL.row i hi
  have h := hL.cst hi (e := MemAlign.valueDef k) (by
    interval_cases k <;> simp [memAlignAir])
  simp only [MemAlign.valueDef, MemAlign.value, MemAlign.nonAligned, MemAlign.isAligned,
    MemAlign.upToDown, MemAlign.downToUp, Expr.eval_sub, Expr.eval_add, Expr.eval_mul,
    Air.eval_witness_cur _ _ hi', a.nonAligned, a.upToDown, a.downToUp, sub_eq_zero] at h
  exact h

/-- **An aligned row sends its word**: its value is its register bytes. -/
theorem Lines.aligned_value (hL : Lines publics inst L) {i : ℕ} (hi : i < memAlignAir.N)
    (ha : (memAlignLine (L i)).upToDown = 1 ∨ (memAlignLine (L i)).downToUp = 1) :
    (inst.witness 30 i, inst.witness 31 i) = AlignOp.limbsOf (bytesN (rb inst i) 8) := by
  have hi' : i < memAlignAir.N := hi
  obtain ⟨-, -, hn, hs⟩ := line_aligned _ (hL.row i hi).line ha
  have e0 := hL.valueDef hi 0 (by norm_num)
  have e1 := hL.valueDef hi 1 (by norm_num)
  have hs' : ((memAlignLine (L i)).upToDown : ZMod p) + ((memAlignLine (L i)).downToUp : ZMod p) =
      1 := by rw [← Nat.cast_add, hs, Nat.cast_one]
  rw [hn, hs', Nat.cast_zero, zero_mul, zero_add, one_mul] at e0 e1
  simp only [MemAlign.alignedVal, MemAlign.reg, Expr.eval_add, Expr.eval_mul, Expr.eval_ofNat,
    Air.eval_witness_cur _ _ hi', Nat.reduceMul, Nat.reduceAdd, cast_bytes4] at e0 e1
  rw [limbsOf_bytesN (hL.rb_lt hi), e0, e1]
  rfl

/-- The selectors of a value line: one-hot at its offset. -/
theorem Lines.value_sel (hL : Lines publics inst L) {i : ℕ} (hi : i < memAlignAir.N)
    (hv : (memAlignLine (L i)).nonAligned = 1) :
    ∀ j < 8, inst.witness (20 + j) i = if j = OFFSET (L i) then 1 else 0 := by
  intro j hj
  have a := hL.row i hi
  obtain ⟨-, -, -, hs, -⟩ := line_value _ a.line hv
  rw [a.sel j hj, hs j hj]
  split_ifs <;> simp

/-- **The value line sends the access**: its value is its registers, read from its offset. -/
theorem Lines.value_value (hL : Lines publics inst L) {i : ℕ} (hi : i < memAlignAir.N)
    (hv : (memAlignLine (L i)).nonAligned = 1) :
    (inst.witness 30 i, inst.witness 31 i) =
      AlignOp.limbsOf (bytesN (fun t => rb inst i ((OFFSET (L i) + t) % 8)) 8) := by
  have hi' : i < memAlignAir.N := hi
  have a := hL.row i hi
  obtain ⟨hu, hd, -, -, -⟩ := line_value _ a.line hv
  have ho : OFFSET (L i) < 8 := (memAlignLine_bounds _ a.line).2.2.2.2.1
  have hs := hL.value_sel hi hv
  have s0 := hs 0 (by norm_num); have s1 := hs 1 (by norm_num); have s2 := hs 2 (by norm_num)
  have s3 := hs 3 (by norm_num); have s4 := hs 4 (by norm_num); have s5 := hs 5 (by norm_num)
  have s6 := hs 6 (by norm_num); have s7 := hs 7 (by norm_num)
  simp only [Nat.reduceAdd] at s0 s1 s2 s3 s4 s5 s6 s7
  have e0 := hL.valueDef hi 0 (by norm_num)
  have e1 := hL.valueDef hi 1 (by norm_num)
  simp only [hv, hu, hd, Nat.cast_zero, Nat.cast_one, one_mul, add_zero, zero_mul,
    Nat.reduceAdd] at e0 e1
  rw [limbsOf_bytesN (fun t _ => hL.rb_lt hi _ (Nat.mod_lt _ (by norm_num))), e0, e1]
  generalize OFFSET (L i) = o at ho s0 s1 s2 s3 s4 s5 s6 s7
  interval_cases o <;>
    simp only [MemAlign.nonAlignedVal, MemAlign.window, MemAlign.sel, MemAlign.reg,
      Expr.eval_add, Expr.eval_mul, Expr.eval_ofNat, Air.eval_witness_cur _ _ hi', s0, s1, s2, s3,
      s4, s5, s6, s7, rb, Nat.reduceMod, Nat.reduceAdd, Nat.reduceEqDiff, ite_true, ite_false,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, one_mul, zero_mul,
      zero_add, add_zero]

/-- A field element that is a small number in bytes, and 0, is 0 in each byte. -/
theorem bytes4_zero {a b c d : ℕ} (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256)
    (hp : 2 ^ 32 < p) (h : ((a + 256 * b + 65536 * c + 16777216 * d : ℕ) : ZMod p) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have := natCast_inj (p := p) (m := a + 256 * b + 65536 * c + 16777216 * d) (n := 0) (by omega) (by omega) (by rw [h, Nat.cast_zero])
  omega

/-- **A read's value is 0 past its width.** On a read's value line, the bytes of the registers
from the offset, past the width, are 0: `sel_w_lt8`, `sel_w_lt4` and `sel_w_lt2` zero them. -/
theorem Lines.value_zeros (hL : Lines publics inst L) (hp : 2 ^ 32 < p) {i : ℕ}
    (hi : i < memAlignAir.N)
    (hv : (memAlignLine (L i)).nonAligned = 1) (hw : (memAlignLine (L i)).wr = 0) :
    ∀ t, WIDTH (L i) ≤ t → t < 8 → rb inst i ((OFFSET (L i) + t) % 8) = 0 := by
  have hi' : i < memAlignAir.N := hi
  have a := hL.row i hi
  have hwid := (memAlignLine_bounds _ a.line).2.2.2.2.2.1
  have hpos := (line_value _ a.line hv).2.2.2.2.1
  have ho : OFFSET (L i) < 8 := (memAlignLine_bounds _ a.line).2.2.2.2.1
  have hb := hL.rb_lt hi
  have hs := hL.value_sel hi hv
  -- the constraints that zero the value's bytes, with the row's selectors
  have wlt (k : ℕ) (e : Expr) (c : ℕ)
      (hc : (.witness c 0 : Expr) * e ∈ memAlignAir.constraints)
      (hwc : inst.witness c i = (wltOf (memAlignLine (L i)) (WIDTH (L i)) k : ZMod p))
      (hk : WIDTH (L i) < k) : e.eval (memAlignAir.env publics inst) i = 0 := by
    have h := hL.cst hi hc
    simp only [Expr.eval_mul, Air.eval_witness_cur _ _ hi', hwc, wltOf, hv, hw, hk, and_self,
      ite_true, Nat.cast_one, one_mul] at h
    exact h
  -- byte `k` of the value: the register at the offset plus `k`
  have hvb (k : ℕ) : (MemAlign.vbyte k).eval (memAlignAir.env publics inst) i =
      inst.witness (12 + (OFFSET (L i) + k) % 8) i := by
    have s0 := hs 0 (by norm_num); have s1 := hs 1 (by norm_num); have s2 := hs 2 (by norm_num)
    have s3 := hs 3 (by norm_num); have s4 := hs 4 (by norm_num); have s5 := hs 5 (by norm_num)
    have s6 := hs 6 (by norm_num); have s7 := hs 7 (by norm_num)
    simp only [Nat.reduceAdd] at s0 s1 s2 s3 s4 s5 s6 s7
    generalize OFFSET (L i) = o at ho s0 s1 s2 s3 s4 s5 s6 s7
    interval_cases o <;>
      simp [MemAlign.vbyte, MemAlign.sel, MemAlign.reg, Air.eval_witness_cur _ _ hi', s0, s1, s2,
        s3, s4, s5, s6, s7]
  have zero_of (k : ℕ) (h : inst.witness (12 + (OFFSET (L i) + k) % 8) i = 0) :
      rb inst i ((OFFSET (L i) + k) % 8) = 0 := by simp [rb, h]
  -- past width 1, 3 and 7: the bytes `sel_w_lt2` and `sel_w_lt4` zero
  have h1 : WIDTH (L i) < 2 → rb inst i ((OFFSET (L i) + 1) % 8) = 0 := fun hk =>
    zero_of 1 (by rw [← hvb]; exact wlt 2 _ 11 (by simp [memAlignAir, MemAlign.wlt2]) a.wlt2 hk)
  have h2 : WIDTH (L i) < 4 → rb inst i ((OFFSET (L i) + 2) % 8) = 0 := fun hk =>
    zero_of 2 (by rw [← hvb]; exact wlt 4 _ 10 (by simp [memAlignAir, MemAlign.wlt4]) a.wlt4 hk)
  have h3 : WIDTH (L i) < 4 → rb inst i ((OFFSET (L i) + 3) % 8) = 0 := fun hk =>
    zero_of 3 (by rw [← hvb]; exact wlt 4 _ 10 (by simp [memAlignAir, MemAlign.wlt4]) a.wlt4 hk)
  -- past width 4: the high limb, which `sel_w_lt8` zeroes
  have h4 : WIDTH (L i) < 8 → ∀ t, 4 ≤ t → t < 8 → rb inst i ((OFFSET (L i) + t) % 8) = 0 := by
    intro hk t ht4 ht8
    have h := wlt 8 (MemAlign.value 1) 9 (by simp [memAlignAir, MemAlign.wlt8]) a.wlt8 hk
    simp only [MemAlign.value, Nat.reduceAdd, Air.eval_witness_cur _ _ hi'] at h
    have e := congrArg Prod.snd (hL.value_value hi hv)
    rw [limbsOf_bytesN (fun t _ => hb _ (Nat.mod_lt _ (by norm_num)))] at e
    simp only at e
    rw [h] at e
    obtain ⟨z4, z5, z6, z7⟩ := bytes4_zero (hb _ (Nat.mod_lt _ (by norm_num)))
      (hb _ (Nat.mod_lt _ (by norm_num))) (hb _ (Nat.mod_lt _ (by norm_num)))
      (hb _ (Nat.mod_lt _ (by norm_num))) hp e.symm
    interval_cases t
    · exact z4
    · exact z5
    · exact z6
    · exact z7
  intro t ht ht8
  rcases hwid with h0 | h1' | h2' | h4' | h8
  · omega
  · rw [h1'] at ht
    rcases (show t = 1 ∨ t = 2 ∨ t = 3 ∨ 4 ≤ t by omega) with rfl | rfl | rfl | ht4
    · exact h1 (by omega)
    · exact h2 (by omega)
    · exact h3 (by omega)
    · exact h4 (by omega) t ht4 ht8
  · rw [h2'] at ht
    rcases (show t = 2 ∨ t = 3 ∨ 4 ≤ t by omega) with rfl | rfl | ht4
    · exact h2 (by omega)
    · exact h3 (by omega)
    · exact h4 (by omega) t ht4 ht8
  · exact h4 (by omega) t (by omega) ht8
  · omega

/-- `aligned_wr` of a line: 1 on an aligned write, 0 elsewhere. -/
def alignedWrOf (ℓ : ℕ) : ℕ :=
  (memAlignLine ℓ).wr * ((memAlignLine ℓ).upToDown + (memAlignLine ℓ).downToUp)

/-- **Copying down.** A row of the first word passes its selected bytes on to the next row. -/
theorem Lines.copy_down (hL : Lines publics inst L) {i : ℕ} (hi1 : i + 1 < memAlignAir.N)
    (hu : (memAlignLine (L i)).upToDown = 1) {j : ℕ} (hj : j < 8)
    (hs : selBit (memAlignLine (L i)) j = 1) : rb inst (i + 1) j = rb inst i j := by
  have hi : i < memAlignAir.N := by omega
  have hi' : i < memAlignAir.N := hi
  have hi1' : i + 1 < memAlignAir.N := hi1
  have a := hL.row i hi
  have h := hL.cst hi (e := MemAlign.copyDown j) (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))))
  simp only [MemAlign.copyDown, MemAlign.reg, MemAlign.sel, MemAlign.upToDown, Expr.eval_mul,
    Expr.eval_sub, Air.eval_witness_cur _ _ hi', Air.eval_witness_next _ _ hi1', a.sel j hj,
    a.upToDown, hu, hs, Nat.cast_one, mul_one, sub_eq_zero] at h
  simp only [rb, h]

/-- **Copying up.** A row of the second word takes its selected bytes from the row before. -/
theorem Lines.copy_up (hL : Lines publics inst L) {i : ℕ} (hi1 : i + 1 < memAlignAir.N)
    (hd : (memAlignLine (L (i + 1))).downToUp = 1) {j : ℕ} (hj : j < 8)
    (hs : selBit (memAlignLine (L (i + 1))) j = 1) : rb inst (i + 1) j = rb inst i j := by
  have hi1' : i + 1 < memAlignAir.N := hi1
  have a := hL.row (i + 1) hi1
  have h := hL.cst hi1 (e := MemAlign.copyUp j) (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)))))
  simp only [MemAlign.copyUp, MemAlign.reg, MemAlign.sel, MemAlign.downToUp, Expr.eval_mul,
    Expr.eval_sub, Air.eval_witness_cur _ _ hi1', Air.eval_witness_prev _ _ hi1', a.sel j hj,
    a.downToUp, hd, hs, Nat.cast_one, mul_one, sub_eq_zero] at h
  simp only [rb, h]

/-- **The step.** Within a program, the step less `aligned_wr` stays the same from row to row: a
write is one step after the reads. -/
theorem Lines.step (hL : Lines publics inst L) {i : ℕ} (hi1 : i + 1 < memAlignAir.N)
    (hr : (memAlignLine (L (i + 1))).reset = 0) :
    inst.witness 28 (i + 1) - (alignedWrOf (L (i + 1)) : ZMod p) =
      inst.witness 28 i - (alignedWrOf (L i) : ZMod p) := by
  have hi : i < memAlignAir.N := by omega
  have hi' : i < memAlignAir.N := hi
  have hi1' : i + 1 < memAlignAir.N := hi1
  have a := hL.row i hi
  have b := hL.row (i + 1) hi1
  have h := hL.cst hi1 (e := MemAlign.stepConst) (by simp [memAlignAir])
  simp only [MemAlign.stepConst, MemAlign.alignedWr, MemAlign.step, MemAlign.wr,
    MemAlign.upToDown, MemAlign.downToUp, MemAlign.reset, Expr.eval_mul, Expr.eval_sub,
    Expr.eval_add, Expr.eval_one, Air.eval_witness_cur _ _ hi1', Air.eval_witness_prev _ _ hi1',
    a.wr, a.upToDown, a.downToUp, b.wr, b.upToDown, b.downToUp, b.reset, hr, Nat.cast_zero,
    sub_zero, one_mul, sub_eq_zero] at h
  simp only [alignedWrOf, Nat.cast_mul, Nat.cast_add]
  exact h

/-- **The address.** Within a program, the address steps by the line's `DELTA_ADDR`. -/
theorem Lines.addr (hL : Lines publics inst L) {i : ℕ} (hi1 : i + 1 < memAlignAir.N)
    (hr : (memAlignLine (L (i + 1))).reset = 0) :
    inst.witness 0 (i + 1) = inst.witness 0 i + (DELTA_ADDR (L (i + 1)) : ZMod p) := by
  have hi1' : i + 1 < memAlignAir.N := hi1
  have b := hL.row (i + 1) hi1
  have h := hL.cst hi1 (e := MemAlign.deltaAddrDef) (by simp [memAlignAir])
  simp only [MemAlign.deltaAddrDef, MemAlign.deltaAddr, MemAlign.addr, MemAlign.reset,
    Expr.eval_mul, Expr.eval_sub, Expr.eval_one, Air.eval_witness_cur _ _ hi1',
    Air.eval_witness_prev _ _ hi1', b.deltaAddr, b.reset, hr, Nat.cast_zero, sub_zero, mul_one,
    sub_eq_zero] at h
  rw [h]
  ring

/-- **What a row sends on the memory bus**: `[op, addr * 8 + offset, step, width, ...value]`, with
multiplicity `is_non_aligned_op - is_aligned_op`. -/
theorem Lines.access (hL : Lines publics inst L) {i : ℕ} (hi : i < memAlignAir.N) :
    MemAlign.access.eval (memAlignAir.env publics inst) i =
      { busId := MEMORY_BUS_ID
        mult := ((memAlignLine (L i)).nonAligned : ZMod p) -
          (((memAlignLine (L i)).upToDown : ZMod p) + ((memAlignLine (L i)).downToUp : ZMod p))
        msg := #[AlignOp.opCode (decide ((memAlignLine (L i)).wr = 1)),
          inst.witness 0 i * 8 + (OFFSET (L i) : ZMod p), inst.witness 28 i,
          (WIDTH (L i) : ZMod p), inst.witness 30 i, inst.witness 31 i] } := by
  have hi' : i < memAlignAir.N := hi
  have a := hL.row i hi
  have hw := (memAlignLine_bits _ a.line).1
  simp only [MemAlign.access, permutationProves, BusTerm.eval, BusKind.sign, Int.cast_one,
    one_mul, List.map_cons, List.map_nil, MemAlign.memOp, MemAlign.wr,
    MemAlign.addr, MemAlign.offset, MemAlign.step, MemAlign.width, MemAlign.value,
    MemAlign.nonAligned, MemAlign.isAligned, MemAlign.upToDown, MemAlign.downToUp,
    Expr.eval_add, Expr.eval_sub, Expr.eval_mul, Air.eval_witness_cur _ _ hi', a.wr, a.offset,
    a.width, a.nonAligned, a.upToDown, a.downToUp, Nat.reduceAdd]
  congr 1
  rcases (show (memAlignLine (L i)).wr = 0 ∨ (memAlignLine (L i)).wr = 1 by omega) with h | h <;>
    simp [h, AlignOp.opCode, Expr.eval_intCast]

/-! ## The programs, on rows -/

/-- A row whose line does not end its program is not the last row, and the next row is the next
line. -/
theorem Lines.fwd (hL : Lines publics inst L) (hp : 2 ^ 16 < p) {i : ℕ} (hi : i < memAlignAir.N)
    (h : ¬ LineLast (L i)) : i + 1 < memAlignAir.N ∧ L (i + 1) = L i + 1 := by
  rcases line_next _ (hL.row i hi).line with h0 | ⟨h1, h2, -⟩
  · exact absurd h0 h
  · exact hL.next hp hi h1 h2

/-- Row `i` is an aligned row: its line reads or writes a word. -/
def Aligned (L : ℕ → ℕ) (i : ℕ) : Prop :=
  (memAlignLine (L i)).upToDown = 1 ∨ (memAlignLine (L i)).downToUp = 1

/-- **The rows of a program.** Around a value row `v`, the rows at the offsets of its line's program
are rows of the trace, on the lines at those offsets, and aligned. -/
theorem Lines.member (hL : Lines publics inst L) (hp : 2 ^ 16 < p) {v : ℕ} (hv : v < memAlignAir.N)
    (hna : (memAlignLine (L v)).nonAligned = 1) :
    ∀ δ ∈ progOffs (L v), 0 ≤ (v : ℤ) + δ ∧ ((v : ℤ) + δ).toNat < memAlignAir.N ∧
      (L ((v : ℤ) + δ).toNat : ℤ) = L v + δ ∧ Aligned L ((v : ℤ) + δ).toNat := by
  have hℓ := (hL.row v hv).line
  intro δ hδ
  unfold progOffs at hδ
  rcases (memAlignLine_bits _ hℓ).1.lt_or_eq with hw | hw
  · have hw0 : (memAlignLine (L v)).wr = 0 := by omega
    simp only [hw0, zero_ne_one, ite_false] at hδ
    by_cases hlast : LineLast (L v)
    · -- `RV`
      simp only [hlast, ite_true, List.mem_singleton] at hδ
      subst hδ
      obtain ⟨hpc, -, -, -, -, -, hu, -⟩ := line_rv _ hℓ hna hw0 hlast
      obtain ⟨h1, hprev⟩ := hL.prev hp hv hpc
      have := (line_pc _ hℓ)
      refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [show ((v : ℤ) + -1).toNat = v - 1 by omega, hprev]; omega
      · left; rw [show ((v : ℤ) + -1).toNat = v - 1 by omega, hprev]; exact hu
    · -- `RVR`
      simp only [hlast, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hδ
      obtain ⟨hpc, -, -, -, -, -, -, -, hu, -, -, -, -, hd, -, -, -⟩ := line_rvr _ hℓ hna hw0 hlast
      have := (line_pc _ hℓ)
      rcases hδ with rfl | rfl
      · obtain ⟨h1, hprev⟩ := hL.prev hp hv hpc
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [show ((v : ℤ) + -1).toNat = v - 1 by omega, hprev]; omega
        · left; rw [show ((v : ℤ) + -1).toNat = v - 1 by omega, hprev]; exact hu
      · obtain ⟨h1, hnext⟩ := hL.fwd hp hv hlast
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [show ((v : ℤ) + 1).toNat = v + 1 by omega, hnext]; omega
        · right; rw [show ((v : ℤ) + 1).toNat = v + 1 by omega, hnext]; exact hd
  · simp only [hw, ite_true] at hδ
    by_cases hlast : LineLast (L v)
    · -- `RWV`
      simp only [hlast, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hδ
      obtain ⟨h2, hpc, hpc1, -, -, -, -, -, -, hu2, -, -, -, hu1, -, -⟩ :=
        line_rwv _ hℓ hna hw hlast
      obtain ⟨h1, hprev⟩ := hL.prev hp hv hpc
      obtain ⟨h1', hprev'⟩ := hL.prev hp (i := v - 1) (by omega) (by rw [hprev]; exact hpc1)
      rw [hprev] at hprev'
      rcases hδ with rfl | rfl
      · refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [show ((v : ℤ) + -2).toNat = v - 1 - 1 by omega, hprev']; omega
        · left; rw [show ((v : ℤ) + -2).toNat = v - 1 - 1 by omega, hprev',
            show L v - 1 - 1 = L v - 2 by omega]; exact hu2
      · refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [show ((v : ℤ) + -1).toNat = v - 1 by omega, hprev]; omega
        · left; rw [show ((v : ℤ) + -1).toNat = v - 1 by omega, hprev]; exact hu1
    · -- `RWVWR`
      simp only [hlast, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hδ
      obtain ⟨h2, hpc, hpc1, -, -, -, -, -, -, -, -, hu2, -, -, -, hu1, -, -, -, -, -, hd1, -,
        hl1, -, -, -, -, hd2, -, -, -⟩ := line_rwvwr _ hℓ hna hw hlast
      obtain ⟨h1, hprev⟩ := hL.prev hp hv hpc
      obtain ⟨h1', hprev'⟩ := hL.prev hp (i := v - 1) (by omega) (by rw [hprev]; exact hpc1)
      rw [hprev] at hprev'
      obtain ⟨hn1, hnext⟩ := hL.fwd hp hv hlast
      obtain ⟨hn2, hnext'⟩ := hL.fwd hp hn1 (by rw [hnext]; exact hl1)
      rw [hnext, show L v + 1 + 1 = L v + 2 by omega] at hnext'
      rcases hδ with rfl | rfl | rfl | rfl
      · refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [show ((v : ℤ) + -2).toNat = v - 1 - 1 by omega, hprev']; omega
        · left; rw [show ((v : ℤ) + -2).toNat = v - 1 - 1 by omega, hprev',
            show L v - 1 - 1 = L v - 2 by omega]; exact hu2
      · refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [show ((v : ℤ) + -1).toNat = v - 1 by omega, hprev]; omega
        · left; rw [show ((v : ℤ) + -1).toNat = v - 1 by omega, hprev]; exact hu1
      · refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [show ((v : ℤ) + 1).toNat = v + 1 by omega, hnext]; omega
        · right; rw [show ((v : ℤ) + 1).toNat = v + 1 by omega, hnext]; exact hd1
      · refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [show ((v : ℤ) + 2).toNat = v + 1 + 1 by omega, hnext']; omega
        · right; rw [show ((v : ℤ) + 2).toNat = v + 1 + 1 by omega, hnext']; exact hd2

/-- The offsets of a program are within two lines of its value line, and not 0. -/
theorem progOffs_bound {ℓ : ℕ} : ∀ δ ∈ progOffs ℓ, -2 ≤ δ ∧ δ ≤ 2 ∧ δ ≠ 0 := by
  unfold progOffs
  split_ifs <;> simp

/-- **Every aligned row has a value row**: it is in the program of a value row. -/
theorem Lines.owner (hL : Lines publics inst L) (hp : 2 ^ 16 < p) {i : ℕ} (hi : i < memAlignAir.N)
    (ha : Aligned L i) : ∃ v < memAlignAir.N, (memAlignLine (L v)).nonAligned = 1 ∧
      ∃ δ ∈ progOffs (L v), (i : ℤ) = v + δ := by
  have hℓ := (hL.row i hi).line
  rcases line_owner _ hℓ ha with ⟨hv, hl, hδ⟩ | ⟨hv, hl, hl1, hδ⟩ | ⟨hv, hpc, hδ⟩ |
      ⟨hv, hpc, hpc1, hδ⟩
  · obtain ⟨h1, hn⟩ := hL.fwd hp hi hl
    exact ⟨i + 1, h1, hn ▸ hv, -1, hn ▸ hδ, by omega⟩
  · obtain ⟨h1, hn⟩ := hL.fwd hp hi hl
    obtain ⟨h2, hn'⟩ := hL.fwd hp h1 (by rw [hn]; exact hl1)
    rw [hn, show L i + 1 + 1 = L i + 2 by omega] at hn'
    exact ⟨i + 1 + 1, h2, hn' ▸ hv, -2, hn' ▸ hδ, by omega⟩
  · obtain ⟨h1, hp1⟩ := hL.prev hp hi hpc
    exact ⟨i - 1, by omega, hp1 ▸ hv, 1, hp1 ▸ hδ, by omega⟩
  · obtain ⟨h1, hp1⟩ := hL.prev hp hi hpc
    obtain ⟨h2, hp2⟩ := hL.prev hp (i := i - 1) (by omega) (by rw [hp1]; exact hpc1)
    rw [hp1, show L i - 1 - 1 = L i - 2 by omega] at hp2
    exact ⟨i - 1 - 1, by omega, hp2 ▸ hv, 2, hp2 ▸ hδ, by omega⟩

/-- Two value rows, the first before the second, have no row of their programs in common. -/
theorem Lines.owner_unique_of_lt (hL : Lines publics inst L) (hp : 2 ^ 16 < p) {v v' : ℕ}
    (hv : v < memAlignAir.N) (hv' : v' < memAlignAir.N) (hna : (memAlignLine (L v)).nonAligned = 1)
    (hna' : (memAlignLine (L v')).nonAligned = 1) (hlt : v < v') {δ δ' : ℤ}
    (hδ : δ ∈ progOffs (L v)) (hδ' : δ' ∈ progOffs (L v')) (h : (v : ℤ) + δ = v' + δ') : False := by
  have b := progOffs_bound δ hδ
  have b' := progOffs_bound δ' hδ'
  obtain ⟨-, -, e, -⟩ := hL.member hp hv hna δ hδ
  obtain ⟨-, -, e', -⟩ := hL.member hp hv' hna' δ' hδ'
  rw [h] at e
  -- the two value lines are `d` lines apart, as their rows are
  have hd : L v' = L v + (v' - v) := by omega
  have hdm : v' - v ∈ [1, 2, 3, 4] := by simp; omega
  have hℓ := (hL.row v hv).line
  refine line_owner_unique _ hℓ _ hdm hna (hd ▸ hna') δ hδ δ' (hd ▸ hδ') ?_
  rw [← hd]
  omega

/-- **An aligned row has one value row.** Two value rows whose programs share a row are the same
row. -/
theorem Lines.owner_unique (hL : Lines publics inst L) (hp : 2 ^ 16 < p) {v v' : ℕ}
    (hv : v < memAlignAir.N) (hv' : v' < memAlignAir.N) (hna : (memAlignLine (L v)).nonAligned = 1)
    (hna' : (memAlignLine (L v')).nonAligned = 1) {δ δ' : ℤ}
    (hδ : δ ∈ progOffs (L v)) (hδ' : δ' ∈ progOffs (L v')) (h : (v : ℤ) + δ = v' + δ') :
    v = v' := by
  rcases lt_trichotomy v v' with hlt | heq | hgt
  · exact (hL.owner_unique_of_lt hp hv hv' hna hna' hlt hδ hδ' h).elim
  · exact heq
  · exact (hL.owner_unique_of_lt hp hv' hv hna' hna hgt hδ' hδ h.symm).elim

/-! ## The access of a program -/

/-- The message row `i` sends on the memory bus. -/
def rowMsg (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) (i : ℕ) : Array (ZMod p) :=
  (MemAlign.access.eval (memAlignAir.env publics inst) i).msg

omit [Fact p.Prime] in
/-- A number below `2⁶⁴`, in two limbs, is itself. -/
theorem limbs_limbsOf (hp : 2 ^ 32 < p) {V : ℕ} (hV : V < 2 ^ 64) :
    limbs (AlignOp.limbsOf (p := p) V).1 (AlignOp.limbsOf V).2 = V ∧
      (AlignOp.limbsOf (p := p) V).1.val < 2 ^ 32 ∧ (AlignOp.limbsOf (p := p) V).2.val < 2 ^ 32 := by
  have h1 : V % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have h2 : V / 2 ^ 32 < 2 ^ 32 := by omega
  simp only [limbs, AlignOp.limbsOf, ZMod.val_natCast_of_lt (show V % 2 ^ 32 < p by omega),
    ZMod.val_natCast_of_lt (show V / 2 ^ 32 < p by omega)]
  omega

/-- **An aligned row pulls its word**: `[op, addr * 8, step, 8, ...word]`. -/
theorem Lines.aligned_msg (hL : Lines publics inst L) {i : ℕ} (hi : i < memAlignAir.N)
    (ha : Aligned L i) :
    rowMsg publics inst i =
        AlignOp.wordMsg (decide ((memAlignLine (L i)).wr = 1)) (inst.witness 0 i)
      (inst.witness 28 i) (bytesN (rb inst i) 8) := by
  obtain ⟨ho, hw, -, -⟩ := line_aligned _ (hL.row i hi).line ha
  have e := hL.aligned_value hi ha
  simp only [Prod.ext_iff] at e
  simp only [rowMsg, hL.access hi, AlignOp.wordMsg, ho, hw, Nat.cast_zero, add_zero, e.1, e.2,
    Nat.cast_ofNat]

/-- The value row's bytes, from the offset: `reg[(offset + t) % 8]`. -/
def vbytes (inst : Instance (ZMod p)) (L : ℕ → ℕ) (v t : ℕ) : ℕ :=
  rb inst v ((OFFSET (L v) + t) % 8)

/-- The value of a value row is its bytes from the offset, below `2⁶⁴`. -/
theorem Lines.value_limbs (hL : Lines publics inst L) (hp : 2 ^ 32 < p) {v : ℕ}
    (hv : v < memAlignAir.N)
    (hna : (memAlignLine (L v)).nonAligned = 1) :
    limbs (inst.witness 30 v) (inst.witness 31 v) = bytesN (vbytes inst L v) 8 ∧
      (inst.witness 30 v).val < 2 ^ 32 ∧ (inst.witness 31 v).val < 2 ^ 32 := by
  have e := hL.value_value hv hna
  simp only [Prod.ext_iff] at e
  have hlt : bytesN (fun t => rb inst v ((OFFSET (L v) + t) % 8)) 8 < 256 ^ 8 :=
    bytesN_lt fun t _ => hL.rb_lt hv _ (Nat.mod_lt _ (by norm_num))
  rw [e.1, e.2]
  exact limbs_limbsOf hp (by simpa using hlt)

/-- The value row's bytes are bytes. -/
theorem Lines.vbytes_lt (hL : Lines publics inst L) {v : ℕ} (hv : v < memAlignAir.N) :
    ∀ t < 8, vbytes inst L v t < 256 :=
  fun _ _ => hL.rb_lt hv _ (Nat.mod_lt _ (by norm_num))

/-- On two rows of a program, the second not resetting and not stepping the address, the address is
the same. -/
theorem Lines.addr_same (hL : Lines publics inst L) {i : ℕ} (hi1 : i + 1 < memAlignAir.N)
    (hr : (memAlignLine (L (i + 1))).reset = 0) (hd : DELTA_ADDR (L (i + 1)) = 0) :
    inst.witness 0 (i + 1) = inst.witness 0 i := by
  rw [hL.addr hi1 hr, hd, Nat.cast_zero, add_zero]

/-- On two rows of a program, the second stepping the address, it is the next word. -/
theorem Lines.addr_succ (hL : Lines publics inst L) {i : ℕ} (hi1 : i + 1 < memAlignAir.N)
    (hr : (memAlignLine (L (i + 1))).reset = 0) (hd : DELTA_ADDR (L (i + 1)) = 1) :
    inst.witness 0 (i + 1) = inst.witness 0 i + 1 := by
  rw [hL.addr hi1 hr, hd, Nat.cast_one]

/-- `aligned_wr` of a line that does not write, or of the value line, is 0; of an aligned write,
1. -/
theorem alignedWrOf_eq {ℓ : ℕ} :
    ((memAlignLine ℓ).wr = 0 → alignedWrOf ℓ = 0) ∧
    ((memAlignLine ℓ).upToDown = 0 → (memAlignLine ℓ).downToUp = 0 → alignedWrOf ℓ = 0) ∧
    ((memAlignLine ℓ).wr = 1 → (memAlignLine ℓ).upToDown + (memAlignLine ℓ).downToUp = 1 →
      alignedWrOf ℓ = 1) := by
  refine ⟨fun h => by simp [alignedWrOf, h], fun h1 h2 => by simp [alignedWrOf, h1, h2],
    fun h1 h2 => by simp [alignedWrOf, h1, h2]⟩

/-- **`RV`.** A value row whose program reads one word proves a valid access. -/
theorem Lines.op_rv (hL : Lines publics inst L) (hp : 2 ^ 32 < p) {v : ℕ} (hv : v < memAlignAir.N)
    (hna : (memAlignLine (L v)).nonAligned = 1) (hw0 : (memAlignLine (L v)).wr = 0)
    (hlast : LineLast (L v)) :
    ∃ op : AlignOp p, op.Valid ∧ op.msg = rowMsg publics inst v ∧
      op.wordMsgs = (progOffs (L v)).map (fun δ => rowMsg publics inst ((v : ℤ) + δ).toNat) := by
  have hp16 : 2 ^ 16 < p := by omega
  have hℓ := (hL.row v hv).line
  obtain ⟨hu, hd, hres, -, -, -⟩ := line_value _ hℓ hna
  obtain ⟨hpc, hda, hreach, hwid, -, hw1, hu1, hs1⟩ := line_rv _ hℓ hna hw0 hlast
  obtain ⟨h1, hprev⟩ := hL.prev hp16 hv hpc
  have hoff := (memAlignLine_bounds _ hℓ).2.2.2.2.1
  set o := OFFSET (L v) with ho
  set w := WIDTH (L v) with hw
  -- the row before: `R`, the word
  set r := v - 1 with hr
  have hrv : r + 1 = v := by omega
  rw [← hprev] at hw1 hu1 hs1
  have hr1 : r + 1 < memAlignAir.N := by omega
  obtain ⟨hval, hv1, hv2⟩ := hL.value_limbs hp hv hna
  have htwo : ¬ 8 < o + w := by omega
  refine ⟨⟨false, inst.witness 0 v, o, w, inst.witness 28 v,
    (inst.witness 30 v, inst.witness 31 v), bytesN (rb inst r) 8, bytesN (rb inst r) 8⟩,
    AlignOp.valid_mk (x := rb inst r) (y := rb inst r) (z := vbytes inst L v) (n := 8)
      (by simp [htwo]) (hL.rb_lt (by omega)) (hL.rb_lt (by omega)) (hL.vbytes_lt hv) rfl rfl
      hoff (by omega) (memAlignLine_nonAligned _ hℓ hna).1 hreach ⟨hv1, hv2⟩ hval
      (fun _ => ⟨fun t ht => ?_, fun t ht ht8 => hL.value_zeros hp hv hna hw0 t ht ht8,
        fun _ _ => rfl⟩) (by simp), ?_, ?_⟩
  · -- the bytes of the access, copied down from the word
    have := hL.copy_down hr1 hu1 (j := o + t) (by omega) (by rw [hs1 _ (by omega)]; simp; omega)
    show rb inst v ((o + t) % 8) = rb inst r (o + t)
    rw [Nat.mod_eq_of_lt (by omega), ← this, hrv]
  · simp only [AlignOp.msg, rowMsg, hL.access hv, hw0]
    rfl
  · have hs := hL.step hr1 (by rw [hrv]; exact hres)
    have ha := hL.addr_same hr1 (by rw [hrv]; exact hres) (by rw [hrv]; exact hda)
    rw [hrv, alignedWrOf_eq.2.1 hu hd, alignedWrOf_eq.1 hw1] at hs
    rw [hrv] at ha
    simp only [Nat.cast_zero, sub_zero] at hs
    simp only [progOffs, hw0, hlast, zero_ne_one, ite_false, ite_true, List.map_cons,
      List.map_nil, AlignOp.wordMsgs, AlignOp.twoWords, htwo, Bool.false_eq_true]
    rw [show ((v : ℤ) + -1).toNat = r by omega, hL.aligned_msg (by omega) (Or.inl hu1), hw1, hs,
      ha, Nat.mod_eq_of_lt (by simpa using bytesN_lt (hL.rb_lt (i := r) (by omega)))]
    rfl

/-- **`RWV`.** A value row whose program writes one word proves a valid access. -/
theorem Lines.op_rwv (hL : Lines publics inst L) (hp : 2 ^ 32 < p) {v : ℕ} (hv : v < memAlignAir.N)
    (hna : (memAlignLine (L v)).nonAligned = 1) (hw0 : (memAlignLine (L v)).wr = 1)
    (hlast : LineLast (L v)) :
    ∃ op : AlignOp p, op.Valid ∧ op.msg = rowMsg publics inst v ∧
      op.wordMsgs = (progOffs (L v)).map (fun δ => rowMsg publics inst ((v : ℤ) + δ).toNat) := by
  have hp16 : 2 ^ 16 < p := by omega
  have hℓ := (hL.row v hv).line
  obtain ⟨hu, hd, hres, -, -, -⟩ := line_value _ hℓ hna
  obtain ⟨h2, hpc, hpc1, hda, hda1, hreach, hwid, -, hwa, hua, hsa, hresb, hwb, hub, hdb, hsb⟩ :=
    line_rwv _ hℓ hna hw0 hlast
  obtain ⟨h1, hprev⟩ := hL.prev hp16 hv hpc
  obtain ⟨hv2', hprev'⟩ := hL.prev hp16 (i := v - 1) (by omega) (by rw [hprev]; exact hpc1)
  rw [hprev, show L v - 1 - 1 = L v - 2 by omega] at hprev'
  have hoff := (memAlignLine_bounds _ hℓ).2.2.2.2.1
  set o := OFFSET (L v) with ho
  set w := WIDTH (L v) with hw
  -- the rows before: `R` and `W` of the word
  set a := v - 1 - 1 with ha
  set b := v - 1 with hb
  have hab : a + 1 = b := by omega
  have hbv : b + 1 = v := by omega
  rw [← hprev'] at hwa hua hsa
  rw [← hprev] at hda1 hresb hwb hub hdb hsb
  obtain ⟨hval, hv1, hv2⟩ := hL.value_limbs hp hv hna
  have htwo : ¬ 8 < o + w := by omega
  refine ⟨⟨true, inst.witness 0 v, o, w, inst.witness 28 v,
    (inst.witness 30 v, inst.witness 31 v), bytesN (rb inst a) 8, bytesN (rb inst b) 8⟩,
    AlignOp.valid_mk (x := rb inst a) (y := rb inst b) (z := vbytes inst L v) (n := 8)
      (by simp [htwo]) (hL.rb_lt (by omega)) (hL.rb_lt (by omega)) (hL.vbytes_lt hv) rfl rfl
      hoff (by omega) (memAlignLine_nonAligned _ hℓ hna).1 hreach ⟨hv1, hv2⟩ hval
      (by simp) (fun _ => ⟨fun t ht => ?_, fun k hk hout => ?_⟩), ?_, ?_⟩
  · -- the bytes of the access, copied down to the value
    have := hL.copy_down (i := b) (by omega) hub (j := o + t) (by omega)
      (by rw [hsb _ (by omega)]; simp; omega)
    show rb inst b (o + t) = rb inst v ((o + t) % 8)
    rw [Nat.mod_eq_of_lt (by omega), ← this, hbv]
  · -- the bytes around them, copied down from the word read
    have := hL.copy_down (i := a) (by omega) hua (j := k) hk (by rw [hsa _ hk]; simp; omega)
    rw [← this, hab]
  · simp only [AlignOp.msg, rowMsg, hL.access hv, hw0]
    rfl
  · have hs := hL.step (i := b) (by omega) (by rw [hbv]; exact hres)
    have hs' := hL.step (i := a) (by omega) (by rw [hab]; exact hresb)
    have hav := hL.addr_same (i := b) (by omega) (by rw [hbv]; exact hres) (by rw [hbv]; exact hda)
    have hab' := hL.addr_same (i := a) (by omega) (by rw [hab]; exact hresb)
      (by rw [hab]; exact hda1)
    rw [hbv, alignedWrOf_eq.2.1 hu hd, alignedWrOf_eq.2.2 hwb (by omega)] at hs
    rw [hab, alignedWrOf_eq.2.2 hwb (by omega), alignedWrOf_eq.1 hwa] at hs'
    rw [hbv] at hav
    rw [hab] at hab'
    simp only [Nat.cast_zero, Nat.cast_one, sub_zero] at hs hs'
    have hsb' : inst.witness 28 b = inst.witness 28 v + 1 := by linear_combination -hs
    have hsa' : inst.witness 28 a = inst.witness 28 v := by linear_combination hsb' - hs'
    simp only [progOffs, hw0, hlast, ite_true, List.map_cons, List.map_nil, AlignOp.wordMsgs,
      AlignOp.twoWords, htwo, ite_false]
    rw [show ((v : ℤ) + -2).toNat = a by omega, show ((v : ℤ) + -1).toNat = b by omega,
      hL.aligned_msg (by omega) (Or.inl hua), hL.aligned_msg (by omega) (Or.inl hub), hwa, hwb,
      hsa', hsb', hav, hab',
      Nat.mod_eq_of_lt (by simpa using bytesN_lt (hL.rb_lt (i := a) (by omega))),
      Nat.mod_eq_of_lt (by simpa using bytesN_lt (hL.rb_lt (i := b) (by omega)))]
    rfl

omit [Fact p.Prime] in
/-- The 16 bytes of two words, `f` then `g`, are the first word and `2⁶⁴` times the second. -/
theorem bytes16 {f g : ℕ → ℕ} (hf : ∀ k < 8, f k < 256) :
    bytesN (fun k => if k < 8 then f k else g (k - 8)) 16 % 2 ^ 64 = bytesN f 8 ∧
      bytesN (fun k => if k < 8 then f k else g (k - 8)) 16 / 2 ^ 64 = bytesN g 8 := by
  have e : bytesN (fun k => if k < 8 then f k else g (k - 8)) 16 =
      bytesN f 8 + 2 ^ 64 * bytesN g 8 := by
    rw [show (16 : ℕ) = 8 + 8 from rfl, bytesN_split,
      bytesN_congr (n := 8) (x := fun k => if k < 8 then f k else g (k - 8)) (y := f)
        (fun k hk => by simp [hk]),
      bytesN_congr (n := 8) (x := fun k => if 8 + k < 8 then f (8 + k) else g (8 + k - 8)) (y := g)
        (fun k _ => by simp)]
    norm_num
  have hlt : bytesN f 8 < 2 ^ 64 := by simpa using bytesN_lt hf
  rw [e]
  omega

/-- The bytes of two words, `f` then `g`, are bytes. -/
theorem bytes16_lt {f g : ℕ → ℕ} (hf : ∀ k < 8, f k < 256) (hg : ∀ k < 8, g k < 256) :
    ∀ k < 16, (fun k => if k < 8 then f k else g (k - 8)) k < 256 := by
  intro k hk
  dsimp only
  split_ifs with h
  · exact hf k h
  · exact hg _ (by omega)

/-- **`RVR`.** A value row whose program reads two words proves a valid access. -/
theorem Lines.op_rvr (hL : Lines publics inst L) (hp : 2 ^ 32 < p) {v : ℕ} (hv : v < memAlignAir.N)
    (hna : (memAlignLine (L v)).nonAligned = 1) (hw0 : (memAlignLine (L v)).wr = 0)
    (hlast : ¬ LineLast (L v)) :
    ∃ op : AlignOp p, op.Valid ∧ op.msg = rowMsg publics inst v ∧
      op.wordMsgs = (progOffs (L v)).map (fun δ => rowMsg publics inst ((v : ℤ) + δ).toNat) := by
  have hp16 : 2 ^ 16 < p := by omega
  have hℓ := (hL.row v hv).line
  obtain ⟨hu, hd, hres, -, -, -⟩ := line_value _ hℓ hna
  obtain ⟨hpc, -, hda, htwo, hoff, hw8, -, hwa, hua, hsa, hresc, hwc, -, hdc, hdac, -, hsc⟩ :=
    line_rvr _ hℓ hna hw0 hlast
  obtain ⟨h1, hprev⟩ := hL.prev hp16 hv hpc
  obtain ⟨hc1, hnext⟩ := hL.fwd hp16 hv hlast
  have hwid := (memAlignLine_bounds _ hℓ).2.2.2.2.2.1
  have hwpos := (memAlignLine_nonAligned _ hℓ hna).2.1
  set o := OFFSET (L v) with ho
  set w := WIDTH (L v) with hw
  -- the rows around: `R` of the first word, `R` of the second
  set a := v - 1 with ha
  set c := v + 1 with hc
  have hav : a + 1 = v := by omega
  rw [← hprev] at hwa hua hsa
  rw [← hnext] at hresc hwc hdc hdac hsc
  obtain ⟨hval, hv1, hv2⟩ := hL.value_limbs hp hv hna
  have hxa := hL.rb_lt (i := a) (by omega)
  have hxc := hL.rb_lt (i := c) hc1
  refine ⟨⟨false, inst.witness 0 v, o, w, inst.witness 28 v,
    (inst.witness 30 v, inst.witness 31 v),
    bytesN (fun k => if k < 8 then rb inst a k else rb inst c (k - 8)) 16,
    bytesN (fun k => if k < 8 then rb inst a k else rb inst c (k - 8)) 16⟩,
    AlignOp.valid_mk (z := vbytes inst L v) (n := 16) (by simp [htwo]) (bytes16_lt hxa hxc)
      (bytes16_lt hxa hxc) (hL.vbytes_lt hv) rfl rfl hoff (by omega)
      (memAlignLine_nonAligned _ hℓ hna).1 (by omega) ⟨hv1, hv2⟩ hval
      (fun _ => ⟨fun t ht => ?_, fun t ht ht8 => hL.value_zeros hp hv hna hw0 t ht ht8,
        fun _ _ => rfl⟩) (by simp), ?_, ?_⟩
  · show rb inst v ((o + t) % 8) = if o + t < 8 then rb inst a (o + t) else rb inst c (o + t - 8)
    split_ifs with h8
    · -- a byte of the first word, copied down
      have := hL.copy_down (i := a) (by omega) hua (j := o + t) h8
        (by rw [hsa _ h8]; split_ifs <;> omega)
      rw [Nat.mod_eq_of_lt h8, ← this, hav]
    · -- a byte of the second word, copied up
      have := hL.copy_up (i := v) hc1 hdc (j := o + t - 8) (by omega)
        (by rw [hsc _ (by omega)]; split_ifs <;> omega)
      rw [show (o + t) % 8 = o + t - 8 by omega, ← this]
  · simp only [AlignOp.msg, rowMsg, hL.access hv, hw0]
    rfl
  · have hs := hL.step (i := a) (by omega) (by rw [hav]; exact hres)
    have hs' := hL.step (i := v) hc1 hresc
    have haa := hL.addr_same (i := a) (by omega) (by rw [hav]; exact hres) (by rw [hav]; exact hda)
    have hac := hL.addr_succ (i := v) hc1 hresc hdac
    rw [hav, alignedWrOf_eq.2.1 hu hd, alignedWrOf_eq.1 hwa] at hs
    rw [alignedWrOf_eq.1 hwc, alignedWrOf_eq.2.1 hu hd] at hs'
    rw [hav] at haa
    simp only [Nat.cast_zero, sub_zero] at hs hs'
    obtain ⟨e1, e2⟩ := bytes16 (g := rb inst c) hxa
    simp only [progOffs, hw0, hlast, zero_ne_one, ite_false, List.map_cons, List.map_nil,
      AlignOp.wordMsgs, AlignOp.twoWords, htwo, ite_true, Bool.false_eq_true]
    rw [show ((v : ℤ) + -1).toNat = a by omega, show ((v : ℤ) + 1).toNat = c by omega,
      hL.aligned_msg (by omega) (Or.inl hua), hL.aligned_msg hc1 (Or.inr hdc), hwa, hwc,
      ← hs, hs', hac, haa, e1, e2]
    rfl

/-- **`RWVWR`.** A value row whose program writes two words proves a valid access. -/
theorem Lines.op_rwvwr (hL : Lines publics inst L) (hp : 2 ^ 32 < p) {v : ℕ}
    (hv : v < memAlignAir.N)
    (hna : (memAlignLine (L v)).nonAligned = 1) (hw0 : (memAlignLine (L v)).wr = 1)
    (hlast : ¬ LineLast (L v)) :
    ∃ op : AlignOp p, op.Valid ∧ op.msg = rowMsg publics inst v ∧
      op.wordMsgs = (progOffs (L v)).map (fun δ => rowMsg publics inst ((v : ℤ) + δ).toNat) := by
  have hp16 : 2 ^ 16 < p := by omega
  have hℓ := (hL.row v hv).line
  obtain ⟨hu, hd, hres, -, -, -⟩ := line_value _ hℓ hna
  obtain ⟨h2, hpc, hpc1, -, hda, hdab, htwo, hoff, hw8, -, hwa, hua, hsa, hresb, hwb, hub, hdb,
    hsb, hresc, hwc, huc, hdc, hdac, hlc, hsc, hresd, hwd, -, hdd, hdad, -, hsd⟩ :=
    line_rwvwr _ hℓ hna hw0 hlast
  obtain ⟨h1, hprev⟩ := hL.prev hp16 hv hpc
  obtain ⟨hv2', hprev'⟩ := hL.prev hp16 (i := v - 1) (by omega) (by rw [hprev]; exact hpc1)
  rw [hprev, show L v - 1 - 1 = L v - 2 by omega] at hprev'
  obtain ⟨hc1, hnext⟩ := hL.fwd hp16 hv hlast
  obtain ⟨hd1, hnext'⟩ := hL.fwd hp16 hc1 (by rw [hnext]; exact hlc)
  rw [hnext, show L v + 1 + 1 = L v + 2 by omega] at hnext'
  have hwid := (memAlignLine_bounds _ hℓ).2.2.2.2.2.1
  have hwpos := (memAlignLine_nonAligned _ hℓ hna).2.1
  set o := OFFSET (L v) with ho
  set w := WIDTH (L v) with hw
  -- the rows around: `R` and `W` of the first word, `W` and `R` of the second
  set a := v - 1 - 1 with ha
  set b := v - 1 with hb
  set c := v + 1 with hc
  set d := v + 1 + 1 with hd'
  have hab : a + 1 = b := by omega
  have hbv : b + 1 = v := by omega
  rw [← hprev'] at hwa hua hsa
  rw [← hprev] at hdab hresb hwb hub hdb hsb
  rw [← hnext] at hresc hwc huc hdc hdac hsc
  rw [← hnext'] at hresd hwd hdd hdad hsd
  obtain ⟨hval, hv1, hv2⟩ := hL.value_limbs hp hv hna
  have hxa := hL.rb_lt (i := a) (by omega)
  have hxb := hL.rb_lt (i := b) (by omega)
  have hxc := hL.rb_lt (i := c) hc1
  have hxd := hL.rb_lt (i := d) hd1
  refine ⟨⟨true, inst.witness 0 v, o, w, inst.witness 28 v,
    (inst.witness 30 v, inst.witness 31 v),
    bytesN (fun k => if k < 8 then rb inst a k else rb inst d (k - 8)) 16,
    bytesN (fun k => if k < 8 then rb inst b k else rb inst c (k - 8)) 16⟩,
    AlignOp.valid_mk (z := vbytes inst L v) (n := 16) (by simp [htwo]) (bytes16_lt hxa hxd)
      (bytes16_lt hxb hxc) (hL.vbytes_lt hv) rfl rfl hoff (by omega)
      (memAlignLine_nonAligned _ hℓ hna).1 (by omega) ⟨hv1, hv2⟩ hval (by simp)
      (fun _ => ⟨fun t ht => ?_, fun k hk hout => ?_⟩), ?_, ?_⟩
  · show (if o + t < 8 then rb inst b (o + t) else rb inst c (o + t - 8)) =
      rb inst v ((o + t) % 8)
    split_ifs with h8
    · -- a byte of the first word, copied down to the value
      have := hL.copy_down (i := b) (by omega) hub (j := o + t) h8
        (by rw [hsb _ h8]; split_ifs <;> omega)
      rw [Nat.mod_eq_of_lt h8, ← this, hbv]
    · -- a byte of the second word, copied up from the value
      have := hL.copy_up (i := v) hc1 hdc (j := o + t - 8) (by omega)
        (by rw [hsc _ (by omega)]; split_ifs <;> omega)
      rw [show (o + t) % 8 = o + t - 8 by omega, this]
  · show (if k < 8 then rb inst b k else rb inst c (k - 8)) =
      (if k < 8 then rb inst a k else rb inst d (k - 8))
    split_ifs with h8
    · -- below the offset: the first word's bytes, copied down from its read
      have := hL.copy_down (i := a) (by omega) hua (j := k) h8
        (by rw [hsa _ h8]; split_ifs <;> omega)
      rw [← this, hab]
    · -- past the end: the second word's bytes, copied up to its read
      have := hL.copy_up (i := c) hd1 hdd (j := k - 8) (by omega)
        (by rw [hsd _ (by omega)]; split_ifs <;> omega)
      rw [← this]
  · simp only [AlignOp.msg, rowMsg, hL.access hv, hw0]
    rfl
  · -- the steps: reads at the access's step, writes one later
    have sb := hL.step (i := b) (by omega) (by rw [hbv]; exact hres)
    have sa := hL.step (i := a) (by omega) (by rw [hab]; exact hresb)
    have sc := hL.step (i := v) hc1 hresc
    have sd := hL.step (i := c) hd1 hresd
    rw [hbv, alignedWrOf_eq.2.1 hu hd, alignedWrOf_eq.2.2 hwb (by omega)] at sb
    rw [hab, alignedWrOf_eq.2.2 hwb (by omega), alignedWrOf_eq.1 hwa] at sa
    rw [alignedWrOf_eq.2.2 hwc (by omega), alignedWrOf_eq.2.1 hu hd] at sc
    rw [alignedWrOf_eq.1 hwd, alignedWrOf_eq.2.2 hwc (by omega)] at sd
    simp only [Nat.cast_zero, Nat.cast_one, sub_zero] at sa sb sc sd
    have eb : inst.witness 28 b = inst.witness 28 v + 1 := by linear_combination -sb
    have ea : inst.witness 28 a = inst.witness 28 v := by linear_combination eb - sa
    change inst.witness 28 c - 1 = _ at sc
    change inst.witness 28 d = _ at sd
    have ec : inst.witness 28 c = inst.witness 28 v + 1 := by linear_combination sc
    have ed : inst.witness 28 d = inst.witness 28 v := by linear_combination sd + ec
    -- the addresses: the first word's, then the next
    have ab := hL.addr_same (i := b) (by omega) (by rw [hbv]; exact hres) (by rw [hbv]; exact hda)
    have aa := hL.addr_same (i := a) (by omega) (by rw [hab]; exact hresb)
      (by rw [hab]; exact hdab)
    have ac : inst.witness 0 c = inst.witness 0 v + 1 := hL.addr_succ (i := v) hc1 hresc hdac
    have ad : inst.witness 0 d = inst.witness 0 c := hL.addr_same (i := c) hd1 hresd hdad
    rw [hbv] at ab
    rw [hab] at aa
    obtain ⟨e1, e2⟩ := bytes16 (g := rb inst d) hxa
    obtain ⟨e3, e4⟩ := bytes16 (g := rb inst c) hxb
    simp only [progOffs, hw0, hlast, ite_true, ite_false, List.map_cons, List.map_nil,
      AlignOp.wordMsgs, AlignOp.twoWords, htwo]
    rw [show ((v : ℤ) + -2).toNat = a by omega, show ((v : ℤ) + -1).toNat = b by omega,
      show ((v : ℤ) + 1).toNat = c by omega, show ((v : ℤ) + 2).toNat = d by omega,
      hL.aligned_msg (by omega) (Or.inl hua), hL.aligned_msg (by omega) (Or.inl hub),
      hL.aligned_msg hc1 (Or.inr hdc), hL.aligned_msg hd1 (Or.inr hdd), hwa, hwb, hwc, hwd,
      ea, eb, ec, ed, ad, ac, ab, aa, e1, e2, e3, e4]
    rfl

/-- **A value row proves a valid access**, from the aligned rows of its program: the access it
pushes is the access's message, and the words its program pulls are the access's word messages. -/
theorem Lines.op (hL : Lines publics inst L) (hp : 2 ^ 32 < p) {v : ℕ} (hv : v < memAlignAir.N)
    (hna : (memAlignLine (L v)).nonAligned = 1) :
    ∃ op : AlignOp p, op.Valid ∧ op.msg = rowMsg publics inst v ∧
      op.wordMsgs = (progOffs (L v)).map (fun δ => rowMsg publics inst ((v : ℤ) + δ).toNat) := by
  rcases (memAlignLine_bits _ (hL.row v hv).line).1.lt_or_eq with hw | hw
  · have hw0 : (memAlignLine (L v)).wr = 0 := by omega
    by_cases hl : LineLast (L v)
    · exact hL.op_rv hp hv hna hw0 hl
    · exact hL.op_rvr hp hv hna hw0 hl
  · by_cases hl : LineLast (L v)
    · exact hL.op_rwv hp hv hna hw hl
    · exact hL.op_rwvwr hp hv hna hw hl

/-- The multiplicity of a row on the memory bus: 1 on the value row, -1 on an aligned row, 0 on
padding. -/
theorem Lines.mult_cases (hL : Lines publics inst L) {i : ℕ} (hi : i < memAlignAir.N) :
    ((memAlignLine (L i)).nonAligned = 1 ∧
        (MemAlign.access.eval (memAlignAir.env publics inst) i).mult = 1) ∨
      (Aligned L i ∧ (MemAlign.access.eval (memAlignAir.env publics inst) i).mult = -1) ∨
      ((memAlignLine (L i)).nonAligned = 0 ∧ ¬ Aligned L i ∧
        (MemAlign.access.eval (memAlignAir.env publics inst) i).mult = 0) := by
  have hℓ := (hL.row i hi).line
  have bits := memAlignLine_bits _ hℓ
  rw [hL.access hi]
  dsimp only
  by_cases hna : (memAlignLine (L i)).nonAligned = 1
  · obtain ⟨hu, hd, -⟩ := line_value _ hℓ hna
    left
    simp [hna, hu, hd]
  · by_cases ha : Aligned L i
    · obtain ⟨-, -, hna0, hs⟩ := line_aligned _ hℓ ha
      right; left
      refine ⟨ha, ?_⟩
      rw [hna0, ← Nat.cast_add, hs]
      simp
    · have hu : (memAlignLine (L i)).upToDown = 0 := by unfold Aligned at ha; omega
      have hd : (memAlignLine (L i)).downToUp = 0 := by unfold Aligned at ha; omega
      right; right
      refine ⟨by omega, ha, ?_⟩
      simp [show (memAlignLine (L i)).nonAligned = 0 by omega, hu, hd]

end

section
variable {p : ℕ} {publics : ℕ → ZMod p} {inst : Instance (ZMod p)}

/-- MemAlign's bus terms are all on rows. -/
theorem memAlignAir_rowTerms : memAlignAir.rowTerms =
    [MemAlign.rangeRegs 0, MemAlign.rangeRegs 2, MemAlign.rangeRegs 4, MemAlign.rangeRegs 6,
      MemAlign.readRom, MemAlign.access] := by
  simp [Air.rowTerms, memAlignAir, MemAlign.rangeRegs, MemAlign.readRom, MemAlign.access]

/-- MemAlign has no bus term for the instance. -/
theorem memAlignAir_instanceInteractions : memAlignAir.instanceInteractions publics inst = [] := by
  simp [Air.instanceInteractions, Air.instanceTerms, memAlignAir, MemAlign.rangeRegs,
    MemAlign.readRom, MemAlign.access]

/-- On one row, MemAlign sends `m` on the memory bus with multiplicity `s` once if its access term
does, and otherwise not. -/
theorem memAlignAir_countP_row (i : ℕ) (m : Array (ZMod p)) (s : ZMod p) :
    (memAlignAir.rowInteractions publics inst i).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = s) =
      if (MemAlign.access.eval (memAlignAir.env publics inst) i).mult = s ∧
          rowMsg publics inst i = m
      then 1 else 0 := by
  rw [Air.rowInteractions, memAlignAir_rowTerms]
  have hr (j : ℕ) : (MemAlign.rangeRegs j).busId ≠ MEMORY_BUS_ID := by
    simp [MemAlign.rangeRegs, MEMORY_BUS_ID, DUAL_RANGE_BYTE_BUS_ID]
  have hrom : MemAlign.readRom.busId ≠ MEMORY_BUS_ID := by
    simp [MemAlign.readRom, MEMORY_BUS_ID, MEMORY_ALIGN_ROM_BUS_ID]
  have hacc : MemAlign.access.busId = MEMORY_BUS_ID := rfl
  simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil, BusTerm.eval_busId,
    hr, hrom, hacc, false_and, true_and, decide_false, decide_eq_true_eq, rowMsg]
  by_cases h1 : (MemAlign.access.eval (memAlignAir.env publics inst) i).mult = s <;>
    by_cases h2 : (MemAlign.access.eval (memAlignAir.env publics inst) i).msg = m <;> simp [h1, h2]

/-- The rows whose access term has multiplicity `s`. -/
def multRows (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) (s : ZMod p) : List ℕ :=
  (List.range memAlignAir.N).filter fun i =>
    (MemAlign.access.eval (memAlignAir.env publics inst) i).mult = s

/-- An instance of MemAlign sends `m` on the memory bus with multiplicity `s` as many times as its
rows of multiplicity `s` send it. -/
theorem memAlignAir_countP (m : Array (ZMod p)) (s : ZMod p) :
    (memAlignAir.interactions publics inst).countP
        (fun x => x.busId = MEMORY_BUS_ID ∧ x.msg = m ∧ x.mult = s) =
      ((multRows publics inst s).map (rowMsg publics inst)).count m := by
  rw [Air.interactions, List.countP_append, memAlignAir_instanceInteractions, List.countP_nil,
    add_zero, List.countP_flatMap, multRows, List.count_eq_countP, List.countP_map,
    List.countP_filter, ← sum_map_ite_eq_countP]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  rw [Function.comp_apply, memAlignAir_countP_row]
  simp [and_comm]

namespace MemAlign

/-- What a MemAlign instance pushes on the memory bus: the accesses of its value rows. -/
def pushes (bus : ℕ) (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) :
    List (Array (ZMod p)) :=
  if bus = MEMORY_BUS_ID then (multRows publics inst 1).map (rowMsg publics inst) else []

/-- What a MemAlign instance pulls from the memory bus: the words of its aligned rows. -/
def pulls (bus : ℕ) (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) :
    List (Array (ZMod p)) :=
  if bus = MEMORY_BUS_ID then (multRows publics inst (-1)).map (rowMsg publics inst) else []

end MemAlign

end

/-! ## What an instance proves -/

section
variable {p : ℕ} [Fact p.Prime] {publics : ℕ → ZMod p} {inst : Instance (ZMod p)} {L : ℕ → ℕ}

/-- The aligned rows of the program of value row `v`, in order. -/
def progRows (L : ℕ → ℕ) (v : ℕ) : List ℕ := (progOffs (L v)).map fun δ => ((v : ℤ) + δ).toNat

/-- The rows that push are the value rows. -/
theorem Lines.mem_multRows_one (hL : Lines publics inst L) (hp : 2 < p) {i : ℕ} :
    i ∈ multRows publics inst 1 ↔ i < memAlignAir.N ∧ (memAlignLine (L i)).nonAligned = 1 := by
  have one_ne := one_ne_neg_one (p := p) hp
  simp only [multRows, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hm⟩
    refine ⟨hi, ?_⟩
    rcases hL.mult_cases hi with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
    · exact h
    · exact absurd (hm.symm.trans h) one_ne
    · exact absurd (hm.symm.trans h) one_ne_zero
  · rintro ⟨hi, hna⟩
    refine ⟨hi, ?_⟩
    rcases hL.mult_cases hi with ⟨-, h⟩ | ⟨ha, -⟩ | ⟨h, -, -⟩
    · exact h
    · obtain ⟨-, -, h0, -⟩ := line_aligned _ (hL.row i hi).line ha
      omega
    · omega

/-- The rows that pull are the aligned rows. -/
theorem Lines.mem_multRows_neg (hL : Lines publics inst L) (hp : 2 < p) {i : ℕ} :
    i ∈ multRows publics inst (-1) ↔ i < memAlignAir.N ∧ Aligned L i := by
  have one_ne := one_ne_neg_one (p := p) hp
  simp only [multRows, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hm⟩
    refine ⟨hi, ?_⟩
    rcases hL.mult_cases hi with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
    · exact absurd (h.symm.trans hm) one_ne
    · exact h
    · exact absurd (h.symm.trans hm) (neg_ne_zero.2 one_ne_zero).symm
  · rintro ⟨hi, ha⟩
    refine ⟨hi, ?_⟩
    rcases hL.mult_cases hi with ⟨hna, -⟩ | ⟨-, h⟩ | ⟨-, h, -⟩
    · obtain ⟨-, -, h0, -⟩ := line_aligned _ (hL.row i hi).line ha
      omega
    · exact h
    · exact absurd ha h

/-- **The accesses of value rows.** Value rows prove valid accesses: their messages are the
accesses', and the words their programs pull are the accesses' words. -/
theorem Lines.ops (hL : Lines publics inst L) (hp : 2 ^ 32 < p) : ∀ l : List ℕ,
    (∀ v ∈ l, v < memAlignAir.N ∧ (memAlignLine (L v)).nonAligned = 1) →
    ∃ ops : List (AlignOp p), (∀ op ∈ ops, op.Valid) ∧
      ops.map AlignOp.msg = l.map (rowMsg publics inst) ∧
      ops.flatMap AlignOp.wordMsgs = (l.flatMap (progRows L)).map (rowMsg publics inst)
  | [], _ => ⟨[], by simp, rfl, rfl⟩
  | v :: l, h => by
    obtain ⟨hv, hna⟩ := h v (by simp)
    obtain ⟨op, hop, hmsg, hwords⟩ := hL.op hp hv hna
    obtain ⟨ops, hops, hmsgs, hwordss⟩ := hL.ops hp l fun v' hv' => h v' (by simp [hv'])
    refine ⟨op :: ops, ?_, ?_, ?_⟩
    · intro o ho
      rcases List.mem_cons.1 ho with rfl | ho
      · exact hop
      · exact hops o ho
    · simp [hmsg, hmsgs]
    · simp only [List.flatMap_cons, List.map_append, hwords, hwordss, progRows, List.map_map]
      rfl

/-- **The pulls are the programs' words.** The aligned rows are the rows of the value rows'
programs, each once. -/
theorem Lines.aligned_perm (hL : Lines publics inst L) (hp : 2 ^ 16 < p) :
    (multRows publics inst (-1)).Perm ((multRows publics inst 1).flatMap (progRows L)) := by
  have hp2 : 2 < p := by omega
  have hV := fun {i : ℕ} => hL.mem_multRows_one hp2 (i := i)
  have hA := fun {i : ℕ} => hL.mem_multRows_neg hp2 (i := i)
  -- a row of a program, as an offset from its value row
  have mem_prog {v i : ℕ} (hv : v ∈ multRows publics inst 1) (hi : i ∈ progRows L v) :
      ∃ δ ∈ progOffs (L v), (i : ℤ) = v + δ ∧ i < memAlignAir.N ∧ Aligned L i := by
    obtain ⟨hv, hna⟩ := hV.1 hv
    obtain ⟨δ, hδ, rfl⟩ := List.mem_map.1 hi
    obtain ⟨h0, hlt, -, ha⟩ := hL.member hp hv hna δ hδ
    exact ⟨δ, hδ, by omega, hlt, ha⟩
  have nodupV : (multRows publics inst 1).Nodup := List.nodup_range.filter _
  have nodupA : (multRows publics inst (-1)).Nodup := List.nodup_range.filter _
  rw [List.perm_ext_iff_of_nodup nodupA]
  · intro i
    rw [hA, List.mem_flatMap]
    constructor
    · rintro ⟨hi, ha⟩
      obtain ⟨v, hv, hna, δ, hδ, e⟩ := hL.owner hp hi ha
      exact ⟨v, hV.2 ⟨hv, hna⟩, List.mem_map.2 ⟨δ, hδ, by omega⟩⟩
    · rintro ⟨v, hv, hi⟩
      obtain ⟨-, -, -, hlt, ha⟩ := mem_prog hv hi
      exact ⟨hlt, ha⟩
  · rw [List.nodup_flatMap]
    constructor
    · -- the rows of one program are distinct
      intro v hv
      refine List.Nodup.map_on (fun δ hδ δ' hδ' e => ?_) ?_
      · obtain ⟨hv', hna⟩ := hV.1 hv
        have := (hL.member hp hv' hna δ hδ).1
        have := (hL.member hp hv' hna δ' hδ').1
        omega
      · unfold progOffs
        split_ifs <;> decide
    · -- two programs share no row
      refine nodupV.imp_of_mem fun {v v'} hv hv' hne => ?_
      intro i hi hi'
      obtain ⟨δ, hδ, e, -⟩ := mem_prog hv hi
      obtain ⟨δ', hδ', e', -⟩ := mem_prog hv' hi'
      obtain ⟨hvN, hna⟩ := hV.1 hv
      obtain ⟨hvN', hna'⟩ := hV.1 hv'
      exact hne (hL.owner_unique hp hvN hvN' hna hna' hδ hδ' (by omega))

/-- **What MemAlign proves.** An instance is a list of valid accesses: it pushes their messages,
and pulls the words they read and write, up to order. -/
def MemAlignSpec (publics : ℕ → ZMod p) (inst : Instance (ZMod p)) : Prop :=
  ∃ ops : List (AlignOp p), (∀ op ∈ ops, op.Valid) ∧
    (MemAlign.pushes MEMORY_BUS_ID publics inst).Perm (ops.map AlignOp.msg) ∧
    (MemAlign.pulls MEMORY_BUS_ID publics inst).Perm (ops.flatMap AlignOp.wordMsgs)

/-- An instance whose rows are lines of the ROM proves its accesses. -/
theorem Lines.spec (hL : Lines publics inst L) (hp : 2 ^ 32 < p) : MemAlignSpec publics inst := by
  obtain ⟨ops, hv, hm, hw⟩ := hL.ops hp (multRows publics inst 1)
    (fun v hv => (hL.mem_multRows_one (by omega)).1 hv)
  refine ⟨ops, hv, ?_, ?_⟩
  · simp [MemAlign.pushes, hm]
  · simp only [MemAlign.pulls, ite_true, hw]
    exact (hL.aligned_perm (by omega)).map _

/-- **The rows are lines.** On an instance with rows whose constraints hold and whose lookups of
the ROM and of bytes get their guarantees, each row is a line of the ROM. -/
theorem memAlignAir_lines {channels : Channels (ZMod p)}
    (h_rom : channels MEMORY_ALIGN_ROM_BUS_ID = memAlignRom.toRaw)
    (h_byte : channels DUAL_RANGE_BYTE_BUS_ID = dualByte.toRaw) (hp : 2 ^ 16 < p)
    {buses : List ℕ} (hc : memAlignAir.ConstraintsHold publics inst)
    (hg : memAlignAir.Guarantees channels buses publics inst)
    (hrom : MEMORY_ALIGN_ROM_BUS_ID ∈ buses) (hbyte : DUAL_RANGE_BYTE_BUS_ID ∈ buses) :
    ∃ L, Lines publics inst L := by
  classical
  refine ⟨fun i => if h : i < memAlignAir.N then
    (memAlignAir_rowLine h_rom h_byte hp hc hg hrom hbyte h).choose else 0, fun i hi => ?_, hc⟩
  simp only [hi, ↓reduceDIte]
  exact (memAlignAir_rowLine h_rom h_byte hp hc hg hrom hbyte hi).choose_spec

/-- MemAlign proves its accesses, from its constraints and its lookups of the ROM and of bytes. -/
theorem memAlignAir_spec {channels : Channels (ZMod p)}
    (h_rom : channels MEMORY_ALIGN_ROM_BUS_ID = memAlignRom.toRaw)
    (h_byte : channels DUAL_RANGE_BYTE_BUS_ID = dualByte.toRaw) (hp : 2 ^ 32 < p)
    {buses : List ℕ} (hc : memAlignAir.ConstraintsHold publics inst)
    (hg : memAlignAir.Guarantees channels buses publics inst)
    (hrom : MEMORY_ALIGN_ROM_BUS_ID ∈ buses) (hbyte : DUAL_RANGE_BYTE_BUS_ID ∈ buses) :
    MemAlignSpec publics inst := by
  obtain ⟨L, hL⟩ := memAlignAir_lines h_rom h_byte (by omega) hc hg hrom hbyte
  exact hL.spec hp

omit [Fact p.Prime] in
/-- Every interaction of MemAlign on the memory bus is the access term of a row. -/
theorem memAlignAir_mem_memory {x : Interaction (ZMod p)}
    (hx : x ∈ memAlignAir.interactions publics inst) (h_bus : x.busId = MEMORY_BUS_ID) :
    ∃ i < memAlignAir.N, x = MemAlign.access.eval (memAlignAir.env publics inst) i := by
  obtain ⟨t, ht, ⟨-, i, hi, rfl⟩ | ⟨hscope, rfl⟩⟩ := Air.mem_interactions_terms hx
  · refine ⟨i, hi, ?_⟩
    simp only [memAlignAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | simp [MemAlign.rangeRegs, MemAlign.readRom, MEMORY_BUS_ID, DUAL_RANGE_BYTE_BUS_ID,
          MEMORY_ALIGN_ROM_BUS_ID] at h_bus
  · simp only [memAlignAir, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [MemAlign.rangeRegs, MemAlign.readRom, MemAlign.access] at hscope

/-- **The ledger.** On the memory bus, a MemAlign instance whose constraints hold and whose lookups
of the ROM and of bytes get their guarantees has multiplicities `0`, `1` and `-1` only: it pushes
the accesses of its value rows and pulls the words of its aligned rows. It needs the ROM: that a
row is not both a value and an aligned row, and so not of multiplicity 0 - 1 + …, is the ROM's. -/
theorem memAlignAir_ledger {channels : Channels (ZMod p)}
    (h_rom : channels MEMORY_ALIGN_ROM_BUS_ID = memAlignRom.toRaw)
    (h_byte : channels DUAL_RANGE_BYTE_BUS_ID = dualByte.toRaw) (hp : 2 ^ 16 < p) {bus : ℕ}
    (hbus : bus ∈ [MEMORY_BUS_ID]) (hc : memAlignAir.ConstraintsHold publics inst)
    (hg : memAlignAir.Guarantees channels [MEMORY_ALIGN_ROM_BUS_ID, DUAL_RANGE_BYTE_BUS_ID]
      publics inst) :
    UnitMultsOn bus (memAlignAir.interactions publics inst) ∧
    (pushesOn bus (memAlignAir.interactions publics inst)).Perm (MemAlign.pushes bus publics inst) ∧
    (pullsOn bus (memAlignAir.interactions publics inst)).Perm
        (MemAlign.pulls bus publics inst) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbus
  subst hbus
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hxb
    obtain ⟨i, hi, rfl⟩ := memAlignAir_mem_memory hx hxb
    obtain ⟨L, hL⟩ := memAlignAir_lines h_rom h_byte hp hc hg (by simp) (by simp)
    rcases hL.mult_cases hi with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inl h
  · rw [List.perm_iff_count]
    intro m
    rw [count_pushesOn, memAlignAir_countP]
    simp [MemAlign.pushes]
  · rw [List.perm_iff_count]
    intro m
    rw [count_pullsOn, memAlignAir_countP]
    simp [MemAlign.pulls]

/-- MemAlign meets its requirements by its constraints alone: its lookups ask nothing of the
tables, and its pushes and pulls on the memory bus, a counted bus, carry no requirement. -/
theorem memAlignAir_requirements (channels : Channels (ZMod p))
    (h_rom : channels MEMORY_ALIGN_ROM_BUS_ID = memAlignRom.toRaw)
    (h_byte : channels DUAL_RANGE_BYTE_BUS_ID = dualByte.toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw) (publics : ℕ → ZMod p)
    (inst : Instance (ZMod p))
    (hc : memAlignAir.ConstraintsHold publics inst) : memAlignAir.Requirements channels
    publics inst := by
  intro x hx
  refine Air.requirements_of_terms (Q := []) (fun t ht _ _ inst _ i _ => ?_) publics inst hc
    x hx (by simp)
  simp only [memAlignAir, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact rangeDualByte_requirements h_byte _ _ _ _ _ (by simp)
    | exact memAlignRomLookup_requirements h_rom _ _ _ _ _ _ _ _
    | exact BusTerm.counted_requirements h_mem

/-- **MemAlign is sound**: it meets its requirements, and proves its accesses. -/
theorem memAlignAir_soundness (channels : Channels (ZMod p))
    (h_rom : channels MEMORY_ALIGN_ROM_BUS_ID = memAlignRom.toRaw)
    (h_byte : channels DUAL_RANGE_BYTE_BUS_ID = dualByte.toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw) (hp : 2 ^ 32 < p) :
    memAlignAir.Soundness channels [MEMORY_ALIGN_ROM_BUS_ID, DUAL_RANGE_BYTE_BUS_ID]
      MemAlignSpec := fun publics inst hc hg =>
  ⟨memAlignAir_requirements channels h_rom h_byte h_mem publics inst hc,
    memAlignAir_spec h_rom h_byte hp hc hg (by simp) (by simp)⟩

/-- MemAlign as a formal AIR: it relies on the ROM and on the byte table, both grounded, adds no
requirement that needs a guarantee, and counts the memory bus, where its ledger needs the ROM. -/
def memAlignFormal (channels : Channels (ZMod p))
    (h_rom : channels MEMORY_ALIGN_ROM_BUS_ID = memAlignRom.toRaw)
    (h_byte : channels DUAL_RANGE_BYTE_BUS_ID = dualByte.toRaw)
    (h_mem : channels MEMORY_BUS_ID = memory.toRaw) (hp : 2 ^ 32 < p) :
    FormalAir (ZMod p) channels where
  air := memAlignAir
  Spec := MemAlignSpec
  guaranteeBuses := [MEMORY_ALIGN_ROM_BUS_ID, DUAL_RANGE_BYTE_BUS_ID]
  soundness := memAlignAir_soundness channels h_rom h_byte h_mem hp
  requirementBuses := []
  requirementBuses_complete publics inst hc x hx _ :=
    memAlignAir_requirements channels h_rom h_byte h_mem publics inst hc x hx
  groundBuses := [MEMORY_ALIGN_ROM_BUS_ID, DUAL_RANGE_BYTE_BUS_ID]
  countedBuses := [MEMORY_BUS_ID]
  pushes := MemAlign.pushes
  pulls := MemAlign.pulls
  ledger _ hbus _ _ hc hg := memAlignAir_ledger h_rom h_byte (by omega) hbus hc hg

end

end Zisk
