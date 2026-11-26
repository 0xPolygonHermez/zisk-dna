import PilLean.Security.Air
import PilLean.Security.BusTerm
import PilLean.Std.Lookup
import PilLean.Utils.ZMod
import Zisk.Buses

/-!
# MemAlign's ROM

The programs MemAlign runs, as a table of lines `[PC, DELTA_PC, DELTA_ADDR, OFFSET, WIDTH, FLAGS]`
that it looks up on every row. MemAlign proves a memory access that is not an aligned word (a width
of 1, 2 or 4 bytes, or an offset in its word) from aligned accesses to the one or two words it
touches. It does so by running one of four short programs, one line per row:

* `RV`, a read within one word: read the word (`R`), then give the value (`V`);
* `RWV`, a write within one word: read the word, write it back with the value in it (`W`), then
  give the value;
* `RVR`, a read across two words: read the first, give the value, read the second;
* `RWVWR`, a write across two words: read and write the first, give the value, write and read the
  second.

Each program comes once for every offset and width it serves, which `OFFSET` and `WIDTH` list:
the program's first line starts it (`reset = 1`), at `PC = 0`, and `DELTA_PC` jumps to its next
line, whose `PC` is the line it comes from; its last line jumps back to 0. `DELTA_ADDR` is 1 on a
line of the second word. `FLAGS` packs the line's selectors: the bytes `sel` it uses, whether it
writes (`wr`), whether it starts a program (`reset`), whether it is an aligned access of the first
word (`sel_up_to_down`) or of the second (`sel_down_to_up`), whether it gives the value
(`is_non_aligned_op`), and, on a read's value line, whether the width is below 8, 4 or 2.

## Differences from ZisK

* `N` is fixed to `MEM_ALIGN_ROM_SIZE = 2⁸`, the least ZisK allows: every line past the programs
  is padding, as in ZisK.
-/

namespace Zisk

open PilLean

open PilLean.Utils

open PilLean.Std

/-! ## The Columns `OFFSET` and `WIDTH` -/

/-- `[l]:n`: the list `l`, `n` times. -/
def rep (l : List ℕ) (n : ℕ) : List ℕ := (List.replicate n l).flatten

/-- The number of lines of MemAlign's ROM: `P2_8`. -/
def MEM_ALIGN_ROM_SIZE : ℕ := 2 ^ 8

/-- The size of each program: `RV`, `RWV`, `RVR`, `RWVWR`. -/
def spsize : List ℕ := [2, 3, 3, 5]

/-- The offsets and widths a one-word program serves: `(0..4, [1, 2, 4])`, `(5, 6, [1, 2])`,
`(7, [1])`. -/
def ONE_WORD_COMBINATIONS : ℕ := 20

/-- The offsets and widths a two-word program serves: `(1..4, [8])`, `(5, 6, [4, 8])`,
`(7, [2, 4, 8])`. -/
def TWO_WORD_COMBINATIONS : ℕ := 11

/-- The lines of each program, all its offsets and widths: `combinations * spsize`. -/
def tsize : List ℕ :=
  [ONE_WORD_COMBINATIONS * spsize[0]!, ONE_WORD_COMBINATIONS * spsize[1]!,
    TWO_WORD_COMBINATIONS * spsize[2]!, TWO_WORD_COMBINATIONS * spsize[3]!]

/-- The lines of all programs. -/
def psize : ℕ := tsize[0]! + tsize[1]! + tsize[2]! + tsize[3]!

/-- `OFFSET`, line by line: the offset of the access each line serves, 0 on padding lines. -/
def offsetCol : List ℕ :=
  [0] ++
    (rep [0, 0] 3 ++ rep [0, 1] 3 ++ rep [0, 2] 3 ++ rep [0, 3] 3 ++ rep [0, 4] 3 ++
      rep [0, 5] 2 ++ rep [0, 6] 2 ++ [0, 7]) ++
    (rep [0, 0, 0] 3 ++ rep [0, 0, 1] 3 ++ rep [0, 0, 2] 3 ++ rep [0, 0, 3] 3 ++
      rep [0, 0, 4] 3 ++ rep [0, 0, 5] 2 ++ rep [0, 0, 6] 2 ++ [0, 0, 7]) ++
    ([0, 1, 0] ++ [0, 2, 0] ++ [0, 3, 0] ++ [0, 4, 0] ++ rep [0, 5, 0] 2 ++ rep [0, 6, 0] 2 ++
      rep [0, 7, 0] 3) ++
    ([0, 0, 1, 0, 0] ++ [0, 0, 2, 0, 0] ++ [0, 0, 3, 0, 0] ++ [0, 0, 4, 0, 0] ++
      rep [0, 0, 5, 0, 0] 2 ++ rep [0, 0, 6, 0, 0] 2 ++ rep [0, 0, 7, 0, 0] 3)

/-- `WIDTH`, line by line: the width of the access each line serves, 8 on its aligned lines and 0
on padding lines. -/
def widthCol : List ℕ :=
  [0] ++
    (rep [8, 1, 8, 2, 8, 4] 5 ++ rep [8, 1, 8, 2] 2 ++ [8, 1]) ++
    (rep [8, 8, 1, 8, 8, 2, 8, 8, 4] 5 ++ rep [8, 8, 1, 8, 8, 2] 2 ++ [8, 8, 1]) ++
    (rep [8, 8, 8] 4 ++ rep [8, 4, 8, 8, 8, 8] 2 ++ [8, 2, 8, 8, 4, 8, 8, 8, 8]) ++
    (rep [8, 8, 8, 8, 8] 4 ++ rep [8, 8, 4, 8, 8, 8, 8, 8, 8, 8] 2 ++
      [8, 8, 2, 8, 8, 8, 8, 4, 8, 8, 8, 8, 8, 8, 8])

/-- `OFFSET[i]`, 0 past the programs. -/
def OFFSET (i : ℕ) : ℕ := offsetCol.getD i 0

/-- `WIDTH[i]`, 0 past the programs. -/
def WIDTH (i : ℕ) : ℕ := widthCol.getD i 0

/-! ## The Lines -/

/-- The selectors of a line, before they are packed into `FLAGS`. -/
structure MemAlignLine where
  /-- `PC` -/
  pc : ℕ := 0
  /-- `DELTA_PC` -/
  deltaPc : ℤ := 0
  /-- `DELTA_ADDR` -/
  deltaAddr : ℕ := 0
  /-- `is_write` -/
  wr : ℕ := 0
  /-- `reset` -/
  reset : ℕ := 0
  /-- `sel[j]`, for the bytes `j < 8` of the word. -/
  sel : ℕ → Bool := fun _ => false
  /-- `sel_up_to_down` -/
  upToDown : ℕ := 0
  /-- `sel_down_to_up` -/
  downToUp : ℕ := 0
  /-- `is_non_aligned_op` -/
  nonAligned : ℕ := 0

/-- Line `i` of the ROM, as ZisK's generator makes it: padding, or a line of one of the four
programs. -/
def memAlignLine (i : ℕ) : MemAlignLine :=
  let line := i
  let prev := if i = 0 then 0 else i - 1
  if line = 0 ∨ line > psize then { reset := 1 }
  else if line < 1 + tsize[0]! then
    -- `RV`
    if line % 2 = 1 then
      { deltaPc := line, reset := 1, upToDown := 1,
        sel := fun j => decide (OFFSET (i + 1) ≤ j ∧ j < OFFSET (i + 1) + WIDTH (i + 1)) }
    else
      { pc := prev, deltaPc := -prev, sel := fun j => decide (j = OFFSET i), nonAligned := 1 }
  else if line < 1 + tsize[0]! + tsize[1]! then
    -- `RWV`
    if line % 3 = 2 then
      { deltaPc := line, reset := 1, upToDown := 1,
        sel := fun j => decide (j < OFFSET (i + 2) ∨ OFFSET (i + 2) + WIDTH (i + 2) ≤ j) }
    else if line % 3 = 0 then
      { pc := prev, deltaPc := 1, wr := 1, upToDown := 1,
        sel := fun j => decide (OFFSET (i + 1) ≤ j ∧ j < OFFSET (i + 1) + WIDTH (i + 1)) }
    else
      { pc := prev, deltaPc := -prev, wr := 1, sel := fun j => decide (j = OFFSET i), nonAligned := 1 }
  else if line < 1 + tsize[0]! + tsize[1]! + tsize[2]! then
    -- `RVR`
    if line % 3 = 2 then
      { deltaPc := line, reset := 1, upToDown := 1, sel := fun j => decide (OFFSET (i + 1) ≤ j) }
    else if line % 3 = 0 then
      { pc := prev, deltaPc := 1, sel := fun j => decide (j = OFFSET i), nonAligned := 1 }
    else
      { pc := prev, deltaPc := -prev, deltaAddr := 1, downToUp := 1,
        sel := fun j => decide (j < (OFFSET (i - 1) + WIDTH (i - 1)) % 8) }
  else if line < 1 + tsize[0]! + tsize[1]! + tsize[2]! + tsize[3]! then
    -- `RWVWR`
    if line % 5 = 4 then
      { deltaPc := line, reset := 1, upToDown := 1, sel := fun j => decide (j < OFFSET (i + 2)) }
    else if line % 5 = 0 then
      { pc := prev, deltaPc := 1, wr := 1, upToDown := 1, sel := fun j => decide (OFFSET (i + 1) ≤ j) }
    else if line % 5 = 1 then
      { pc := prev, deltaPc := 1, wr := 1, sel := fun j => decide (j = OFFSET i), nonAligned := 1 }
    else if line % 5 = 2 then
      { pc := prev, deltaPc := 1, deltaAddr := 1, wr := 1, downToUp := 1,
        sel := fun j => decide (j < (OFFSET (i - 1) + WIDTH (i - 1)) % 8) }
    else
      { pc := prev, deltaPc := -prev, downToUp := 1,
        sel := fun j => decide ((OFFSET (i - 2) + WIDTH (i - 2)) % 8 ≤ j) }
  else { reset := 1 }

/-- `sel[j]` of a line, 0 or 1. -/
def selBit (l : MemAlignLine) (j : ℕ) : ℕ := if l.sel j then 1 else 0

/-- `sel_w_lt8`, `sel_w_lt4`, `sel_w_lt2` (for `k` = 8, 4, 2) of a line serving width `w`: set when
the line gives the value of a read (`is_load_prove`) and `w < k`. -/
def wltOf (l : MemAlignLine) (w k : ℕ) : ℕ := if l.nonAligned = 1 ∧ l.wr = 0 ∧ w < k then 1 else 0

/-- The selectors of a line serving width `w`, packed as `FLAGS`. -/
def flagsOf (l : MemAlignLine) (w : ℕ) : ℕ :=
  selBit l 0 + selBit l 1 * 2 + selBit l 2 * 2 ^ 2 + selBit l 3 * 2 ^ 3 + selBit l 4 * 2 ^ 4 +
    selBit l 5 * 2 ^ 5 + selBit l 6 * 2 ^ 6 + selBit l 7 * 2 ^ 7 + l.wr * 2 ^ 8 + l.reset * 2 ^ 9 +
    l.upToDown * 2 ^ 10 + l.downToUp * 2 ^ 11 + l.nonAligned * 2 ^ 12 + wltOf l w 8 * 2 ^ 13 +
    wltOf l w 4 * 2 ^ 14 + wltOf l w 2 * 2 ^ 15

/-- `FLAGS[i]`: the selectors of line `i`, packed, with `sel_w_lt8`, `sel_w_lt4` and `sel_w_lt2`,
which a read's value line sets when its width is below 8, 4 or 2. -/
def FLAGS (i : ℕ) : ℕ := flagsOf (memAlignLine i) (WIDTH i)

/-- `PC[i]` -/
def PC (i : ℕ) : ℕ := (memAlignLine i).pc

/-- `DELTA_PC[i]` -/
def DELTA_PC (i : ℕ) : ℤ := (memAlignLine i).deltaPc

/-- `DELTA_ADDR[i]` -/
def DELTA_ADDR (i : ℕ) : ℕ := (memAlignLine i).deltaAddr

/-- The selectors of every line are bits. -/
lemma memAlignLine_bits : ∀ ℓ < MEM_ALIGN_ROM_SIZE, (memAlignLine ℓ).wr ≤ 1 ∧
    (memAlignLine ℓ).reset ≤ 1 ∧ (memAlignLine ℓ).upToDown ≤ 1 ∧ (memAlignLine ℓ).downToUp ≤ 1 ∧
    (memAlignLine ℓ).nonAligned ≤ 1 := by
  decide +kernel

/-! ## What the Lines Say -/

/-- The programs take 188 lines, after the padding line 0. -/
lemma psize_eq : psize = 188 := rfl

/-- `OFFSET` and `WIDTH` list a column for every line of the programs. -/
lemma offsetCol_length : offsetCol.length = psize + 1 ∧ widthCol.length = psize + 1 := by
  decide +kernel

/-- The entries of every line: a `PC` below the size of the ROM, a `DELTA_PC` within it, a
`DELTA_ADDR` of 0 or 1, an offset below 8, a width of 0, 1, 2, 4 or 8, and its packed flags, below
`2¹⁶`. -/
lemma memAlignLine_bounds : ∀ i < MEM_ALIGN_ROM_SIZE,
    PC i < MEM_ALIGN_ROM_SIZE ∧ -(MEM_ALIGN_ROM_SIZE : ℤ) < DELTA_PC i ∧
      DELTA_PC i < MEM_ALIGN_ROM_SIZE ∧ DELTA_ADDR i ≤ 1 ∧ OFFSET i < 8 ∧
      (WIDTH i = 0 ∨ WIDTH i = 1 ∨ WIDTH i = 2 ∨ WIDTH i = 4 ∨ WIDTH i = 8) ∧ FLAGS i < 2 ^ 16 := by
  decide +kernel

/-- **A value line is not an aligned word.** On every line that gives the value of the access
(`is_non_aligned_op`), the width is below 8, or the offset is not 0; and the bytes from the offset
fit in two words. -/
lemma memAlignLine_nonAligned : ∀ i < MEM_ALIGN_ROM_SIZE, (memAlignLine i).nonAligned = 1 →
    (WIDTH i < 8 ∨ OFFSET i ≠ 0) ∧ 0 < WIDTH i ∧ OFFSET i + WIDTH i ≤ 16 := by
  decide +kernel

/-! ## How the Lines Chain

A program's first line has `PC = 0` and jumps by `DELTA_PC` to its own number; every other line has
the number of the line before it as `PC`. So the line after line `ℓ`, whose `PC` is
`PC[ℓ] + DELTA_PC[ℓ]`, is `ℓ + 1`, or the first line of a program when that is 0.
-/

/-- A line with `PC = 0` starts a program (or is padding); any other line follows the line before
it, its `PC`. -/
lemma line_pc : ∀ ℓ < MEM_ALIGN_ROM_SIZE,
    (PC ℓ = 0 ∧ (memAlignLine ℓ).reset = 1) ∨ (PC ℓ + 1 = ℓ ∧ 1 ≤ PC ℓ) := by
  decide +kernel

/-- After line `ℓ` comes a program's first line (`PC + DELTA_PC = 0`), or line `ℓ + 1`
(`PC + DELTA_PC = ℓ`). -/
lemma line_next : ∀ ℓ < MEM_ALIGN_ROM_SIZE, (PC ℓ : ℤ) + DELTA_PC ℓ = 0 ∨
    ((PC ℓ : ℤ) + DELTA_PC ℓ = ℓ ∧ 1 ≤ ℓ ∧ ℓ + 1 < MEM_ALIGN_ROM_SIZE) := by
  decide +kernel

/-- An aligned line (`sel_up_to_down` or `sel_down_to_up`) is a whole word: offset 0, width 8,
not the value, one direction only. -/
lemma line_aligned : ∀ ℓ < MEM_ALIGN_ROM_SIZE,
    (memAlignLine ℓ).upToDown = 1 ∨ (memAlignLine ℓ).downToUp = 1 →
    OFFSET ℓ = 0 ∧ WIDTH ℓ = 8 ∧ (memAlignLine ℓ).nonAligned = 0 ∧
      (memAlignLine ℓ).upToDown + (memAlignLine ℓ).downToUp = 1 := by
  decide +kernel

/-- The value line: not aligned, its selectors one-hot at its offset, and `sel_w_lt8`, `sel_w_lt4`
and `sel_w_lt2` on a read as the width says. -/
lemma line_value : ∀ ℓ < MEM_ALIGN_ROM_SIZE, (memAlignLine ℓ).nonAligned = 1 →
    (memAlignLine ℓ).upToDown = 0 ∧ (memAlignLine ℓ).downToUp = 0 ∧ (memAlignLine ℓ).reset = 0 ∧
      (∀ j < 8, selBit (memAlignLine ℓ) j = if j = OFFSET ℓ then 1 else 0) ∧
      0 < WIDTH ℓ ∧ (WIDTH ℓ < 8 ∨ OFFSET ℓ ≠ 0) := by
  decide +kernel

/-- A line that is neither aligned nor the value is padding: no access. -/
lemma line_none : ∀ ℓ < MEM_ALIGN_ROM_SIZE, (memAlignLine ℓ).nonAligned = 0 →
    (memAlignLine ℓ).upToDown = 0 → (memAlignLine ℓ).downToUp = 0 →
    PC ℓ = 0 ∧ (PC ℓ : ℤ) + DELTA_PC ℓ = 0 := by
  decide +kernel

/-! ## The Programs, around Their Value Line

The kind of a program shows on its value line `v`: whether it writes, and whether it ends there (one
word) or goes on (two words). Each lemma gives the lines around `v`, for the access of width
`w = WIDTH[v]` at offset `o = OFFSET[v]`.
-/

/-- Line `ℓ` jumps back to a program's start: the program ends with it. -/
def LineLast (ℓ : ℕ) : Prop := (PC ℓ : ℤ) + DELTA_PC ℓ = 0

/-- Whether line `ℓ` ends its program is decidable. -/
instance (ℓ : ℕ) : Decidable (LineLast ℓ) := by unfold LineLast; infer_instance

set_option synthInstance.maxSize 2048 in
/-- **`RV`.** A read within one word: line `v - 1` reads it, passing on the bytes of the access. -/
lemma line_rv : ∀ v < MEM_ALIGN_ROM_SIZE, (memAlignLine v).nonAligned = 1 →
    (memAlignLine v).wr = 0 → LineLast v →
    1 ≤ PC v ∧ DELTA_ADDR v = 0 ∧ OFFSET v + WIDTH v ≤ 8 ∧
      (WIDTH v = 1 ∨ WIDTH v = 2 ∨ WIDTH v = 4) ∧
      (memAlignLine (v - 1)).reset = 1 ∧ (memAlignLine (v - 1)).wr = 0 ∧
      (memAlignLine (v - 1)).upToDown = 1 ∧
      (∀ j < 8, selBit (memAlignLine (v - 1)) j =
        if OFFSET v ≤ j ∧ j < OFFSET v + WIDTH v then 1 else 0) := by
  decide +kernel

set_option synthInstance.maxSize 2048 in
/-- **`RWV`.** A write within one word: line `v - 2` reads it, passing on the bytes the write
keeps; line `v - 1` writes it, passing on the bytes it writes. -/
lemma line_rwv : ∀ v < MEM_ALIGN_ROM_SIZE, (memAlignLine v).nonAligned = 1 →
    (memAlignLine v).wr = 1 → LineLast v →
    2 ≤ v ∧ 1 ≤ PC v ∧ 1 ≤ PC (v - 1) ∧ DELTA_ADDR v = 0 ∧ DELTA_ADDR (v - 1) = 0 ∧
      OFFSET v + WIDTH v ≤ 8 ∧ (WIDTH v = 1 ∨ WIDTH v = 2 ∨ WIDTH v = 4) ∧
      (memAlignLine (v - 2)).reset = 1 ∧ (memAlignLine (v - 2)).wr = 0 ∧
      (memAlignLine (v - 2)).upToDown = 1 ∧
      (∀ j < 8, selBit (memAlignLine (v - 2)) j =
        if j < OFFSET v ∨ OFFSET v + WIDTH v ≤ j then 1 else 0) ∧
      (memAlignLine (v - 1)).reset = 0 ∧ (memAlignLine (v - 1)).wr = 1 ∧
      (memAlignLine (v - 1)).upToDown = 1 ∧ (memAlignLine (v - 1)).downToUp = 0 ∧
      (∀ j < 8, selBit (memAlignLine (v - 1)) j =
        if OFFSET v ≤ j ∧ j < OFFSET v + WIDTH v then 1 else 0) := by
  decide +kernel

set_option synthInstance.maxSize 2048 in
/-- **`RVR`.** A read across two words: line `v - 1` reads the first, passing on its bytes from the
offset; line `v + 1` reads the second, at the next address, passing back its bytes below the end of
the access. -/
lemma line_rvr : ∀ v < MEM_ALIGN_ROM_SIZE, (memAlignLine v).nonAligned = 1 →
    (memAlignLine v).wr = 0 → ¬ LineLast v →
    1 ≤ PC v ∧ v + 1 < MEM_ALIGN_ROM_SIZE ∧ DELTA_ADDR v = 0 ∧ 8 < OFFSET v + WIDTH v ∧
      OFFSET v < 8 ∧ WIDTH v ≤ 8 ∧
      (memAlignLine (v - 1)).reset = 1 ∧ (memAlignLine (v - 1)).wr = 0 ∧
      (memAlignLine (v - 1)).upToDown = 1 ∧
      (∀ j < 8, selBit (memAlignLine (v - 1)) j = if OFFSET v ≤ j then 1 else 0) ∧
      (memAlignLine (v + 1)).reset = 0 ∧ (memAlignLine (v + 1)).wr = 0 ∧
      (memAlignLine (v + 1)).upToDown = 0 ∧ (memAlignLine (v + 1)).downToUp = 1 ∧
      DELTA_ADDR (v + 1) = 1 ∧ LineLast (v + 1) ∧
      (∀ j < 8, selBit (memAlignLine (v + 1)) j =
        if j < OFFSET v + WIDTH v - 8 then 1 else 0) := by
  decide +kernel

set_option synthInstance.maxSize 2048 in
/-- **`RWVWR`.** A write across two words: lines `v - 2` and `v - 1` read and write the first,
passing on the bytes below the offset and from it; lines `v + 1` and `v + 2` write and read the
second, at the next address, passing back the bytes the access writes and those the write keeps. -/
lemma line_rwvwr : ∀ v < MEM_ALIGN_ROM_SIZE, (memAlignLine v).nonAligned = 1 →
    (memAlignLine v).wr = 1 → ¬ LineLast v →
    2 ≤ v ∧ 1 ≤ PC v ∧ 1 ≤ PC (v - 1) ∧ v + 2 < MEM_ALIGN_ROM_SIZE ∧ DELTA_ADDR v = 0 ∧
      DELTA_ADDR (v - 1) = 0 ∧ 8 < OFFSET v + WIDTH v ∧ OFFSET v < 8 ∧ WIDTH v ≤ 8 ∧
      (memAlignLine (v - 2)).reset = 1 ∧ (memAlignLine (v - 2)).wr = 0 ∧
      (memAlignLine (v - 2)).upToDown = 1 ∧
      (∀ j < 8, selBit (memAlignLine (v - 2)) j = if j < OFFSET v then 1 else 0) ∧
      (memAlignLine (v - 1)).reset = 0 ∧ (memAlignLine (v - 1)).wr = 1 ∧
      (memAlignLine (v - 1)).upToDown = 1 ∧ (memAlignLine (v - 1)).downToUp = 0 ∧
      (∀ j < 8, selBit (memAlignLine (v - 1)) j = if OFFSET v ≤ j then 1 else 0) ∧
      (memAlignLine (v + 1)).reset = 0 ∧ (memAlignLine (v + 1)).wr = 1 ∧
      (memAlignLine (v + 1)).upToDown = 0 ∧ (memAlignLine (v + 1)).downToUp = 1 ∧
      DELTA_ADDR (v + 1) = 1 ∧ ¬ LineLast (v + 1) ∧
      (∀ j < 8, selBit (memAlignLine (v + 1)) j =
        if j < OFFSET v + WIDTH v - 8 then 1 else 0) ∧
      (memAlignLine (v + 2)).reset = 0 ∧ (memAlignLine (v + 2)).wr = 0 ∧
      (memAlignLine (v + 2)).upToDown = 0 ∧ (memAlignLine (v + 2)).downToUp = 1 ∧
      DELTA_ADDR (v + 2) = 0 ∧ LineLast (v + 2) ∧
      (∀ j < 8, selBit (memAlignLine (v + 2)) j =
        if OFFSET v + WIDTH v - 8 ≤ j then 1 else 0) := by
  decide +kernel

/-- The lines of the program of value line `v`, other than `v`, as offsets from `v`: the
aligned lines, in order. -/
def progOffs (v : ℕ) : List ℤ :=
  if (memAlignLine v).wr = 1 then (if LineLast v then [-2, -1] else [-2, -1, 1, 2])
  else (if LineLast v then [-1] else [-1, 1])

set_option synthInstance.maxSize 2048 in
/-- **Every aligned line has a value line.** An aligned line is in the program of a value line
within two lines of it, and the lines between follow each other. -/
lemma line_owner : ∀ ℓ < MEM_ALIGN_ROM_SIZE,
    (memAlignLine ℓ).upToDown = 1 ∨ (memAlignLine ℓ).downToUp = 1 →
    ((memAlignLine (ℓ + 1)).nonAligned = 1 ∧ ¬ LineLast ℓ ∧ -1 ∈ progOffs (ℓ + 1)) ∨
    ((memAlignLine (ℓ + 2)).nonAligned = 1 ∧ ¬ LineLast ℓ ∧ ¬ LineLast (ℓ + 1) ∧
      -2 ∈ progOffs (ℓ + 2)) ∨
    ((memAlignLine (ℓ - 1)).nonAligned = 1 ∧ 1 ≤ PC ℓ ∧ 1 ∈ progOffs (ℓ - 1)) ∨
    ((memAlignLine (ℓ - 2)).nonAligned = 1 ∧ 1 ≤ PC ℓ ∧ 1 ≤ PC (ℓ - 1) ∧
      2 ∈ progOffs (ℓ - 2)) := by
  decide +kernel

set_option synthInstance.maxSize 2048 in
/-- **An aligned line has one value line.** Of two value lines at most four lines apart, no line
is in both programs. -/
lemma line_owner_unique : ∀ v < MEM_ALIGN_ROM_SIZE, ∀ d ∈ [1, 2, 3, 4],
    (memAlignLine v).nonAligned = 1 → (memAlignLine (v + d)).nonAligned = 1 →
    ∀ δ ∈ progOffs v, ∀ δ' ∈ progOffs (v + d), (v : ℤ) + δ ≠ ((v + d : ℕ) : ℤ) + δ' := by
  decide +kernel

/-! ## The Layout, as ZisK's Witness Computes It

ZisK's witness generator (`mem_align_rom_sm.rs`) finds the first line of the program for an access
by counting the lines before it: `memAlignFirstLine` transcribes it. The ROM agrees: that line
starts a program, and its value line serves the access (`memAlignLine_layout`).
-/

/-- `calculate_possible_widths`: the widths a program serves at an offset, one word or two. -/
def possibleWidths (oneWord : Bool) (off : ℕ) : List ℕ :=
  if oneWord then
    if off ≤ 4 then [1, 2, 4] else if off ≤ 6 then [1, 2] else if off = 7 then [1] else []
  else
    if off = 0 then [] else if off ≤ 4 then [8] else if off ≤ 6 then [4, 8]
    else if off = 7 then [2, 4, 8] else []

/-- `get_first_row_idx`: the first line of program `k` (`RV`, `RWV`, `RVR`, `RWVWR`) for the access
of width `w` at offset `off`: the lines of the programs before it, then those of the offsets and
widths before it. -/
def memAlignFirstLine (k off w : ℕ) : ℕ :=
  let oneWord := decide (k < 2)
  let tableOffset := 1 + ((List.range k).map fun k' =>
    (if k' < 2 then ONE_WORD_COMBINATIONS else TWO_WORD_COMBINATIONS) * spsize[k']!).sum
  let first := if oneWord then 0 else 1
  tableOffset + ((List.range' first (off - first)).map fun o =>
      spsize[k]! * (possibleWidths oneWord o).length).sum +
    spsize[k]! * (possibleWidths oneWord off).idxOf w

/-- The line of a program that gives the value: the second, or the third if it writes first. -/
def valueLineOffset (k : ℕ) : ℕ := if k = 1 ∨ k = 3 then 2 else 1

/-- **The layout of the ROM.** For every program and every offset and width it serves, the line
ZisK's witness starts it on starts a program, and its value line serves that offset and width,
writing if the program does. -/
lemma memAlignLine_layout : ∀ k < 4, ∀ off < 8, ∀ w ∈ possibleWidths (decide (k < 2)) off,
    (memAlignLine (memAlignFirstLine k off w)).reset = 1 ∧
      (memAlignLine (memAlignFirstLine k off w + valueLineOffset k)).nonAligned = 1 ∧
      OFFSET (memAlignFirstLine k off w + valueLineOffset k) = off ∧
      WIDTH (memAlignFirstLine k off w + valueLineOffset k) = w ∧
      (memAlignLine (memAlignFirstLine k off w + valueLineOffset k)).wr =
        if k = 1 ∨ k = 3 then 1 else 0 := by
  decide +kernel

/-! ## The Channel -/

variable {p : ℕ}

/-- Messages `[pc, delta_pc, delta_addr, offset, width, flags]` of MemAlign's ROM: a line of the
ROM, with `DELTA_PC` negative on the last line of a program. -/
def memAlignRom : Channel (ZMod p) where
  name := "mem align rom"
  arity := 6
  Predicate _ v := ∃ i < MEM_ALIGN_ROM_SIZE, v[0] = (PC i : ZMod p) ∧
    v[1] = (DELTA_PC i : ZMod p) ∧ v[2] = (DELTA_ADDR i : ZMod p) ∧ v[3] = (OFFSET i : ZMod p) ∧
    v[4] = (WIDTH i : ZMod p) ∧ v[5] = (FLAGS i : ZMod p)

/-! ## Looking Up the ROM -/

/-- `lookup_assumes(MEMORY_ALIGN_ROM_ID, [pc, delta_pc, delta_addr, offset, width, flags])` -/
@[simp] def memAlignRomLookup (pc deltaPc deltaAddr offset width flags : Expr) : BusTerm :=
  lookupAssumes MEMORY_ALIGN_ROM_BUS_ID [pc, deltaPc, deltaAddr, offset, width, flags]

/-- What a lookup lets its AIR assume: its message is a line of the ROM. -/
lemma memAlignRomLookup_guarantees {channels : Channels (ZMod p)}
    (h_rom : channels MEMORY_ALIGN_ROM_BUS_ID = memAlignRom.toRaw)
    {pc deltaPc deltaAddr offset width flags : Expr} {env : Env (ZMod p)} {i : ℕ}
    {publics : ℕ → ZMod p}
    (g : ((memAlignRomLookup pc deltaPc deltaAddr offset width flags).eval env i).Guarantees
      (channels MEMORY_ALIGN_ROM_BUS_ID) publics) :
    ∃ l < MEM_ALIGN_ROM_SIZE, pc.eval env i = (PC l : ZMod p) ∧
      deltaPc.eval env i = (DELTA_PC l : ZMod p) ∧ deltaAddr.eval env i = (DELTA_ADDR l : ZMod p) ∧
      offset.eval env i = (OFFSET l : ZMod p) ∧ width.eval env i = (WIDTH l : ZMod p) ∧
      flags.eval env i = (FLAGS l : ZMod p) := by
  simpa [memAlignRom] using
    BusTerm.assumes_guarantees (t := memAlignRomLookup ..) h_rom rfl (by simp) rfl g

/-- A lookup is a pull: it adds no requirement. -/
lemma memAlignRomLookup_requirements {channels : Channels (ZMod p)}
    (h_rom : channels MEMORY_ALIGN_ROM_BUS_ID = memAlignRom.toRaw)
    (pc deltaPc deltaAddr offset width flags : Expr) (env : Env (ZMod p)) (i : ℕ)
    {publics : ℕ → ZMod p} :
    ((memAlignRomLookup pc deltaPc deltaAddr offset width flags).eval env i).Requirements
      (channels MEMORY_ALIGN_ROM_BUS_ID) publics :=
  BusTerm.assumes_requirements (t := memAlignRomLookup ..) h_rom rfl (by simp)

/-! ## The Table -/

/-- The ROM: line `i` on row `i`, each pushed with the multiplicity the prover chooses. -/
def memAlignRomAir : Air where
  name := "MemAlignRom"
  N := MEM_ALIGN_ROM_SIZE
  witness := ["multiplicity"]
  fixed := [{ name := "PC", value := fun i => (PC i : ℤ) },
    { name := "DELTA_PC", value := DELTA_PC },
    { name := "DELTA_ADDR", value := fun i => (DELTA_ADDR i : ℤ) },
    { name := "OFFSET", value := fun i => (OFFSET i : ℤ) },
    { name := "WIDTH", value := fun i => (WIDTH i : ℤ) },
    { name := "FLAGS", value := fun i => (FLAGS i : ℤ) }]
  busTerms := [lookupProves MEMORY_ALIGN_ROM_BUS_ID
    [.fixed 0 0, .fixed 1 0, .fixed 2 0, .fixed 3 0, .fixed 4 0, .fixed 5 0] (.witness 0 0)]

/-- The ROM is sound in every system that gives its bus the meaning `memAlignRom`: row `i` pushes
line `i`, whatever its multiplicity. -/
theorem memAlignRomAir_soundness (channels : Channels (ZMod p)) (rank : Rank (ZMod p))
    (h_rom : channels MEMORY_ALIGN_ROM_BUS_ID = memAlignRom.toRaw) :
    memAlignRomAir.Soundness channels rank fun _ _ => True := by
  apply Air.soundness_of_rows
  · intro _ inst _ i hi x hx _
    simp [Air.rowInteractions, Air.rowTerms, memAlignRomAir] at hx
    subst hx
    apply BusTerm.proves_requirements h_rom rfl rfl
    intro _
    have r : rowAt MEM_ALIGN_ROM_SIZE i 0 = i := rowAt_zero hi
    refine ⟨i, hi, ?_⟩
    simp [memAlignRom, BusTerm.msgOn, Air.env, r]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro _ inst _ x hx _
    simp [Air.instanceInteractions, Air.instanceTerms, memAlignRomAir] at hx
  · intros
    trivial

/-- The ROM as a formal AIR of any system that gives its bus the meaning `memAlignRom`. -/
def memAlignRomFormal (channels : Channels (ZMod p)) {commitment : Commitment}
    (h_rom : channels MEMORY_ALIGN_ROM_BUS_ID = memAlignRom.toRaw) : FormalAir (ZMod p) channels commitment where
  air := memAlignRomAir
  soundness rank _ := Air.soundness_of_cached_nil rfl <|
    memAlignRomAir_soundness channels rank h_rom

end Zisk
