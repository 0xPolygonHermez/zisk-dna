import Zisk.Programs.Run

/-!
# Example Programs

What ZisK proves about some example programs.

Each program ends by writing the other public outputs, 1 to 31, as 0, and jumping to
`END_PC_ADDR`, where it stays, with `c = 0`. A program keeps what it needs across instructions in
memory, as ZisK keeps its registers: the loop keeps its counter and its sum in the RAM.
-/

namespace Zisk.Programs

open PilLean

open Zisk

/-- Where an operand comes from: an immediate, the word of memory at a byte address, or the last
result `c`. -/
inductive Src
  /-- The immediate `v`. -/
  | imm (v : ℕ)
  /-- The word of memory at the byte address `addr`. -/
  | mem (addr : ℕ)
  /-- The result `c` of the last instruction. -/
  | c

/-- Whether the operand is an immediate. -/
def Src.isImm : Src → Bool
  | .imm _ => true
  | _ => false

/-- Whether the operand is a word of memory. -/
def Src.isMem : Src → Bool
  | .mem _ => true
  | _ => false

/-- The immediate, or the address. -/
def Src.val : Src → ℕ
  | .imm v => v
  | .mem a => a
  | .c => 0

/-- An instruction of the program: operation `op`, external or not, operands `a` and `b`, the
jumps, the address the result is stored at, if any, and whether it jumps to the result. -/
def instr (op : ℕ) (external : Bool) (a b : Src) (jmp1 jmp2 : ℤ) (store : Option ℕ := none)
    (setPc : Bool := false) : Instr :=
  ⟨op, external, a.isImm, a.isMem, a.val, b.isImm, b.isMem, b.val, store.isSome, store.getD 0,
    jmp1, jmp2, setPc, false, 0, false, 0, 8⟩

/-- Public outputs 1 to 31 written as 0 from address `start`. -/
def zeroOutputs (start : ℕ) : List (ℕ × Instr) :=
  (List.range 31).map fun j => (start + 4 * j, instr OP_PUBOUT true (.imm (j + 1)) (.imm 0) 0 4)

/-- At `addr`, `FLAG`: `c = 0`, and its branch to `END_PC_ADDR`. -/
def jumpToEnd (addr : ℕ) : ℕ × Instr :=
  (addr, instr OP_FLAG false .c .c ((END_PC_ADDR : ℤ) - addr) 0)

/-- At `END_PC_ADDR`, `FLAG` with no jump: the run stays there, with `c = 0`. -/
def halt : ℕ × Instr := (END_PC_ADDR, instr OP_FLAG false .c .c 0 0)

/-- The end of every example: outputs 1 to 31, then the jump to `END_PC_ADDR`. -/
def epilogue : List (ℕ × Instr) := zeroOutputs 0x2004 ++ [jumpToEnd (0x2004 + 4 * 31), halt]

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

/-! ## An Addition -/

/-- `c = 2 + 3`, written to output 0.

```
0x1000: c = ADD(2, 3);              goto 0x2000
0x2000: PUBOUT(0, c)
```
-/
def sumProg : Program := Program.ofList <|
  [(BOOT_ADDR, instr OP_ADD true (.imm 2) (.imm 3) 0 0x1000),
    (0x2000, instr OP_PUBOUT true (.imm 0) .c 0 4)] ++ epilogue

omit [Fact p.Prime] in
/-- `sumProg` is a valid program Main can run. -/
lemma sumProg_valid : sumProg.Valid p :=
  Program.valid_of_check (by have := (Fact.out : 2 ^ 36 < p); omega) (by decide) (by decide)
    (by decide)
    (by decide)

/-- Every accepted proof of `sumProg` has public output 0 equal to 5, and the others 0. -/
theorem sumProg_outputs (N M : ℕ) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (hM : 0 < M) (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hM sumProg sumProg_valid).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hM sumProg sumProg_valid).system.Accepts publics w
        sumProg.romCommitment) :
    ∀ i < NUM_PUBLIC_OUTPUTS, publicOutput publics i = if i = 0 then 5 else 0 :=
  outputs_of_run sumProg_valid (by decide) _ (n := 34) (by unfold InRange; decide +kernel)
    (by unfold ReadsNoInput; decide +kernel)
    (by decide +kernel) (by unfold PuboutOk; decide +kernel) N M hN hN_max hM hpM publics w accepts

/-! ## A Branch -/

/-- The larger of 3 and 7, by a branch on their comparison, written to output 0.

```
0x1000: c = LTU(3, 7);              if flag goto 0x2000 else goto 0x3000
0x2000: PUBOUT(0, 7)
0x3000: PUBOUT(0, 3);               goto 0x2004
```
-/
def maxProg : Program := Program.ofList <|
  [(BOOT_ADDR, instr OP_LTU true (.imm 3) (.imm 7) 0x1000 0x2000),
    (0x2000, instr OP_PUBOUT true (.imm 0) (.imm 7) 0 4),
    (0x3000, instr OP_PUBOUT true (.imm 0) (.imm 3) 0 (0x2004 - 0x3000))] ++ epilogue

omit [Fact p.Prime] in
/-- `maxProg` is a valid program Main can run. -/
lemma maxProg_valid : maxProg.Valid p :=
  Program.valid_of_check (by have := (Fact.out : 2 ^ 36 < p); omega) (by decide) (by decide)
    (by decide)
    (by decide)

/-- Every accepted proof of `maxProg` has public output 0 equal to 7, and the others 0: the branch
is taken. -/
theorem maxProg_outputs (N M : ℕ) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (hM : 0 < M) (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hM maxProg maxProg_valid).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hM maxProg maxProg_valid).system.Accepts publics w
        maxProg.romCommitment) :
    ∀ i < NUM_PUBLIC_OUTPUTS, publicOutput publics i = if i = 0 then 7 else 0 :=
  outputs_of_run maxProg_valid (by decide) _ (n := 34) (by unfold InRange; decide +kernel)
    (by unfold ReadsNoInput; decide +kernel)
    (by decide +kernel) (by unfold PuboutOk; decide +kernel) N M hN hN_max hM hpM publics w accepts

/-! ## A Computed Jump -/

/-- A jump to an address the program computes, `0x3000 + 0x10`, which it writes to output 0.

```
0x1000: c = ADD(0x3000, 0x10);      goto 0x2000
0x2000: c = COPYB(c);               goto c
0x3010: PUBOUT(0, c);               goto 0x2004
```
-/
def jumpProg : Program := Program.ofList <|
  [(BOOT_ADDR, instr OP_ADD true (.imm 0x3000) (.imm 0x10) 0 0x1000),
    (0x2000, instr OP_COPYB false .c .c 0 0 (setPc := true)),
    (0x3010, instr OP_PUBOUT true (.imm 0) .c 0 (0x2004 - 0x3010))] ++ epilogue

omit [Fact p.Prime] in
/-- `jumpProg` is a valid program Main can run. -/
lemma jumpProg_valid : jumpProg.Valid p :=
  Program.valid_of_check (by have := (Fact.out : 2 ^ 36 < p); omega) (by decide) (by decide)
    (by decide)
    (by decide)

/-- Every accepted proof of `jumpProg` has public output 0 equal to `0x3010`, and the others 0:
the jump lands where the program computed. -/
theorem jumpProg_outputs (N M : ℕ) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS)
    (hM : 0 < M) (hpM : M * 2 ^ 39 + 2 ^ 40 < p) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N M hM jumpProg jumpProg_valid).system.Witness (ZMod p))
    (accepts :
      (ziskSystem (p := p) N M hM jumpProg jumpProg_valid).system.Accepts publics w
        jumpProg.romCommitment) :
    ∀ i < NUM_PUBLIC_OUTPUTS, publicOutput publics i = if i = 0 then 0x3010 else 0 :=
  outputs_of_run jumpProg_valid (by decide) _ (n := 35) (by unfold InRange; decide +kernel)
    (by unfold ReadsNoInput; decide +kernel)
    (by decide +kernel) (by unfold PuboutOk; decide +kernel) N M hN hN_max hM hpM publics w accepts

/-! ## A Loop -/

/-- The sum `10 + 9 + ⋯ + 1`, by a loop over a counter `i`, kept in memory with the sum `s`, in the
first two words of the RAM, written to output 0.

```
0x1000: mem[RAM_ADDR] = COPYB(10);                          goto 0x1010     ; i = 10
0x1010: mem[RAM_ADDR + 8] = COPYB(0)                                        ; s = 0
0x1014: mem[RAM_ADDR + 8] = ADD(mem[RAM_ADDR + 8], mem[RAM_ADDR])           ; s = s + i
0x1018: mem[RAM_ADDR] = ADD(mem[RAM_ADDR], 2^64 - 1)                        ; i = i - 1
0x101c: c = EQ(mem[RAM_ADDR], 0);               if flag goto 0x2000 else goto 0x1014
0x2000: PUBOUT(0, mem[RAM_ADDR + 8])
```
-/
def loopProg : Program := Program.ofList <|
  [(BOOT_ADDR, instr OP_COPYB false .c (.imm 10) 0 0x10 (store := some RAM_ADDR)),
    (0x1010, instr OP_COPYB false .c (.imm 0) 0 4 (store := some (RAM_ADDR + 8))),
    (0x1014, instr OP_ADD true (.mem (RAM_ADDR + 8)) (.mem RAM_ADDR) 0 4
      (store := some (RAM_ADDR + 8))),
    (0x1018, instr OP_ADD true (.mem RAM_ADDR) (.imm (2 ^ 64 - 1)) 0 4 (store := some RAM_ADDR)),
    (0x101c, instr OP_EQ true (.mem RAM_ADDR) (.imm 0) (0x2000 - 0x101c) (0x1014 - 0x101c)),
    (0x2000, instr OP_PUBOUT true (.imm 0) (.mem (RAM_ADDR + 8)) 0 4)] ++ epilogue

omit [Fact p.Prime] in
/-- `loopProg` is a valid program Main can run. -/
lemma loopProg_valid : loopProg.Valid p :=
  Program.valid_of_check (by have := (Fact.out : 2 ^ 36 < p); omega) (by decide) (by decide)
    (by decide)
    (by decide)

-- `loopProg_outputs`, that its public output 0 is `55`, is left out for now: checking its 65 steps
-- by `decide +kernel` evaluates `opResult` at each, which dispatches over every modelled
-- operation, and since the divisions it takes more than ten minutes.

end Zisk.Programs
