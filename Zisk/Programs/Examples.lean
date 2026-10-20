import Zisk.Programs.Run

/-!
# Example programs

What ZisK proves about some example programs.

Limits:
Each program ends by writing the other public outputs, 1 to 31, as 0, and jumping to
`END_PC_ADDR`, where it stays, with `c = 0`.

The machine keeps one value, the last result `c`, so a comparison overwrites what it compares:
until registers are modelled, programs are straight-line code with branches and computed jumps,
not loops over a counter.
-/

namespace Zisk.Programs

open PilLean

open Zisk

/-- An instruction of the program. -/
def instr (op : ℕ) (external : Bool) (a b : Option ℕ) (jmp1 jmp2 : ℤ) (setPc : Bool := false) :
    Instr :=
  ⟨op, external, a.isSome, a.getD 0, b.isSome, b.getD 0, jmp1, jmp2, setPc⟩

/-- Public outputs 1 to 31 written as 0 from address `start`. -/
def zeroOutputs (start : ℕ) : List (ℕ × Instr) :=
  (List.range 31).map fun j => (start + 4 * j, instr OP_PUBOUT true (some (j + 1)) (some 0) 0 4)

/-- At `addr`, `FLAG`: `c = 0`, and its branch to `END_PC_ADDR`. -/
def jumpToEnd (addr : ℕ) : ℕ × Instr :=
  (addr, instr OP_FLAG false none none ((END_PC_ADDR : ℤ) - addr) 0)

/-- At `END_PC_ADDR`, `FLAG` with no jump: the run stays there, with `c = 0`. -/
def halt : ℕ × Instr := (END_PC_ADDR, instr OP_FLAG false none none 0 0)

/-- The end of every example: outputs 1 to 31, then the jump to `END_PC_ADDR`. -/
def epilogue : List (ℕ × Instr) := zeroOutputs 0x2004 ++ [jumpToEnd (0x2004 + 4 * 31), halt]

variable {p : ℕ} [Fact p.Prime] [Fact (2 ^ 36 < p)]

/-! ## An addition -/

/-- `c = 2 + 3`, written to output 0.

```
0x1000: c = ADD(2, 3);              goto 0x2000
0x2000: PUBOUT(0, c)
```
-/
def sumProg : Program := Program.ofList <|
  [(BOOT_ADDR, instr OP_ADD true (some 2) (some 3) 0 0x1000),
    (0x2000, instr OP_PUBOUT true (some 0) none 0 4)] ++ epilogue

omit [Fact p.Prime] in
theorem sumProg_valid : sumProg.Valid p :=
  Program.valid_of_check (by have := (Fact.out : 2 ^ 36 < p); omega) (by decide) (by decide)
    (by decide)

/-- Every accepted proof of `sumProg` has public output 0 equal to 5, and the others 0. -/
theorem sumProg_outputs (N : ℕ) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N sumProg sumProg_valid hN hN_max).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N sumProg sumProg_valid hN hN_max).system.Accepts publics w) :
    ∀ i < NUM_PUBLIC_OUTPUTS, publicOutput publics i = if i = 0 then 5 else 0 :=
  outputs_of_run sumProg_valid (by decide) _ (n := 34) (by unfold InRange; decide) (by decide)
    (by unfold PuboutOk; decide) N hN hN_max publics w accepts

/-! ## A branch -/

/-- The larger of 3 and 7, by a branch on their comparison, written to output 0.

```
0x1000: c = LTU(3, 7);              if flag goto 0x2000 else goto 0x3000
0x2000: PUBOUT(0, 7)
0x3000: PUBOUT(0, 3);               goto 0x2004
```
-/
def maxProg : Program := Program.ofList <|
  [(BOOT_ADDR, instr OP_LTU true (some 3) (some 7) 0x1000 0x2000),
    (0x2000, instr OP_PUBOUT true (some 0) (some 7) 0 4),
    (0x3000, instr OP_PUBOUT true (some 0) (some 3) 0 (0x2004 - 0x3000))] ++ epilogue

omit [Fact p.Prime] in
theorem maxProg_valid : maxProg.Valid p :=
  Program.valid_of_check (by have := (Fact.out : 2 ^ 36 < p); omega) (by decide) (by decide)
    (by decide)

/-- Every accepted proof of `maxProg` has public output 0 equal to 7, and the others 0: the branch
is taken. -/
theorem maxProg_outputs (N : ℕ) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N maxProg maxProg_valid hN hN_max).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N maxProg maxProg_valid hN hN_max).system.Accepts publics w) :
    ∀ i < NUM_PUBLIC_OUTPUTS, publicOutput publics i = if i = 0 then 7 else 0 :=
  outputs_of_run maxProg_valid (by decide) _ (n := 34) (by unfold InRange; decide) (by decide)
    (by unfold PuboutOk; decide) N hN hN_max publics w accepts

/-! ## A computed jump -/

/-- A jump to an address the program computes, `0x3000 + 0x10`, which it writes to output 0.

```
0x1000: c = ADD(0x3000, 0x10);      goto 0x2000
0x2000: c = COPYB(c);               goto c
0x3010: PUBOUT(0, c);               goto 0x2004
```
-/
def jumpProg : Program := Program.ofList <|
  [(BOOT_ADDR, instr OP_ADD true (some 0x3000) (some 0x10) 0 0x1000),
    (0x2000, instr OP_COPYB false none none 0 0 (setPc := true)),
    (0x3010, instr OP_PUBOUT true (some 0) none 0 (0x2004 - 0x3010))] ++ epilogue

omit [Fact p.Prime] in
theorem jumpProg_valid : jumpProg.Valid p :=
  Program.valid_of_check (by have := (Fact.out : 2 ^ 36 < p); omega) (by decide) (by decide)
    (by decide)

/-- Every accepted proof of `jumpProg` has public output 0 equal to `0x3010`, and the others 0:
the jump lands where the program computed. -/
theorem jumpProg_outputs (N : ℕ) (hN : 0 < N) (hN_max : N ≤ MAX_STEPS) (publics : ℕ → ZMod p)
    (w : (ziskSystem (p := p) N jumpProg jumpProg_valid hN hN_max).system.Witness (ZMod p))
    (accepts : (ziskSystem (p := p) N jumpProg jumpProg_valid hN hN_max).system.Accepts publics w) :
    ∀ i < NUM_PUBLIC_OUTPUTS, publicOutput publics i = if i = 0 then 0x3010 else 0 :=
  outputs_of_run jumpProg_valid (by decide) _ (n := 35) (by unfold InRange; decide) (by decide)
    (by unfold PuboutOk; decide) N hN hN_max publics w accepts

end Zisk.Programs
