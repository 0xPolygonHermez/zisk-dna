import Zisk.System
import Zisk.Correct
import Zisk.Programs.Examples
import Zisk.RiscV.Correct
import Zisk.Axioms

/-!
# ZisK

ZisK in one import: its buses and their channels, its AIRs transcribed from its PIL, the system
they form with its soundness and correctness, the memory relays, example programs, and the
transpiler from RISC-V. The AIRs and the arguments come in through the system and the final
theorem, the machine, the BIOS and the transpiler through the RISC-V theorem; `Zisk.Axioms` checks
the trust base at build time.
-/
