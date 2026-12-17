import Zisk.RiscV.Sail.Extensions

/-!
# The Model's Memory Accesses

How Sail's RISC-V model reaches memory, for a fetch, a load or a store: it translates the address, checks
that the region allows the access, and reads or writes the bytes. In machine mode there is no
translation: the physical address is the address. The regions are ZisK's memory map
(`ziskRegions`).

A fetch (`interpret_fetch`) reads the instruction as two halves of 2 bytes, since the profile has
neither compressed instructions nor atomic fetches. Each half is a read of memory (`readBytes`),
as no device sits at a ROM address.
-/

namespace Zisk.RiscV

open LeanRV64D LeanRV64D.Functions Sail Sail.ArchSem

variable {fi : BitVec 64} {pick : (n : ℕ) → 0 < n → Fin n}

/-! ## Translation -/

/-- In machine mode, the supervisor's environment configuration is read off the registers. -/
lemma interpret_read_senvcfg (s : RvState) (hp : s.regs .cur_privilege = .Machine) :
    ∃ v, interpret fi pick (read_senvcfg ()) s = .ok v s := by
  unfold read_senvcfg inVirtualPrivilege
  simp only [freeM_bind_assoc]
  apply Exists.intro
  repeat sail_rfl
  rw [hp]
  rfl

/-- With no translation, no address is one user mode may not reach. -/
lemma interpret_is_svukte_qualified (acc : MemoryAccessType mem_payload) (s : RvState)
    (hp : s.regs .cur_privilege = .Machine) :
    interpret fi pick (is_svukte_qualified acc .Machine .Bare) s = .ok false s := by
  unfold is_svukte_qualified
  obtain ⟨v, hv⟩ := interpret_read_senvcfg (fi := fi) (pick := pick) s hp
  repeat sail_rfl
  simp only [show (Privilege.Machine == Privilege.VirtualUser) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  sail_step hv
  rfl

/-- In machine mode, an address translates to itself, for an access `acc` that is not of the
shadow stack. -/
lemma interpret_translateAddr (acc : MemoryAccessType mem_payload) (s : RvState) (a : BitVec 64)
    (hp : s.regs .cur_privilege = .Machine)
    (hacc : interpret fi pick (is_shadow_stack_access acc) s = .ok false s) :
    interpret fi pick (translateAddr (.Virtaddr a) acc .Machine) s =
      .ok (.Ok (.Physaddr (zero_extend (m := 64) a), .PBMT_PMA, ())) s := by
  unfold translateAddr
  sailE_rfl
  sailE_step' hacc
  simp only [Bool.false_eq_true, ↓reduceIte, sailE_pure_bind]
  sailE_step interpret_is_svukte_qualified _ _ hp
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  repeat sailE_rfl
  rfl

/-! ## The Regions -/

/-- A region of the profile's memory, from `base` and `size` bytes long. -/
def pmaRegion (base size : ℕ) (memType : MemoryRegionType) (writable executable : Bool) :
    PMA_Region where
  base := BitVec.ofNat 64 base
  size := BitVec.ofNat 64 size
  attributes :=
    { mem_type := memType, cacheable := true, coherent := true, executable := executable,
      readable := true, writable := writable, read_idempotent := true, write_idempotent := true,
      misaligned_exceptions :=
        { load_store := none, vector := none, amo := .AccessFault, lrsc := .AccessFault },
      atomic_support := .AMOCASQ, reservability := .RsrvEventual, supports_cbo_zero := true,
      supports_pte_read := true, supports_pte_write := true,
      misaligned_atomicity_granule_size_exp := 4,
      vector_misaligned_atomicity_granule_size_exp := 4 }
  include_in_device_tree := true

/-- The input's region. -/
def inputRegion : PMA_Region := pmaRegion INPUT_ADDR INPUT_WINDOW_SIZE .IOMemory false false

/-- The ROM's region. -/
def romRegion : PMA_Region := pmaRegion ROM_ADDR ROM_SIZE .IOMemory false true

/-- The RAM's region. -/
def ramRegion : PMA_Region := pmaRegion RAM_ADDR RAM_WINDOW_SIZE .MainMemory true false

/-- The profile's memory, ZisK's map. -/
def ziskRegions : List PMA_Region := [inputRegion, romRegion, ramRegion]

/-- The width 2, as the model's 64 bits. -/
lemma get_slice_two : get_slice_int 64 2 0 = 2#64 := by decide

/-- Two bytes in the ROM are in the ROM's region. -/
lemma matching_pma_region_rom (a : BitVec 64)
    (h : ROM_ADDR ≤ a.toNat ∧ a.toNat + 2 ≤ ROM_ADDR + ROM_SIZE) :
    matching_pma_region ziskRegions (.Physaddr a) 2 = some romRegion := by
  unfold ROM_ADDR ROM_SIZE at h
  -- not in the input's region, which comes first
  have h1 : range_subset (zero_extend (m := 64) a) (to_bits (l := 64) 2) 0x2000_0000#64
      0x8000_0000#64 = false := by
    simp [range_subset, zopz0zIzJ_u, zero_extend, to_bits, Sail.BitVec.zeroExtend,
      BitVec.toNatInt, get_slice_two]
    bv_omega
  -- in the ROM's
  have h2 : range_subset (zero_extend (m := 64) a) (to_bits (l := 64) 2) 0xA800_0000#64
      0x0800_0000#64 = true := by
    simp [range_subset, zopz0zIzJ_u, zero_extend, to_bits, Sail.BitVec.zeroExtend,
      BitVec.toNatInt, get_slice_two]
    bv_omega
  simp [matching_pma_region, ziskRegions, matching_pma_region_bits_range, pmaRegion, inputRegion,
    romRegion, INPUT_ADDR, INPUT_WINDOW_SIZE, ROM_ADDR, ROM_SIZE, bits_of_physaddr, h1, h2]

/-! ## The Fetch's Check -/

/-- Two bytes at an even address are aligned -/
lemma interpret_mag_pma_check_fetch (pma : PMA) (s : RvState) (a : BitVec 64)
    (hal : a.toNat % 2 = 0) :
    interpret fi pick (mag_pma_check pma (.InstructionFetch ()) (.Physaddr a) 2) s =
      .ok (.Ok (.CannotSplit, 0)) s := by
  unfold mag_pma_check
  sail_rfl
  have e : is_aligned_paddr (.Physaddr a) 2 = true := by
    simp [is_aligned_paddr, BitVec.toNatInt]
    rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
    omega
  rw [e]
  rfl

/-- The regions allow the fetch of two bytes at an even address of the ROM. -/
lemma interpret_pmaCheck_fetch (s : RvState) (a : BitVec 64)
    (hreg : s.regs .pma_regions = ziskRegions)
    (h : ROM_ADDR ≤ a.toNat ∧ a.toNat + 2 ≤ ROM_ADDR + ROM_SIZE) (hal : a.toNat % 2 = 0) :
    interpret fi pick (pmaCheck (.Physaddr a) 2 (.InstructionFetch ()) .PBMT_PMA false) s =
      .ok (.Ok ⟨.CannotSplit, 0⟩) s := by
  unfold pmaCheck
  sailE_rfl'
  rw [hreg, matching_pma_region_rom a h]
  simp only [sailE_pure_bind]
  simp only [show (LeanRV64D.not (override_PMA romRegion.attributes .PBMT_PMA).executable) =
    false from rfl, Bool.false_eq_true, ↓reduceIte]
  sailE_step interpret_mag_pma_check_fetch _ _ _ hal
  rfl

/-- With no PMP entry, PMP allows every access. -/
lemma interpret_pmpCheck (a : physaddr) (width : ℕ) (acc : MemoryAccessType mem_payload)
    (priv : Privilege) (s : RvState) :
    interpret fi pick (pmpCheck a width acc priv) s = .ok none s := rfl

/-- The regions allow the fetch, so PMP is not asked. -/
lemma interpret_check_pma_with_pmp_priority_fetch (s : RvState) (a : BitVec 64)
    (hreg : s.regs .pma_regions = ziskRegions)
    (h : ROM_ADDR ≤ a.toNat ∧ a.toNat + 2 ≤ ROM_ADDR + ROM_SIZE) (hal : a.toNat % 2 = 0) :
    interpret fi pick
        (check_pma_with_pmp_priority (.InstructionFetch ()) .PBMT_PMA .Machine (.Physaddr a) 2
          false) s =
      .ok (.Ok ⟨.CannotSplit, 0⟩) s := by
  unfold check_pma_with_pmp_priority
  sail_step interpret_pmaCheck_fetch s a hreg h hal
  rfl

/-! ## Devices -/

/-- With no HTIF device, no address is a device's: the platform has no timer (CLINT) and no interrupt generator. -/
lemma interpret_within_mmio_readable (a : physaddr) (width : ℕ) (s : RvState)
    (h : s.regs .htif_tohost_base = none) :
    interpret fi pick (within_mmio_readable a width) s = .ok false s := by
  unfold within_mmio_readable within_clint within_sig within_htif_readable within_htif_writable
  simp only [show plat_have_clint = false from rfl, show plat_have_sig = false from rfl]
  show interpret fi pick (do
      let b ← (do
        let t ← readReg Register.htif_tohost_base
        match t with
        | none => pure false
        | some base => pure (zopz0zI_u a.1 (BitVec.addInt base ↑htif_tohost_size) &&
            zopz0zK_u (BitVec.addInt a.1 ↑width) base))
      pure (b && 1≤bwidth)) s = _
  simp only [freeM_bind_assoc]
  sail_step interpret_readReg _ _
  rw [h]; rfl

/-! ## Bytes -/

/-- The model's bytes of a 2-byte value, put back together, are the value. -/
lemma from_bytes_le_two (x : BitVec (8 * 2)) :
    from_bytes_le (bitvec_to_vecbytes (n := 2) x) = x := by
  revert x
  show ∀ x : BitVec 16, from_bytes_le (bitvec_to_vecbytes (n := 2) x) = x
  intro x
  have h0 : (bitvec_to_vecbytes (n := 2) x)[(0 : Int)]! = x.extractLsb' 0 8 := rfl
  have h1 : (bitvec_to_vecbytes (n := 2) x)[(0 + 1 : Int)]! = x.extractLsb' 8 8 := rfl
  simp only [from_bytes_le, Id.run]
  show IntRange.forIn' _ _ _ >>= _ = _
  unfold IntRange.forIn'
  simp only
  -- the loop, over bytes 0 and 1
  rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (by decide)]
  simp only [pure_bind]
  rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (by decide)]
  simp only [pure_bind]
  rw [IntRange.forIn'.loop.eq_1, dite_eq_right_of_eq_false (by decide)]
  simp only [bind_pure, h0, h1]
  -- the two bytes in their places
  show BitVec.updateSubrange (BitVec.updateSubrange (BitVec.zero 16) 7 0
    (BitVec.setWidth 8 (BitVec.extractLsb' 0 8 x))) 15 8
    (BitVec.setWidth 8 (BitVec.extractLsb' 8 8 x)) = x
  simp only [BitVec.updateSubrange, BitVec.updateSubrange']
  bv_decide

/-- 4 bytes of memory are the 2 bytes above followed by the 2 below. -/
lemma readBytes_four (mem : ℕ → BitVec 8) (a : ℕ) :
    readBytes mem a 4 = readBytes mem (a + 2) 2 ++ readBytes mem a 2 := by
  apply BitVec.eq_of_toNat_eq
  simp only [readBytes, BitVec.toNat_append, BitVec.toNat_ofNat, Finset.sum_range_succ,
    Finset.sum_range_zero]
  have b0 := (mem a).isLt
  have b1 := (mem (a + 1)).isLt
  have b2 := (mem (a + 2)).isLt
  have b3 := (mem (a + 3)).isLt
  simp only [show a + 2 + 0 = a + 2 by omega, show a + 2 + 1 = a + 3 by omega, add_zero]
  generalize (mem a).toNat = x0 at *
  generalize (mem (a + 1)).toNat = x1 at *
  generalize (mem (a + 2)).toNat = x2 at *
  generalize (mem (a + 3)).toNat = x3 at *
  simp only [Nat.reducePow, Nat.reduceMul, zero_add, mul_one] at *
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
  omega

/-! ## The Fetch -/

/-- The read of two bytes at an even address of the ROM, for a fetch-/
lemma interpret_checked_mem_read_fetch (s : RvState) (a : BitVec 64)
    (hreg : s.regs .pma_regions = ziskRegions) (hhtif : s.regs .htif_tohost_base = none)
    (h : ROM_ADDR ≤ a.toNat ∧ a.toNat + 2 ≤ ROM_ADDR + ROM_SIZE) (hal : a.toNat % 2 = 0) :
    interpret fi pick (checked_mem_read (.InstructionFetch ()) .PBMT_PMA .Machine (.Physaddr a) 2
        false false false false) s =
      .ok (.Ok (readBytes s.mem a.toNat 2, ())) s := by
  unfold checked_mem_read
  -- the regions allow it, unsplit
  sailE_step' interpret_check_pma_with_pmp_priority_fetch s a hreg h hal
  simp only [sailE_pure_bind]
  repeat sailE_rfl
  -- the loop, once: PMP allows it, no device, then memory
  simp only [untilFuelM, untilFuelM.go, freeM_bind_assoc, show (1 : Int).toNat = 1 from rfl]
  sailE_rfl
  sailE_step interpret_pmpCheck _ _ _ _ _
  simp only [sailE_pure_bind]
  sailE_step interpret_within_mmio_readable _ _ _ hhtif
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold read_ram
  simp only [freeM_bind_assoc]
  repeat sailE_rfl
  simp only [sailE_pure_bind]
  -- the value: the 2 bytes at `a`, not the free input
  simp (config := {decide := true}) only [Int.reduceToNat, Int.reduceMul,
    show misaligned_order 1 = (0, 0, 1) from rfl, Int.toNat_natCast, ↓reduceIte,
    Mem_request.toArchSem]
  have ha :
      BitVec.addInt (bits_of_physaddr (physaddr.Physaddr a)) ((0 : ℕ) * ((2 : ℕ) : ℤ)) = a := by
    simp [BitVec.addInt, bits_of_physaddr]
  simp only [ha, and_false, ite_false, from_bytes_le_two, sailE_pure_bind]
  show EStateM.Result.ok (Ok (BitVec.setWidth 16 (BitVec.setWidth 16 (BitVec.updateSubrange
    (BitVec.setWidth 16 (zeros (n := 16))) 15 0 (BitVec.setWidth 16 (readBytes s.mem a.toNat 2)))),
    ())) s = _
  generalize readBytes s.mem a.toNat 2 = x
  simp only [BitVec.updateSubrange, BitVec.updateSubrange', zeros]
  congr 2
  bv_decide

/-- The same as `interpret_checked_mem_read_fetch`, with the model's callbacks around it. -/
lemma interpret_mem_read_fetch (s : RvState) (a : BitVec 64)
    (hreg : s.regs .pma_regions = ziskRegions) (hhtif : s.regs .htif_tohost_base = none)
    (h : ROM_ADDR ≤ a.toNat ∧ a.toNat + 2 ≤ ROM_ADDR + ROM_SIZE) (hal : a.toNat % 2 = 0) :
    interpret fi pick (mem_read (.InstructionFetch ()) .PBMT_PMA .Machine (.Physaddr a) 2
        false false false) s =
      .ok (.Ok (readBytes s.mem a.toNat 2)) s := by
  unfold mem_read mem_read_priv_meta
  simp only [freeM_bind_assoc]
  sail_step interpret_checked_mem_read_fetch s a hreg hhtif h hal
  rfl

/-- The fetch of two bytes at an even address `a` of the ROM, in machine mode. -/
lemma interpret_fetch_bytes (s : RvState) (pc a : BitVec 64)
    (hp : s.regs .cur_privilege = .Machine) (hreg : s.regs .pma_regions = ziskRegions)
    (hhtif : s.regs .htif_tohost_base = none)
    (h : ROM_ADDR ≤ a.toNat ∧ a.toNat + 2 ≤ ROM_ADDR + ROM_SIZE) (hal : a.toNat % 2 = 0) :
    interpret fi pick (fetch_bytes pc a 2) s =
      .ok (.FetchBytes_Success (readBytes s.mem a.toNat 2)) s := by
  unfold fetch_bytes
  repeat sailE_rfl
  rw [hp]
  -- no translation
  sailE_step' interpret_translateAddr _ _ _ hp rfl
  simp only [sailE_pure_bind]
  have hz : (zero_extend (m := 64) a) = a := by simp [zero_extend, Sail.BitVec.zeroExtend]
  rw [hz]
  sailE_step interpret_mem_read_fetch s a hreg hhtif h hal
  rfl

/-- The pc's two low bits are 0 when it is a multiple of 4. -/
lemma access_low_of_mod_four (x : BitVec 64) (h : x.toNat % 4 = 0) :
    BitVec.access x 0 = 0#1 ∧ BitVec.access x 1 = 0#1 := by
  have h' : x &&& 3#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and]
    rw [show (3 : ℕ) = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact h
  simp only [BitVec.access, getElem!_def]
  constructor <;> (simp; bv_decide)

/-- An address `4k + 2` has bit 0 clear and bit 1 set. -/
lemma access_low_of_mod_four_two (x : BitVec 64) (h : x.toNat % 4 = 2) :
    BitVec.access x 0 = 0#1 ∧ BitVec.access x 1 = 1#1 := by
  have h' : x &&& 3#64 = 2#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and]
    rw [show (3 : ℕ) = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact h
  simp only [BitVec.access, getElem!_def]
  constructor <;> (simp; bv_decide)

/-- The fetch at a pc of the ROM, a multiple of 4, of a word that is not a compressed instruction
(its two low bits are 1). -/
lemma interpret_fetch (s : RvState) (hp : s.regs .cur_privilege = .Machine)
    (hreg : s.regs .pma_regions = ziskRegions) (hhtif : s.regs .htif_tohost_base = none)
    (h : ROM_ADDR ≤ (s.regs .PC).toNat ∧ (s.regs .PC).toNat + 4 ≤ ROM_ADDR + ROM_SIZE)
    (hal : (s.regs .PC).toNat % 4 = 0) (hrvc : s.word.extractLsb 1 0 = 0b11#2) :
    interpret fi pick (fetch ()) s = .ok (.F_Base s.word) s := by
  unfold fetch
  simp only [show get_config_rvfi () = false from rfl, Bool.false_eq_true, ↓reduceIte]
  repeat sailE_rfl
  -- the pc is aligned
  obtain ⟨hb0, hb1⟩ := access_low_of_mod_four _ hal
  simp only [hb0, bne_self_eq_false, orM, andM, freeM_bind_assoc, sailE_pure_bind, toBool]
  sailE_rfl
  simp only [hb1, bne_self_eq_false, sailE_pure_bind, Bool.false_eq_true, ↓reduceIte]
  sailE_rfl
  -- no atomic fetch: two halves
  have hav : is_aligned_vaddr (.Virtaddr (s.regs .PC)) 4 = true := by
    simp [is_aligned_vaddr, BitVec.toNatInt]
    rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
    omega
  simp only [hav, currentlyEnabled_ziccif]
  sailE_rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  sailE_rfl
  sailE_rfl
  -- the lower half, not a compressed instruction
  have hlo : ROM_ADDR ≤ (s.regs .PC).toNat ∧
      (s.regs .PC).toNat + 2 ≤ ROM_ADDR + ROM_SIZE := by omega
  sailE_step interpret_fetch_bytes s _ _ hp hreg hhtif hlo (by omega)
  have hw : s.word =
      readBytes s.mem ((s.regs .PC).toNat + 2) 2 ++ readBytes s.mem (s.regs .PC).toNat 2 :=
    readBytes_four _ _
  have hlo' : isRVC (readBytes s.mem (s.regs .PC).toNat 2) = false := by
    rw [hw] at hrvc
    simp only [isRVC, Sail.BitVec.extractLsb, LeanRV64D.not] at hrvc ⊢
    generalize readBytes s.mem ((s.regs .PC).toNat + 2) 2 = hi at hrvc
    generalize readBytes s.mem (s.regs .PC).toNat 2 = lo at hrvc ⊢
    bv_decide
  simp only [hlo', Bool.false_eq_true, ↓reduceIte]
  sailE_rfl
  sailE_rfl
  -- the upper half
  have hpc2 : (BitVec.addInt (s.regs .PC) 2).toNat = (s.regs .PC).toNat + 2 := by
    unfold ROM_ADDR ROM_SIZE at h
    simp [BitVec.addInt]
    omega
  have hhi : ROM_ADDR ≤ (BitVec.addInt (s.regs .PC) 2).toNat ∧
      (BitVec.addInt (s.regs .PC) 2).toNat + 2 ≤ ROM_ADDR + ROM_SIZE := by
    rw [hpc2]; omega
  sailE_step interpret_fetch_bytes s _ _ hp hreg hhtif hhi (by omega)
  rw [hpc2, hw]
  rfl

end Zisk.RiscV
