import IpLayerReassembleInv
import IpLayerReassemblePages

/-! # Reassembly: `new`

`new` fills every slot with `FREE` and frees every page (`clear_page`): no
datagram in reassembly, every page free. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

open FictionetSpec.Ip FictionetSpec.Ip.Host

/-- A slot with no page has an empty list of pages. -/
theorem pagesOf_noPage {bs : List U8} {dm : Nat} {sl : reasm.Slot} (h : sl.pages.val = 65535) :
    pagesOf bs dm sl = [] := by
  unfold pagesOf; rw [h]; rfl

theorem chain_noPage {bs : List U8} {dm : Nat} {sl : reasm.Slot} (h : sl.pages.val = 65535) :
    Chain bs dm sl.pages.val (pagesOf bs dm sl) := by
  rw [pagesOf_noPage h, h]; rfl

/-- The free slot. -/
theorem free_phase : reasm.FREE.phase = reasm.Phase.Free := by unfold reasm.FREE; rfl
theorem free_reach : reasm.FREE.reach.val = 0 := by unfold reasm.FREE; rfl
theorem free_pages_val : reasm.FREE.pages.val = 65535 := by
  unfold reasm.FREE; rw [no_page_eq]; rfl

/-- A free slot with no page meets `SlotWf`. -/
theorem slotWf_free {dm pages : Nat} {bs : Slice U8} {sl : reasm.Slot}
    (hph : sl.phase = .Free) (hpg : sl.pages.val = 65535) (hreach : sl.reach.val ≤ dm) :
    SlotWf dm bs pages sl where
  chain := chain_noPage hpg
  pagesLt := by rw [pagesOf_noPage hpg]; intro p hp; cases hp
  sorted := by rw [pagesOf_noPage hpg]; exact List.Pairwise.nil
  indexFits := by rw [pagesOf_noPage hpg]; intro p hp; cases hp
  marks01 := by rw [pagesOf_noPage hpg]; intro p hp; cases hp
  inactiveEmpty := fun _ => hpg
  reachBound := hreach
  headBound := fun hne => absurd hph hne
  zeroBound := fun hne => absurd hph hne
  tailClean := fun hne => absurd hph hne
  keyCanon := fun hne => absurd hph hne
  totalBound := fun hne => absurd hph hne

/-- `freeCount` when every page is free. -/
theorem freeCount_all {bs : List U8} {dm n : Nat} (h : ∀ p < n, pgIndex bs dm p = 65534) :
    freeCount bs dm n = n := by
  unfold freeCount
  rw [List.filter_eq_self.mpr, List.length_range]
  intro p hp
  rw [List.mem_range] at hp
  simp [h p hp]

theorem new_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (hl : ReasmSliceLaws mem)
    (n : Usize) :
    ∀ (k : Nat) (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (page : Usize)
      (bs : Slice U8),
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      page.val ≤ n.val → n.val - page.val ≤ k →
      arenaNat r.data_max.val n.val ≤ bs.length →
      ∃ (t : Re) (bs' : Slice U8),
        reasm.Reassembly.new_loop mem n r page = ok { r with memory := t } ∧
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref t = ok bs' ∧
        bs'.length = bs.length ∧
        (∀ q, page.val ≤ q → q < n.val →
          pgNext bs'.val r.data_max.val q = 65535 ∧ pgIndex bs'.val r.data_max.val q = 65534 ∧
          ∀ j < 64, pgMark bs'.val r.data_max.val q j = 0) ∧
        (∀ x, x < pageBase r.data_max.val page.val → bs'.val[x]? = bs.val[x]?) := by
  intro k
  induction k with
  | zero =>
    intro r page bs hbs hle hk harena
    have hge : page.val = n.val := by omega
    refine ⟨r.memory, bs, ?_, hbs, rfl, fun q h1 h2 => by omega, fun _ _ => rfl⟩
    rw [reasm.Reassembly.new_loop]
    have hnot : ¬ (page < n) := by show ¬ (page.val < n.val); omega
    simp only [hnot, ↓reduceIte]
  | succ k ih =>
    intro r page bs hbs hle hk harena
    have hmax : bs.length ≤ Usize.max := bs.property
    by_cases hlt : page.val < n.val
    · have hpl : pageBase r.data_max.val page.val + 580 ≤ bs.length := by
        unfold arenaNat at harena; unfold pageBase
        have : (page.val + 1) * 580 ≤ n.val * 580 := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul] at this; omega
      obtain ⟨t1, bs1, hclr, hbs1, hbs1v⟩ := clear_page_spec mem hl r page bs hbs hpl
      have hbs1l : bs1.length = bs.length := by
        simp only [Slice.length]; rw [hbs1v, clearPg_length]
      have hnmax : n.val ≤ Usize.max := by scalar_tac
      obtain ⟨p1, hp1, hp1v⟩ := usize_add1_ok page (by omega)
      have hsucc : pageBase r.data_max.val p1.val = pageBase r.data_max.val page.val + 580 := by
        unfold pageBase; rw [hp1v, Nat.add_mul]; omega
      obtain ⟨t, bs', hloop, hbs', hbs'l, hcl, hfr⟩ :=
        ih { r with memory := t1 } p1 bs1 hbs1 (by omega) (by omega) (by dsimp only; omega)
      dsimp only at hcl hfr
      refine ⟨t, bs', ?_, hbs', by rw [hbs'l, hbs1l], ?_, ?_⟩
      · rw [reasm.Reassembly.new_loop]
        have hlt' : page < n := hlt
        simp only [hlt', ↓reduceIte, hclr, bind_ok, hp1, hloop]
      · intro q h1 h2
        by_cases hq : q = page.val
        · subst hq
          have hag : PageAgree bs1.val bs'.val r.data_max.val page.val :=
            pageAgree_of fun x hx => hfr _ (by omega)
          rw [hag.next, hag.index, hbs1v, clearPg_next _ _ _ (by omega), clearPg_index _ _ _ (by omega)]
          refine ⟨rfl, rfl, fun j hj => ?_⟩
          rw [hag.mark j hj, hbs1v, clearPg_mark _ _ _ (by omega) j hj]
        · exact hcl q (by rw [hp1v]; omega) h2
      · intro x hx
        have h1 := hfr x (by omega)
        rw [h1, hbs1v]
        exact clearPg_out _ _ _ _ (Or.inl hx)
    · have hge : page.val = n.val := by omega
      refine ⟨r.memory, bs, ?_, hbs, rfl, fun q h1 h2 => by omega, fun _ _ => rfl⟩
      rw [reasm.Reassembly.new_loop]
      have hnot : ¬ (page < n) := hlt
      simp only [hnot, ↓reduceIte]

/-- `new`: no datagram in reassembly and every page free, against the empty table. -/
theorem reasm_new_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hlaws : ReasmSliceLaws mem)
    (octets : Re) (slots : Sl) (layout : memory.Layout)
    (hdm : layout.data_max.val ≤ 65472) (hpages : layout.pages.val ≤ 65535)
    (hs_cap : ∃ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref slots = ok ss0 ∧
      layout.slots.val ≤ ss0.length)
    (hb_cap : ∃ bs0, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref octets = ok bs0 ∧
      arenaNat layout.data_max.val layout.pages.val ≤ bs0.length) :
    ∀ (cfg : HostConfig),
      ∃ r, reasm.Reassembly.new mem octets slots layout = ok r ∧
        ReasmInv mem cfg r [] ∧
        r.count = layout.slots ∧
        r.data_max = layout.data_max ∧
        r.holding = layout.slots ∧
        r.pages = layout.pages ∧
        r.free_pages = layout.pages := by
  intro cfg
  obtain ⟨ss0, hss0, hss0_len⟩ := hs_cap
  obtain ⟨bs0, hbs0, hbs0_len⟩ := hb_cap
  obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hlaws.1 slots ss0 hss0
  obtain ⟨s1, hfillS, hs1_len, hs1_val⟩ := slice_fill_slot_ok ss0 reasm.FREE
  have hs1_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS s1) = ok s1 :=
    hrefS s1 hs1_len
  let r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
    { memory := octets
      slots := backS s1
      count := layout.slots
      data_max := layout.data_max
      pages := layout.pages
      free_pages := layout.pages
      holding := layout.slots
      assembled := layout.slots
      earliest := core.num.U64.MAX }
  obtain ⟨t, bs', hloop, hbs', hbs'l, hcl, _⟩ :=
    new_loop_spec mem hlaws layout.pages (layout.pages.val) r0 0#usize bs0 hbs0
      (Nat.zero_le _) (by simp) hbs0_len
  let r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { r0 with memory := t }
  have hfree_at : ∀ (i : Nat) (hi : i < s1.val.length), s1.val[i]'hi = reasm.FREE := by
    intro i hi
    simp only [hs1_val, List.getElem_replicate]
  have hcount : layout.slots.val ≤ s1.val.length := by
    have : s1.length = ss0.length := hs1_len
    simp only [Slice.length] at this hss0_len; omega
  have hidx : ∀ p < layout.pages.val, pgIndex bs'.val layout.data_max.val p = 65534 :=
    fun p hp => (hcl p (by simp) hp).2.1
  have hwf : ReasmWf mem r := by
    refine
      { laws := hlaws
        dataMaxBound := hdm
        pagesBound := hpages
        holdingBound := le_refl _
        assembledBound := le_refl _
        heldAssembled := fun h => absurd h (lt_irrefl _)
        memSlices := ⟨s1, bs', hs1_ref, hbs', ?_⟩ }
    refine
      { countLe := hcount
        arenaLe := by
          show arenaNat layout.data_max.val layout.pages.val ≤ bs'.val.length
          have : bs'.length = bs0.length := hbs'l
          simp only [Slice.length] at this hbs0_len; omega
        slots := fun i hi => ?_
        heldIff := fun i hi _ => ?_
        keysDistinct := fun i _ hi _ _ hact _ => ?_
        pagesDisjoint := fun i _ hi _ _ p hp => ?_
        freeClean := fun p hp _ j hj => (hcl p (by simp) hp).2.2 j hj
        freeCount := by
          show layout.pages.val = _
          rw [freeCount_all hidx] }
    · rw [hfree_at i]
      exact slotWf_free free_phase free_pages_val (by rw [free_reach]; exact Nat.zero_le _)
    · rw [hfree_at i, free_phase]
      constructor
      · intro h; cases h
      · intro h; change i = layout.slots.val at h; change i < layout.slots.val at hi; omega
    · rw [hfree_at i, free_phase] at hact; cases hact
    · rw [hfree_at i, pagesOf_noPage free_pages_val] at hp; cases hp
  refine ⟨r, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · unfold reasm.Reassembly.new
    simp only [hmutS, bind_ok, uncurry_apply_pair, hfillS]
    exact hloop
  · refine
      { wf := hwf
        pairwise := List.Pairwise.nil
        matchSlices := fun ss bs hss hbs => ?_ }
    rw [hs1_ref, Result.ok.injEq] at hss; subst hss
    refine ⟨?_, ?_, fun _ _ hmem => by cases hmem⟩
    · change core.num.U64.MAX.val = minWake (s1.val.take layout.slots.val) U64.max
      rw [u64_max_val]
      symm
      rw [minWake_eq_max_iff]
      intro sl hsl
      have hsl' := List.mem_of_mem_take hsl
      rw [hs1_val, List.mem_replicate] at hsl'
      rw [hsl'.2, free_phase]
      rfl
    · intro i _ hilen hact
      rw [hfree_at i hilen, free_phase] at hact
      cases hact

end IpLayerReassemble
