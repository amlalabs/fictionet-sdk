import IpLayerReassembleFree
import IpLayerReassembleUnit

/-! # Reassembly: `hold` and `release`

`hold` hands an assembled datagram up: its pages go back to the pool (the
assembly area holds its octets), the slot is `Held` until `release`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

open FictionetSpec.Ip FictionetSpec.Ip.Host

/-- The slot `hold` leaves. -/
def heldSlot (sl : reasm.Slot) : reasm.Slot := { sl with phase := .Held, pages := reasm.NO_PAGE }

theorem slotWf_held {dm pages : Nat} {bs bs' : Slice U8} {sl : reasm.Slot}
    (h : SlotWf dm bs pages sl) (hnf : sl.phase ≠ .Free) : SlotWf dm bs' pages (heldSlot sl) where
  chain := chain_noPage (sl := heldSlot sl) no_page_val
  pagesLt := by rw [pagesOf_noPage (sl := heldSlot sl) no_page_val]; intro p hp; cases hp
  sorted := by rw [pagesOf_noPage (sl := heldSlot sl) no_page_val]; exact List.Pairwise.nil
  indexFits := by rw [pagesOf_noPage (sl := heldSlot sl) no_page_val]; intro p hp; cases hp
  marks01 := by rw [pagesOf_noPage (sl := heldSlot sl) no_page_val]; intro p hp; cases hp
  inactiveEmpty := fun _ => no_page_val
  reachBound := h.reachBound
  headBound := fun _ => h.headBound hnf
  zeroBound := fun _ => h.zeroBound hnf
  tailClean := fun _ b _ => by
    unfold slotMark; rw [pagesOf_noPage (sl := heldSlot sl) no_page_val]; rfl
  keyCanon := fun _ => h.keyCanon hnf
  totalBound := fun _ => h.totalBound hnf

theorem reasm_hold_wf_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize)
    (hwf : ReasmWf mem r) (hidx : idx.val < r.count.val) (hhc : r.holding = r.count)
    (hasm : r.assembled = idx)
    (hact : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase.isActive = true) :
    ∃ r', reasm.Reassembly.hold mem r idx = ok r' ∧
      ReasmWf mem r' ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = idx ∧
      r'.pages = r.pages ∧ r'.assembled = idx ∧
      ∀ ss bs ss' bs',
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
        r'.earliest.val = minWake (ss'.val.take r'.count.val) ∧
        ss'.length = ss.length ∧ bs'.length = bs.length ∧
        (∀ (h : idx.val < ss.val.length),
          ss'.val = ss.val.set idx.val (heldSlot (ss.val[idx.val]'h))) ∧
        (∀ k < 128 + r.data_max.val, bs'.val[k]? = bs.val[k]?) ∧
        (∀ j (hj : j < ss.val.length), j < r.count.val → j ≠ idx.val →
          PagesAgree bs.val bs'.val r.data_max.val (ss.val[j]'hj)) := by
  have hpre := hwf.freePre hidx (by rw [hhc]; omega)
  have hnh : ¬ (r.holding < r.count) := by rw [hhc]; exact lt_irrefl _
  obtain ⟨ss, bs, hss, hbs, hm⟩ := hpre.memSlices
  have hidx := hpre.idxLt
  have hidx_vl : idx.val < ss.val.length := Nat.lt_of_lt_of_le hidx hm.countLe
  obtain ⟨sl, hsl⟩ : ∃ sl, ss.val[idx.val]'hidx_vl = sl := ⟨_, rfl⟩
  have hwfi : SlotWfNT r.data_max.val bs r.pages.val sl := hsl ▸ (hm.slots idx.val hidx).1
  have hdmb := hpre.dataMaxBound
  have hpgb := hpre.pagesBound
  have hum := usize_max_ge
  -- the list of pages
  have hc := hwfi.chain
  have hnd := hwfi.nodup
  have hlt := hwfi.pagesLt
  have hpsl : (pagesOf bs.val r.data_max.val sl).length ≤ r.pages.val := by
    have hsub : (pagesOf bs.val r.data_max.val sl).toFinset ⊆ Finset.range r.pages.val := by
      intro p hp; rw [List.mem_toFinset] at hp; simpa using hlt p hp
    have := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hnd, Finset.card_range] at this
  have hfcl : freeCount bs.val r.data_max.val r.pages.val ≤ r.pages.val := by
    unfold freeCount
    exact (List.length_filter_le _ _).trans (by simp)
  have hfp := hm.freeCount
  obtain ⟨t', bs', fp', hloop, hbs', hfp', hcl⟩ := hold_loop_spec mem hpre.laws
    (pagesOf bs.val r.data_max.val sl) r.memory r.slots r.count r.data_max r.pages r.free_pages
    r.holding r.assembled r.earliest sl.pages bs hbs hc hnd hlt hm.arenaLe (by omega)
  -- the slot
  obtain ⟨back, hmut, hback⟩ := sliceLawful_as_mut hpre.laws.1 r.slots ss hss
  obtain ⟨x, ib, hib, hxv, hibv⟩ := slice_index_mut_ok ss idx hidx_vl
  subst hibv
  rw [hxv, hsl] at hib
  obtain ⟨x0, hx0, hx0v⟩ := slice_index_ok ss idx hidx_vl
  rw [hx0v, hsl] at hx0
  let ss' := ss.set idx (heldSlot sl)
  have hss'v : ss'.val = ss.val.set idx.val (heldSlot sl) := Slice.set_val_eq ss idx (heldSlot sl)
  have hss'l : ss'.length = ss.length := by simp only [Slice.length, hss'v, List.length_set]
  have hss' : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (back ss') = ok ss' := hback ss' hss'l
  let r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
    { memory := t', slots := back ss', count := r.count, data_max := r.data_max, pages := r.pages,
      free_pages := fp', holding := idx, assembled := r.assembled, earliest := r.earliest }
  have hcnt1 : r1.count.val ≤ ss'.length := by
    show r.count.val ≤ ss'.length; rw [hss'l]; exact hm.countLe
  obtain ⟨e, hrec, hev⟩ := reasm_recount_spec mem r1 ss' hss' hcnt1
  let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { r1 with earliest := e }
  have hget : ∀ i (hi : i < ss'.val.length) (hi0 : i < ss.val.length), i ≠ idx.val →
      ss'.val[i]'hi = ss.val[i]'hi0 := by
    intro i hi hi0 hne; simp only [hss'v, List.getElem_set_ne (Ne.symm hne)]
  have hgetx : ∀ (hi : idx.val < ss'.val.length), ss'.val[idx.val]'hi = heldSlot sl := by
    intro hi; simp only [hss'v, List.getElem_set_self]
  have hheld_pages : (heldSlot sl).pages.val = 65535 := no_page_val
  have hheld_ph : (heldSlot sl).phase = .Held := rfl
  -- other slots keep their pages
  have hag : ∀ j (hj : j < ss.val.length), j < r.count.val → j ≠ idx.val →
      PagesAgree bs.val bs'.val r.data_max.val (ss.val[j]'hj) := by
    intro j hj hjc hne p hp k hk
    apply hcl.frame
    intro q hq
    have hpq : q ≠ p := by
      intro e; subst e
      have := hm.pagesDisjoint j idx.val hjc hidx hne q hp
      rw [hsl] at this; exact this hq
    exact pageBase_apart hpq k hk
  have hwfo : ∀ j (hj : j < ss.val.length) (hjc : j < r.count.val), j ≠ idx.val →
      SlotWf r.data_max.val bs' r.pages.val (ss.val[j]'hj) := fun j hj hjc hne =>
    ((hm.slots j hjc).toWf hne).of_agree (hag j hj hjc hne)
  have hpo : ∀ j (hj : j < ss.val.length) (hjc : j < r.count.val), j ≠ idx.val →
      pagesOf bs'.val r.data_max.val (ss.val[j]'hj) = pagesOf bs.val r.data_max.val (ss.val[j]'hj) :=
    fun j hj hjc hne => ((hm.slots j hjc).1.slotAgree (hag j hj hjc hne)).pages
  have hmem' : ReasmMemOf (fun _ sl => SlotWf r'.data_max.val bs' r'.pages.val sl) r' ss' bs' := by
    refine
      { countLe := hcnt1
        arenaLe := by show arenaNat _ _ ≤ bs'.val.length; rw [hcl.len]; exact hm.arenaLe
        slots := fun i hi => ?_
        heldIff := fun i hi _ => ?_
        keysDistinct := fun i j hi hj hne hacti hactj => ?_
        pagesDisjoint := fun i j hi hj hne p hp => ?_
        freeClean := fun p hp hfree j hj => ?_
        freeCount := ?_ }
    · change i < r.count.val at hi
      by_cases h : i = idx.val
      · subst h; rw [hgetx]
        obtain ⟨ssw, bsw, hssw, hbsw, hmw⟩ := hwf.memSlices
        rw [hss, Result.ok.injEq] at hssw; subst hssw
        rw [hbs, Result.ok.injEq] at hbsw; subst hbsw
        have hfull := hmw.slots idx.val hidx
        rw [hsl] at hfull
        have hsact := hact ss hss hidx_vl
        rw [hsl] at hsact
        exact slotWf_held hfull (by intro hf; rw [hf] at hsact; cases hsact)
      · rw [hget i _ (Nat.lt_of_lt_of_le hi hm.countLe) h]
        exact hwfo i _ hi h
    · change i < r.count.val at hi
      by_cases h : i = idx.val
      · subst h; rw [hgetx, hheld_ph]
        exact ⟨fun _ => rfl, fun _ => rfl⟩
      · rw [hget i _ (Nat.lt_of_lt_of_le hi hm.countLe) h]
        have := hm.heldIff i hi h
        rw [hhc] at this
        exact ⟨fun hh => absurd (this.mp hh) (by omega), fun hh => absurd hh (Ne.symm (by exact h))⟩
    · change i < r.count.val at hi
      change j < r.count.val at hj
      by_cases h1 : i = idx.val
      · subst h1; rw [hgetx, hheld_ph] at hacti; cases hacti
      · by_cases h2 : j = idx.val
        · subst h2; rw [hgetx, hheld_ph] at hactj; cases hactj
        · rw [hget i _ (Nat.lt_of_lt_of_le hi hm.countLe) h1] at hacti ⊢
          rw [hget j _ (Nat.lt_of_lt_of_le hj hm.countLe) h2] at hactj ⊢
          exact hm.keysDistinct i j hi hj hne hacti hactj
    · change i < r.count.val at hi
      change j < r.count.val at hj
      by_cases h1 : i = idx.val
      · subst h1; rw [hgetx, pagesOf_noPage hheld_pages] at hp; cases hp
      · by_cases h2 : j = idx.val
        · subst h2; rw [hgetx, pagesOf_noPage hheld_pages]; exact List.not_mem_nil
        · rw [hget i _ (Nat.lt_of_lt_of_le hi hm.countLe) h1] at hp
          rw [hget j _ (Nat.lt_of_lt_of_le hj hm.countLe) h2]
          change p ∈ pagesOf bs'.val r.data_max.val _ at hp
          change p ∉ pagesOf bs'.val r.data_max.val _
          rw [hpo i _ hi h1] at hp; rw [hpo j _ hj h2]
          exact hm.pagesDisjoint i j hi hj hne p hp
    · change p < r.pages.val at hp
      change pgIndex bs'.val r.data_max.val p = 65534 at hfree
      change pgMark bs'.val r.data_max.val p j = 0
      by_cases hin : p ∈ pagesOf bs.val r.data_max.val sl
      · exact (hcl.cleared p hin).2.2 j hj
      · have hpa : PageAgree bs.val bs'.val r.data_max.val p := pageAgree_of fun k hk =>
          hcl.frame _ fun q hq => pageBase_apart (show q ≠ p from fun e => hin (e ▸ hq)) k hk
        rw [hpa.index] at hfree
        rw [hpa.mark j hj]
        exact hm.freeClean p hp hfree j hj
    · show fp'.val = freeCount bs'.val r.data_max.val r.pages.val
      have hfc := freeCount_add hnd (hwfi.notFree hdmb) (fun p hp => (hcl.cleared p hp).2.1)
        (fun p hp => (pageAgree_of (bs := bs.val) (bs' := bs'.val) (dm := r.data_max.val) (p := p)
          fun k hk => hcl.frame _ fun q hq =>
            pageBase_apart (show q ≠ p from fun e => hp (e ▸ hq)) k hk).index) r.pages.val
      rw [hfc, List.countP_eq_length.mpr (fun p hp => by simpa using hlt p hp), hfp', hfp]
  have hwf' : ReasmWf mem r' :=
    { laws := hpre.laws
      dataMaxBound := hdmb
      pagesBound := hpgb
      holdingBound := by show idx.val ≤ r.count.val; omega
      assembledBound := hpre.assembledBound
      heldAssembled := fun _ => hasm
      memSlices := ⟨ss', bs', hss', hbs', hmem'⟩ }
  refine ⟨r', ?_, hwf', rfl, rfl, rfl, rfl, hasm, ?_⟩
  · unfold reasm.Reassembly.hold
    have hc : ((r.holding < r.count) && (r.holding != idx)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact Or.inl hnh
    simp only [hc, Bool.false_eq_true, ↓reduceIte, bind_ok, hss, hx0]
    rw [hloop]
    simp only [bind_ok, uncurry_apply_pair, hmut, hib]
    exact hrec
  · intro ss1 bs1 ss1' bs1' h1 hb1 h1' hb1'
    rw [hss, Result.ok.injEq] at h1; subst h1
    rw [hbs, Result.ok.injEq] at hb1; subst hb1
    rw [hss', Result.ok.injEq] at h1'; subst h1'
    rw [hbs', Result.ok.injEq] at hb1'; subst hb1'
    refine ⟨hev, hss'l, hcl.len, fun _ => by rw [hss'v, hsl], fun k hk => ?_, hag⟩
    exact hcl.frame k fun q _ => Or.inl (area_apart hk)


end IpLayerReassemble
