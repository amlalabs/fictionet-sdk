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
        exact ⟨fun hh => absurd (this.mp hh) (by omega), fun hh => absurd (hh.trans (show r'.holding.val = idx.val from rfl)) h⟩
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


theorem areaBytes_congr {bs bs' : List U8} {head len n : Nat} (hl : len ≤ n)
    (h : ∀ k < 128 + n, bs'[k]? = bs[k]?) : areaBytes bs' head len = areaBytes bs head len := by
  unfold areaBytes List.slice
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_drop]
  split_ifs with hk
  · exact h _ (by omega)
  · rfl

/-- `hold` under `ReasmInv`, nothing held and slot `idx` assembled: the datagram is handed
up and held, its entry gone from the table. -/
theorem reasm_hold_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize)
    (hinv : ReasmInv mem cfg r qr) (hidx : idx.val < r.count.val) (hhc : r.holding = r.count)
    (hasm : r.assembled = idx)
    (hact : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).phase.isActive = true) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ (h : idx.val < ss.val.length) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
        let k := keyOf (ss.val[idx.val]'h).key
        reasm.Reassembly.hold mem r idx = ok r' ∧
        ReasmHeldInv mem cfg r' (qr.filter (fun e => decide (e.1 ≠ k))) idx k ∧
        r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.assembled = idx ∧
        reasm.Reassembly.held mem r' = reasm.Reassembly.unit mem r idx ∧
        ∀ bs bs',
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
          ∀ k < 128 + r.data_max.val, bs'.val[k]? = bs.val[k]? := by
  intro ss hss
  obtain ⟨ss0, bs, hss0, hbs, hm⟩ := hinv.wf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  have hidx_vl : idx.val < ss.val.length := Nat.lt_of_lt_of_le hidx hm.countLe
  have hsact := hact ss hss hidx_vl
  have hnf : (ss.val[idx.val]'hidx_vl).phase ≠ .Free := by intro hf; rw [hf] at hsact; cases hsact
  have hcanon := (hm.slots idx.val hidx).keyCanon hnf
  obtain ⟨hearl0, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  obtain ⟨r', hok, hwf', hcnt', hdm', hhold', _, hasm', hrel⟩ :=
    reasm_hold_wf_spec mem r idx hinv.wf hidx hhc hasm hact
  obtain ⟨ss', bs', hss', hbs', _⟩ := hwf'.memSlices
  obtain ⟨hearl, hss'l, hbs'l, hset, harea, hag⟩ := hrel ss bs ss' bs' hss hbs hss' hbs'
  have hss'v := hset hidx_vl
  let k := keyOf (ss.val[idx.val]'hidx_vl).key
  have hget : ∀ i (hi : i < ss'.val.length) (hi0 : i < ss.val.length), i ≠ idx.val →
      ss'.val[i]'hi = ss.val[i]'hi0 := by
    intro i hi hi0 hne; simp only [hss'v, List.getElem_set_ne (Ne.symm hne)]
  have hmatch : ∀ i (hi0 : i < ss.val.length), i < r.count.val → i ≠ idx.val →
      ∀ k q, SlotMatches cfg r.data_max.val bs (ss.val[i]'hi0) k q →
        SlotMatches cfg r.data_max.val bs' (ss.val[i]'hi0) k q := by
    intro i hi0 hi hne k q hmq
    exact hmq.of_agree ((hm.slots i hi).1.slotAgree (hag i hi0 hi hne))
  have hheldInv : ReasmHeldInv mem cfg r' (qr.filter (fun e => decide (e.1 ≠ k))) idx k := by
    refine
      { wf := hwf'
        holdingEq := hhold'
        heldLt := by rw [hcnt']; exact hidx
        notInQr := fun q hm => by rw [List.mem_filter] at hm; simp at hm
        pairwise := pairwise_filter hinv.pairwise k
        matchSlices := fun ss1 bs1 hss1 hbs1 => ?_ }
    rw [hss', Result.ok.injEq] at hss1; subst hss1
    rw [hbs', Result.ok.injEq] at hbs1; subst hbs1
    refine ⟨hearl, fun hh => ?_, fun i hi hilen hacti => ?_, fun k' q hmem => ?_⟩
    · simp only [hss'v, List.getElem_set_self]; rfl
    · rw [hcnt'] at hi
      have hi0 : i < ss.val.length := Nat.lt_of_lt_of_le hi hm.countLe
      by_cases hne : i = idx.val
      · subst hne; simp only [hss'v, List.getElem_set_self] at hacti; cases hacti
      · rw [hget i hilen hi0 hne] at hacti ⊢
        obtain ⟨q, hmem, hmq⟩ := hact_qr i hi hi0 hacti
        refine ⟨q, List.mem_filter.mpr ⟨hmem, decide_eq_true fun hkeq => ?_⟩, ?_⟩
        · exact hm.keysDistinct i idx.val hi hidx hne hacti hsact (keyOf_inj hmq.keyCanon hcanon hkeq)
        · rw [hdm']; exact hmatch i hi0 hi hne _ _ hmq
    · rw [List.mem_filter] at hmem
      obtain ⟨hmem_qr, hkne⟩ := hmem
      simp only [decide_eq_true_eq] at hkne
      obtain ⟨i, hi, hi0, hacti, hmq⟩ := hqr_act k' q hmem_qr
      have hne : i ≠ idx.val := by intro e; subst e; exact hkne hmq.keyEq
      have hilen : i < ss'.val.length := by
        have : ss'.val.length = ss.val.length := hss'l
        omega
      refine ⟨i, by rw [hcnt']; exact hi, hilen, ?_, ?_⟩
      · rw [hget i hilen hi0 hne]; exact hacti
      · rw [hget i hilen hi0 hne, hdm']; exact hmatch i hi0 hi hne _ _ hmq
  refine ⟨hidx_vl, r', hok, hheldInv, hcnt', hdm', hasm', ?_, fun bs1 bs1' hb1 hb1' => ?_⟩
  · rw [reasm_held_spec mem cfg r' _ idx k hheldInv]
    have hnf' : ∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss1 →
        ∀ (h : idx.val < ss1.val.length), (ss1.val[idx.val]'h).phase ≠ .Free := by
      intro ss1 h1 h
      rw [hss', Result.ok.injEq] at h1; subst h1
      simp only [hss'v, List.getElem_set_self]; exact fun e => nomatch e
    obtain ⟨h1, u1, hu1, hu1v, _⟩ := reasm_unit_spec mem r' idx hwf' (by rw [hcnt']; exact hidx)
      hasm' hnf' ss' bs' hss' hbs'
    obtain ⟨h0, u0, hu0, hu0v, _⟩ := reasm_unit_spec mem r idx hinv.wf hidx hasm
      (fun ss1 h1 h => by rw [hss, Result.ok.injEq] at h1; subst h1; exact hnf) ss bs hss hbs
    rw [hu1, hu0]
    congr 1
    rw [Slice.eq_iff, hu1v, hu0v]
    have he : ss'.val[idx.val]'h1 = heldSlot (ss.val[idx.val]'h0) := by
      simp only [hss'v, List.getElem_set_self]
    rw [he]
    have hul : unitLen (heldSlot (ss.val[idx.val]'h0)) ≤ r.data_max.val := by
      rw [show unitLen (heldSlot (ss.val[idx.val]'h0)) = unitLen (ss.val[idx.val]'h0) from rfl]
      exact unitLen_le (hm.slots idx.val hidx) hnf
    exact areaBytes_congr hul harea
  · rw [hbs, Result.ok.injEq] at hb1; subst hb1
    rw [hbs', Result.ok.injEq] at hb1'; subst hb1'
    exact harea

/-- `release` under `ReasmHeldInv`: the slot handed up is freed; `ReasmInv` with nothing held. -/
theorem reasm_release_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (heldAt : Usize) (heldKey : FictionetSpec.Ip.Host.Key)
    (hheld : ReasmHeldInv mem cfg r qr heldAt heldKey) :
    ∃ r', reasm.Reassembly.release mem r = ok r' ∧
      ReasmInv mem cfg r' qr ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r'.count ∧
      (∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
        ∀ (h : heldAt.val < ss.val.length),
          ss'.val = ss.val.set heldAt.val (freedSlot (ss.val[heldAt.val]'h))) ∧
      ∀ bs bs',
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
        ∀ k < 128 + r.data_max.val, bs'.val[k]? = bs.val[k]? := by
  obtain ⟨ss, bs, hss, hbs, hm⟩ := hheld.wf.memSlices
  obtain ⟨_, _, hact_qr, hqr_act⟩ := hheld.matchSlices ss bs hss hbs
  have hlt := hheld.heldLt
  have hholdv : r.holding.val = heldAt.val := by rw [hheld.holdingEq]
  let r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { r with holding := r.count }
  have hpre : FreePre mem r0 heldAt.val :=
    { laws := hheld.wf.laws
      dataMaxBound := hheld.wf.dataMaxBound
      pagesBound := hheld.wf.pagesBound
      holdingBound := le_refl _
      assembledBound := hheld.wf.assembledBound
      heldAssembled := fun h => absurd h (lt_irrefl _)
      idxLt := hlt
      holdNe := by show r.count.val ≠ heldAt.val; omega
      memSlices := ⟨ss, bs, hss, hbs,
        { countLe := hm.countLe
          arenaLe := hm.arenaLe
          slots := fun i hi => (hm.slots i hi).toExc heldAt.val i
          heldIff := fun i hi hne => by
            change i < r.count.val at hi
            have := hm.heldIff i hi (by omega)
            rw [hholdv] at this
            exact ⟨fun hh => absurd (this.mp hh) hne, fun hh => by
              change i = r.count.val at hh; omega⟩
          keysDistinct := hm.keysDistinct
          pagesDisjoint := hm.pagesDisjoint
          freeClean := hm.freeClean
          freeCount := hm.freeCount }⟩ }
  obtain ⟨r', hok, hinv', hcnt', hdm', hhold', _, hslots, harea⟩ :=
    reasm_free_other_spec mem cfg r0 qr heldAt hpre hheld.pairwise
      (fun ss1 bs1 h1 hb1 => by
        rw [hss, Result.ok.injEq] at h1; subst h1
        rw [hbs, Result.ok.injEq] at hb1; subst hb1
        refine ⟨fun i hi hilen _ hact => hact_qr i hi hilen hact, fun k q hmem => ?_⟩
        obtain ⟨i, hicnt, hilen, hact, hmq⟩ := hqr_act k q hmem
        have hine : i ≠ heldAt.val := by
          intro heq; subst heq
          have hh := (hm.heldIff heldAt.val hlt (by omega)).mpr hholdv.symm
          rw [hh] at hact; cases hact
        exact ⟨i, hicnt, hilen, hine, hact, hmq⟩)
  refine ⟨r', ?_, hinv', hcnt', hdm', by rw [hhold', hcnt'], hslots, harea⟩
  unfold reasm.Reassembly.release
  have hnotge : ¬ (r.holding >= r.count) := by
    show ¬ (r.holding.val ≥ r.count.val); omega
  simp only [hnotge, ↓reduceIte]
  rw [hheld.holdingEq]
  exact hok

theorem reasm_release_noop_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (hnotHold : r.holding = r.count) :
    reasm.Reassembly.release mem r = ok r := by
  unfold reasm.Reassembly.release
  have hge : r.holding >= r.count := by
    show r.holding.val ≥ r.count.val; rw [hnotHold]
  simp only [hge, ↓reduceIte]

end IpLayerReassemble
