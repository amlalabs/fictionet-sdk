import IpLayerReassembleClear
import IpLayerReassembleFrame
import IpLayerReassembleSlots
import IpLayerReassembleNew

/-! # Reassembly: `free`

`free` frees a slot's pages and the slot. `FreePre` is what it needs: the
structure of `ReasmWfExc` for the slot freed, which need not be the held slot
exactly when it is `Held` (`release` frees the slot handed up). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

open FictionetSpec.Ip FictionetSpec.Ip.Host

theorem SlotWfNT.nodup {dataMax pages : Nat} {bs : Slice U8} {sl : reasm.Slot}
    (h : SlotWfNT dataMax bs pages sl) : (pagesOf bs.val dataMax sl).Nodup :=
  h.sorted.imp (fun hlt => Nat.ne_of_lt hlt ∘ congrArg _)

theorem SlotWfNT.notFree {dataMax pages : Nat} {bs : Slice U8} {sl : reasm.Slot}
    (h : SlotWfNT dataMax bs pages sl) (hdm : dataMax ≤ 65472) :
    ∀ p ∈ pagesOf bs.val dataMax sl, pgIndex bs.val dataMax p ≠ 65534 := by
  intro p hp he
  have := h.indexFits p hp
  rw [he] at this; omega

/-- What `free` of slot `idx` needs. -/
structure FreePre {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Nat) : Prop where
  laws : ReasmSliceLaws mem
  dataMaxBound : r.data_max.val ≤ 65472
  pagesBound : r.pages.val ≤ 65535
  holdingBound : r.holding.val ≤ r.count.val
  assembledBound : r.assembled.val ≤ r.count.val
  heldAssembled : r.holding.val < r.count.val → r.assembled = r.holding
  idxLt : idx < r.count.val
  holdNe : r.holding.val ≠ idx
  memSlices : ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
    mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
    mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
    ReasmMemSkip (fun i sl => SlotWfExc idx r.data_max.val bs r.pages.val i sl) idx r ss bs

theorem ReasmWfExc.freePre {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {idx : Nat}
    (h : ReasmWfExc mem r idx) (hidx : idx < r.count.val) (hne : r.holding.val ≠ idx) :
    FreePre mem r idx := by
  obtain ⟨ss, bs, hss, hbs, hm⟩ := h.memSlices
  exact
    { laws := h.laws, dataMaxBound := h.dataMaxBound, pagesBound := h.pagesBound,
      holdingBound := h.holdingBound, assembledBound := h.assembledBound,
      heldAssembled := h.heldAssembled, idxLt := hidx, holdNe := hne,
      memSlices := ⟨ss, bs, hss, hbs,
        { hm with heldIff := fun i hi _ => hm.heldIff i hi (by omega) }⟩ }

theorem ReasmWf.freePre {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {idx : Nat}
    (h : ReasmWf mem r) (hidx : idx < r.count.val) (hne : r.holding.val ≠ idx) :
    FreePre mem r idx := (h.toExc idx).freePre hidx hne

/-- The slot `free` leaves. -/
def freedSlot (sl : reasm.Slot) : reasm.Slot := { sl with phase := .Free, pages := reasm.NO_PAGE }

theorem reasm_free_wf_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize)
    (hpre : FreePre mem r idx.val) :
    ∃ r', reasm.Reassembly.free mem r idx = ok r' ∧
      ReasmWf mem r' ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧
      r'.pages = r.pages ∧
      r'.assembled = (if r.assembled = idx then r.count else r.assembled) ∧
      ∀ ss bs ss' bs',
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
        r'.earliest.val = minWake (ss'.val.take r'.count.val) ∧
        ss'.length = ss.length ∧ bs'.length = bs.length ∧
        (∀ (h : idx.val < ss.val.length),
          ss'.val = ss.val.set idx.val (freedSlot (ss.val[idx.val]'h))) ∧
        (∀ k < 128 + r.data_max.val, bs'.val[k]? = bs.val[k]?) ∧
        (∀ j (hj : j < ss.val.length), j < r.count.val → j ≠ idx.val →
          PagesAgree bs.val bs'.val r.data_max.val (ss.val[j]'hj)) := by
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
  obtain ⟨t', bs', fp', hloop, hbs', hfp', hcl⟩ := free_loop_spec mem hpre.laws
    (pagesOf bs.val r.data_max.val sl) r.memory r.slots r.count r.data_max r.pages r.free_pages
    r.holding r.assembled r.earliest sl.pages bs hbs hc hnd hlt hm.arenaLe (by omega)
  -- the slot
  obtain ⟨back, hmut, hback⟩ := sliceLawful_as_mut hpre.laws.1 r.slots ss hss
  obtain ⟨x, ib, hib, hxv, hibv⟩ := slice_index_mut_ok ss idx hidx_vl
  subst hibv
  rw [hxv, hsl] at hib
  obtain ⟨x0, hx0, hx0v⟩ := slice_index_ok ss idx hidx_vl
  rw [hx0v, hsl] at hx0
  let ss' := ss.set idx (freedSlot sl)
  have hss'v : ss'.val = ss.val.set idx.val (freedSlot sl) := Slice.set_val_eq ss idx (freedSlot sl)
  have hss'l : ss'.length = ss.length := by simp only [Slice.length, hss'v, List.length_set]
  have hss' : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (back ss') = ok ss' := hback ss' hss'l
  let i7 : Usize := if r.assembled = idx then r.count else r.assembled
  let r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe :=
    { memory := t', slots := back ss', count := r.count, data_max := r.data_max, pages := r.pages,
      free_pages := fp', holding := r.holding, assembled := i7, earliest := r.earliest }
  have hcnt1 : r1.count.val ≤ ss'.length := by
    show r.count.val ≤ ss'.length; rw [hss'l]; exact hm.countLe
  obtain ⟨e, hrec, hev⟩ := reasm_recount_spec mem r1 ss' hss' hcnt1
  let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { r1 with earliest := e }
  have hget : ∀ i (hi : i < ss'.val.length) (hi0 : i < ss.val.length), i ≠ idx.val →
      ss'.val[i]'hi = ss.val[i]'hi0 := by
    intro i hi hi0 hne; simp only [hss'v, List.getElem_set_ne (Ne.symm hne)]
  have hgetx : ∀ (hi : idx.val < ss'.val.length), ss'.val[idx.val]'hi = freedSlot sl := by
    intro hi; simp only [hss'v, List.getElem_set_self]
  have hfreed_pages : (freedSlot sl).pages.val = 65535 := no_page_val
  have hfreed_ph : (freedSlot sl).phase = .Free := rfl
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
        exact slotWf_free hfreed_ph hfreed_pages hwfi.reachBound
      · rw [hget i _ (Nat.lt_of_lt_of_le hi hm.countLe) h]
        exact hwfo i _ hi h
    · change i < r.count.val at hi
      by_cases h : i = idx.val
      · subst h; rw [hgetx, hfreed_ph]
        exact ⟨fun h => (nomatch h), fun h => absurd h hpre.holdNe.symm⟩
      · rw [hget i _ (Nat.lt_of_lt_of_le hi hm.countLe) h]
        exact hm.heldIff i hi h
    · change i < r.count.val at hi
      change j < r.count.val at hj
      by_cases h1 : i = idx.val
      · subst h1; rw [hgetx, hfreed_ph] at hacti; cases hacti
      · by_cases h2 : j = idx.val
        · subst h2; rw [hgetx, hfreed_ph] at hactj; cases hactj
        · rw [hget i _ (Nat.lt_of_lt_of_le hi hm.countLe) h1] at hacti ⊢
          rw [hget j _ (Nat.lt_of_lt_of_le hj hm.countLe) h2] at hactj ⊢
          exact hm.keysDistinct i j hi hj hne hacti hactj
    · change i < r.count.val at hi
      change j < r.count.val at hj
      by_cases h1 : i = idx.val
      · subst h1; rw [hgetx, pagesOf_noPage hfreed_pages] at hp; cases hp
      · by_cases h2 : j = idx.val
        · subst h2; rw [hgetx, pagesOf_noPage hfreed_pages]; exact List.not_mem_nil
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
      holdingBound := hpre.holdingBound
      assembledBound := by
        show i7.val ≤ r.count.val
        simp only [i7]; split_ifs
        · exact le_refl _
        · exact hpre.assembledBound
      heldAssembled := fun h => by
        show i7 = r.holding
        have ha := hpre.heldAssembled h
        have hne : r.assembled ≠ idx := by
          intro e; apply hpre.holdNe; rw [← ha, e]
        simp only [i7, hne, ↓reduceIte]; exact ha
      memSlices := ⟨ss', bs', hss', hbs', hmem'⟩ }
  refine ⟨r', ?_, hwf', rfl, rfl, rfl, rfl, rfl, ?_⟩
  · unfold reasm.Reassembly.free
    simp only [hss, bind_ok, hx0]
    rw [hloop]
    simp only [bind_ok, uncurry_apply_pair, hmut, hib]
    have hif : (if r.assembled = idx then ok r.count else ok r.assembled) = (ok i7 : Result Usize) := by
      simp only [i7]; split_ifs <;> rfl
    rw [hif, bind_ok]
    exact hrec
  · intro ss1 bs1 ss1' bs1' h1 hb1 h1' hb1'
    rw [hss, Result.ok.injEq] at h1; subst h1
    rw [hbs, Result.ok.injEq] at hb1; subst hb1
    rw [hss', Result.ok.injEq] at h1'; subst h1'
    rw [hbs', Result.ok.injEq] at hb1'; subst hb1'
    refine ⟨hev, hss'l, hcl.len, fun _ => by rw [hss'v, hsl], fun k hk => ?_, hag⟩
    exact hcl.frame k fun q _ => Or.inl (area_apart hk)

/-- `free` of a slot other than the held one under the matches of the other slots:
`ReasmInv` against the table without the slot's entry. -/
theorem reasm_free_other_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qrRest : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (hpre : FreePre mem r idx.val)
    (hpw : qrRest.Pairwise (fun a b => a.1 ≠ b.1))
    (hother : ∀ ss bs,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
      (∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length), i ≠ idx.val →
        (ss.val[i]'hilen).phase.isActive = true →
          ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qrRest ∧
            SlotMatches cfg r.data_max.val bs (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
      (∀ k q, (k, q) ∈ qrRest →
        ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length), i ≠ idx.val ∧
          (ss.val[i]'hilen).phase.isActive = true ∧
          SlotMatches cfg r.data_max.val bs (ss.val[i]'hilen) k q)) :
    ∃ r', reasm.Reassembly.free mem r idx = ok r' ∧
      ReasmInv mem cfg r' qrRest ∧
      r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding ∧
      r'.assembled = (if r.assembled = idx then r.count else r.assembled) ∧
      (∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
        ∀ (h : idx.val < ss.val.length), ss'.val = ss.val.set idx.val (freedSlot (ss.val[idx.val]'h))) ∧
      ∀ bs bs',
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
        ∀ k < 128 + r.data_max.val, bs'.val[k]? = bs.val[k]? := by
  obtain ⟨r', hok, hwf', hcnt', hdm', hhold', _, hasm', hrel⟩ := reasm_free_wf_spec mem r idx hpre
  refine ⟨r', hok, ?_, hcnt', hdm', hhold', hasm', fun ss1 ss1' h1 h1' => ?_, fun bs bs' hbs hbs' => ?_⟩
  · obtain ⟨ss, bs, hss, hbs, hm⟩ := hpre.memSlices
    obtain ⟨ss', bs', hss', hbs', _⟩ := hwf'.memSlices
    obtain ⟨hearl, hss'l, _, hset, _, hag⟩ := hrel ss bs ss' bs' hss hbs hss' hbs'
    obtain ⟨hact_qr, hqr_act⟩ := hother ss bs hss hbs
    have hidx_vl : idx.val < ss.val.length := Nat.lt_of_lt_of_le hpre.idxLt hm.countLe
    have hss'v := hset hidx_vl
    have hget : ∀ i (hi : i < ss'.val.length) (hi0 : i < ss.val.length), i ≠ idx.val →
        ss'.val[i]'hi = ss.val[i]'hi0 := by
      intro i hi hi0 hne; simp only [hss'v, List.getElem_set_ne (Ne.symm hne)]
    have hmatch : ∀ i (hi0 : i < ss.val.length), i < r.count.val → i ≠ idx.val →
        ∀ k q, SlotMatches cfg r.data_max.val bs (ss.val[i]'hi0) k q →
          SlotMatches cfg r.data_max.val bs' (ss.val[i]'hi0) k q := by
      intro i hi0 hi hne k q hmq
      exact hmq.of_agree ((hm.slots i hi).1.slotAgree (hag i hi0 hi hne))
    refine
      { wf := hwf'
        pairwise := hpw
        matchSlices := fun ss1 bs1 hss1 hbs1 => ?_ }
    rw [hss', Result.ok.injEq] at hss1; subst hss1
    rw [hbs', Result.ok.injEq] at hbs1; subst hbs1
    refine ⟨hearl, fun i hi hilen hact => ?_, fun k q hmem => ?_⟩
    · rw [hcnt'] at hi
      have hi0 : i < ss.val.length := Nat.lt_of_lt_of_le hi hm.countLe
      by_cases hne : i = idx.val
      · subst hne
        simp only [hss'v, List.getElem_set_self] at hact
        cases hact
      · rw [hget i hilen hi0 hne] at hact ⊢
        obtain ⟨q, hmem, hmq⟩ := hact_qr i hi hi0 hne hact
        exact ⟨q, hmem, by rw [hdm']; exact hmatch i hi0 hi hne _ _ hmq⟩
    · obtain ⟨i, hi, hi0, hne, hact, hmq⟩ := hqr_act k q hmem
      have hilen : i < ss'.val.length := by
        have : ss'.val.length = ss.val.length := hss'l
        omega
      refine ⟨i, by rw [hcnt']; exact hi, hilen, ?_, ?_⟩
      · rw [hget i hilen hi0 hne]; exact hact
      · rw [hget i hilen hi0 hne, hdm']; exact hmatch i hi0 hi hne _ _ hmq
  · obtain ⟨ss, bs, hss, hbs, _⟩ := hpre.memSlices
    obtain ⟨ss', bs', hss', hbs', _⟩ := hwf'.memSlices
    rw [hss, Result.ok.injEq] at h1; subst h1
    rw [hss', Result.ok.injEq] at h1'; subst h1'
    exact (hrel ss1 bs ss1' bs' hss hbs hss' hbs').2.2.2.1
  · obtain ⟨ss, bs0, hss, hbs0, _⟩ := hpre.memSlices
    obtain ⟨ss', bs1, hss', hbs1, _⟩ := hwf'.memSlices
    rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
    rw [hbs', Result.ok.injEq] at hbs1; subst hbs1
    exact (hrel ss bs ss' bs' hss hbs hss' hbs').2.2.2.2.1

/-- `free` under `ReasmInv`: the table loses the slot's entry when it was active. -/
theorem reasm_free_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize)
    (hinv : ReasmInv mem cfg r qr) (hidx : idx.val < r.count.val)
    (hhold_ne : r.holding.val ≠ idx.val) :
    ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∃ (h : idx.val < ss.val.length) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
        let sl := ss.val[idx.val]'h
        let qr' := if sl.phase.isActive then qr.filter (fun e => decide (e.1 ≠ keyOf sl.key)) else qr
        reasm.Reassembly.free mem r idx = ok r' ∧
        ReasmInv mem cfg r' qr' ∧
        r'.count = r.count ∧ r'.data_max = r.data_max ∧ r'.holding = r.holding := by
  intro ss hss
  obtain ⟨ss0, bs, hss0, hbs, hm⟩ := hinv.wf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  have hidx_vl : idx.val < ss.val.length := Nat.lt_of_lt_of_le hidx hm.countLe
  obtain ⟨_, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  let sl := ss.val[idx.val]'hidx_vl
  let qr' := if sl.phase.isActive then qr.filter (fun e => decide (e.1 ≠ keyOf sl.key)) else qr
  have hpw' : qr'.Pairwise (fun a b => a.1 ≠ b.1) := by
    dsimp only [qr']; split_ifs
    · exact pairwise_filter hinv.pairwise _
    · exact hinv.pairwise
  obtain ⟨r', hok, hinv', hcnt', hdm', hhold', _, _, _⟩ :=
    reasm_free_other_spec mem cfg r qr' idx (hinv.wf.freePre hidx hhold_ne) hpw'
      (fun ss1 bs1 hss1 hbs1 => by
        rw [hss, Result.ok.injEq] at hss1; subst hss1
        rw [hbs, Result.ok.injEq] at hbs1; subst hbs1
        refine ⟨fun i hi hilen hne hact => ?_, fun k q hmem => ?_⟩
        · obtain ⟨q, hmem, hmq⟩ := hact_qr i hi hilen hact
          refine ⟨q, ?_, hmq⟩
          dsimp only [qr']
          split_ifs with hsl_act
          · rw [List.mem_filter]
            refine ⟨hmem, decide_eq_true ?_⟩
            intro hkeq
            have hcanon_sl : KeyCanonical sl.key := (hm.slots idx.val hidx).1.keyCanon (by
              intro hf; rw [hf] at hsl_act; cases hsl_act)
            exact hm.keysDistinct i idx.val hi hidx hne hact hsl_act
              (keyOf_inj hmq.keyCanon hcanon_sl hkeq)
          · exact hmem
        · dsimp only [qr'] at hmem
          split_ifs at hmem with hsl_act
          · rw [List.mem_filter] at hmem
            obtain ⟨hmem_qr, hkne⟩ := hmem
            simp only [decide_eq_true_eq] at hkne
            obtain ⟨i, hicnt, hilen, hact, hmq⟩ := hqr_act k q hmem_qr
            have hine : i ≠ idx.val := by
              intro heq; subst heq
              exact hkne hmq.keyEq
            exact ⟨i, hicnt, hilen, hine, hact, hmq⟩
          · obtain ⟨i, hicnt, hilen, hact, hmq⟩ := hqr_act k q hmem
            have hine : i ≠ idx.val := by
              intro heq; subst heq
              exact hsl_act hact
            exact ⟨i, hicnt, hilen, hine, hact, hmq⟩)
  exact ⟨hidx_vl, r', hok, hinv', hcnt', hdm', hhold'⟩

/-- `drop_if_empty`: `free` when the slot holds no page and no headers, else nothing. -/
theorem reasm_drop_if_empty_eq {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (idx : Usize)
    (ss : Slice reasm.Slot)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss)
    (h : idx.val < ss.val.length) :
    reasm.Reassembly.drop_if_empty mem r idx =
      if (ss.val[idx.val]'h).pages.val = 65535 ∧ (ss.val[idx.val]'h).head.val = 0 then
        reasm.Reassembly.free mem r idx
      else ok r := by
  obtain ⟨x, hx, hxv⟩ := slice_index_ok ss idx h
  unfold reasm.Reassembly.drop_if_empty
  rw [hss, bind_ok, hx, bind_ok, ← hxv]
  have e1 : (x.pages = reasm.NO_PAGE) ↔ x.pages.val = 65535 := by
    rw [no_page_eq]; exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [e]; rfl)⟩
  have e2 : (x.head = 0#usize) ↔ x.head.val = 0 :=
    ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [e]; rfl)⟩
  by_cases hc : x.pages.val = 65535 ∧ x.head.val = 0
  · have : (decide (x.pages = reasm.NO_PAGE) && decide (x.head = 0#usize)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, e1, e2]; exact hc
    simp only [this, hc, ↓reduceIte, and_self]
  · have : (decide (x.pages = reasm.NO_PAGE) && decide (x.head = 0#usize)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, e1, e2]; tauto
    simp only [this, hc, Bool.false_eq_true, ↓reduceIte]

end IpLayerReassemble
