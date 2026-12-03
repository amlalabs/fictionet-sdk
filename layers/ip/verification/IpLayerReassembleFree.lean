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
  sorry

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
      ∀ bs bs',
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok bs' →
        ∀ k < 128 + r.data_max.val, bs'.val[k]? = bs.val[k]? := by
  obtain ⟨r', hok, hwf', hcnt', hdm', hhold', _, hasm', hrel⟩ := reasm_free_wf_spec mem r idx hpre
  refine ⟨r', hok, ?_, hcnt', hdm', hhold', hasm', fun bs bs' hbs hbs' => ?_⟩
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
  obtain ⟨r', hok, hinv', hcnt', hdm', hhold', _, _⟩ :=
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
