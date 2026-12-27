import IpLayer.Lemmas.Reassemble.ReasmTurns
import IpLayer.Lemmas.Runs
import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Lemmas.Reassemble.ReasmFind

/-! # Reassembly against RFC 3168 section 5.3 and `RfcFormIpHost.Whole`

This file: `reasm_wake_spec`, `reasm_open_wf_spec`, `reasm_open_spec`, `reasm_recount_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerReassemble

section Engine

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

/-- `reasm.Reassembly.wake` returns `r.earliest`, with `qr = [] ↔ r.earliest.val = U64.max`
and every expired slot bounding `r.earliest.val ≤ now.val`. -/
theorem reasm_wake_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (hinv : ReasmInv mem cfg r qr) :
    reasm.Reassembly.wake mem r = ok r.earliest ∧
    (qr = [] ↔ r.earliest.val = U64.max) ∧
    (∀ (i : Usize) (now : U64), i.val < r.count.val →
      reasm.Reassembly.expired mem r i now = ok true →
      r.earliest.val ≤ now.val) := by
  obtain ⟨ss, bs, hsl⟩ := hinv.wf.memSlices
  have hss := hsl.slots_ref
  have hbs := hsl.memory_ref
  have hcnt := hsl.count_le
  obtain ⟨hearl, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  refine ⟨rfl, ?_, ?_⟩
  · rw [hearl, minWake_eq_max_iff]
    constructor
    · intro hnil sl hsl
      rw [List.mem_iff_getElem] at hsl
      obtain ⟨i, hi, rfl⟩ := hsl
      have hilen : i < ss.val.length := by rw [List.length_take] at hi; omega
      have hicnt : i < r.count.val := by rw [List.length_take] at hi; omega
      rw [List.getElem_take]
      cases hact : (ss.val[i]'hilen).phase.isActive with
      | false => rfl
      | true =>
        obtain ⟨_, hmem, _⟩ := hact_qr i hicnt hilen hact
        rw [hnil] at hmem; cases hmem
    · intro hall
      cases hqr : qr with
      | nil => rfl
      | cons e rest =>
        have hmem : e ∈ qr := by rw [hqr]; exact List.mem_cons_self
        obtain ⟨i, hslot⟩ := hqr_act e.1 e.2 hmem
        have hicnt := hslot.lt_count
        have hilen := hslot.lt_len
        have hact := hslot.active
        have htl : i < (ss.val.take r.count.val).length := by
          rw [List.length_take]; simp only [Slice.length] at hcnt; omega
        have hmem_take : ss.val[i]'hilen ∈ ss.val.take r.count.val := by
          have heq : (ss.val.take r.count.val)[i]'htl = ss.val[i]'hilen := List.getElem_take
          rw [← heq]; exact List.getElem_mem htl
        have hf := hall _ hmem_take
        rw [hact] at hf; cases hf
  · intro i now hi hexp
    obtain ⟨_, _, hslot⟩ := reasm_expired_spec mem cfg r qr i now hinv hi
    obtain ⟨b, hexp_post⟩ := hslot.found
    have hexp' := hexp_post.ok_eq
    have htrue := hexp_post.on_expired
    rw [hexp, Result.ok.injEq] at hexp'
    subst hexp'
    obtain ⟨_, hentry⟩ := htrue rfl
    exact hentry.earliest_le

/-! ### `open` -/

/-- What `reasm.Reassembly.open` returns: `r` itself when every slot is in use (or there is no data
area), and otherwise the first `Free` slot `idx` moved to last arrival order and set to a fresh
`Gathering` slot for `key`, with `earliest` lowered to its wake. -/
structure OpenWfPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (key : reasm.Key) (now timeout_ms deadline : U64)
    (idx : Usize) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  ok_eq : reasm.Reassembly.open mem r key now timeout_ms = ok (idx, r')
  le_count : idx.val ≤ r.count.val
  count_eq : r'.count = r.count
  data_max_eq : r'.data_max = r.data_max
  holding_eq : r'.holding = r.holding
  memory_eq : r'.memory = r.memory
  wf : ReasmWf mem r'
  /-- No slot opened: `r` unchanged, and with a data area every slot is in use. -/
  on_full : idx = r.count → r' = r ∧ (0 < r.data_max.val → ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ j < r.count.val, ∀ (hj : j < ss.val.length), (ss.val[j]'hj).phase ≠ .Free)
  /-- Slot `idx`, which was `Free`, is now a fresh `Gathering` slot for `key` with the newest turn,
  while every other slot keeps all fields except its shifted turn. -/
  on_open : idx.val < r.count.val →
      0 < r.data_max.val ∧
      r'.earliest.val = min r.earliest.val (slotWake deadline) ∧
      ∀ ss ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok ss' →
        (∃ h : idx.val < ss.val.length, (ss.val[idx.val]'h).phase = .Free) ∧
        ss'.length = ss.length ∧
        (∀ (h : idx.val < ss'.val.length),
          ss'.val[idx.val]'h =
            { phase := .Gathering, key := key, deadline := deadline, first := now,
              timeout_ms := timeout_ms, head := 0#usize, zero := 0#usize,
              total := reasm.UNKNOWN, reach := 0#usize, ecn := 0#u8,
              cast := fictionet_interface_packets.LinkCast.Unicast, next := 0#u8, field := 0#usize,
              zero_quote := Array.repeat 8#usize 0#u8, turn := (ss'.val[idx.val]'h).turn } ∧
          (ss'.val[idx.val]'h).turn.val = r.count.val - 1) ∧
        (∀ j (hj : j < ss'.val.length) (hj0 : j < ss.val.length), j ≠ idx.val →
          ss'.val[j]'hj = { ss.val[j]'hj0 with turn := (ss'.val[j]'hj).turn }) ∧
        (∀ j, j < r.count.val → ∀ (hjl : j < ss'.val.length), j ≠ idx.val →
          (ss'.val[j]'hjl).turn.val < r.count.val - 1) ∧
        (∀ i j, i < r.count.val → j < r.count.val →
          ∀ (hli : i < ss.val.length) (hlj : j < ss.val.length)
          (hli' : i < ss'.val.length) (hlj' : j < ss'.val.length),
          i ≠ idx.val → j ≠ idx.val →
          (ss.val[i]'hli).turn.val < (ss.val[j]'hlj).turn.val →
          (ss'.val[i]'hli').turn.val < (ss'.val[j]'hlj').turn.val)

theorem reasm_open_wf_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (key : reasm.Key) (now timeout_ms deadline : U64)
    (hdlEq : core.num.U64.saturating_add now timeout_ms = deadline)
    (hwf : ReasmWf mem r) (hcanon : KeyCanonical key)
    (hfresh : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ j < r.count.val, ∀ (hj : j < ss.val.length),
        (ss.val[j]'hj).phase.isActive = true → (ss.val[j]'hj).key ≠ key) :
    ∃ (idx : Usize) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
      OpenWfPost mem r key now timeout_ms deadline idx r' := by
  by_cases hdm0 : r.data_max = 0#usize
  · exact ⟨r.count, r,
      { ok_eq := by
          unfold reasm.Reassembly.open
          simp only [lift, bind_ok, hdlEq]
          simp only [hdm0, ↓reduceIte]
        le_count := le_refl _
        count_eq := rfl
        data_max_eq := rfl
        holding_eq := rfl
        memory_eq := rfl
        wf := hwf
        on_full := fun _ => ⟨rfl, fun hpos => by
          exfalso; have : r.data_max.val = 0 := by rw [hdm0]; rfl
          omega⟩
        on_open := fun h => by omega }⟩
  · have hdm_pos : 0 < r.data_max.val := by
      have : r.data_max.val ≠ 0 := fun e => hdm0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      omega
    obtain ⟨ss, bs, hsl⟩ := hwf.memSlices
    have hss := hsl.slots_ref
    have hbs := hsl.memory_ref
    have hcnt := hsl.count_le
    have hblen := hsl.memory_fit
    have hswfs := hsl.slot_wf
    have hheld := hsl.held_iff
    have huniq := hsl.keys_distinct
    obtain ⟨idx, hff_post⟩ := reasm_first_free_spec mem r hwf ss hss
    have hff := hff_post.ok_eq
    have hidx_le := hff_post.le_count
    have hfree := hff_post.found
    have hall := hff_post.all_used
    by_cases hfull : idx = r.count
    · refine ⟨r.count, r,
        { ok_eq := ?_
          le_count := le_refl _
          count_eq := rfl
          data_max_eq := rfl
          holding_eq := rfl
          memory_eq := rfl
          wf := hwf
          on_full := fun _ => ⟨rfl, fun _ ss' hss' j hj hjl => ?_⟩
          on_open := fun h => by omega }⟩
      · unfold reasm.Reassembly.open
        simp only [lift, bind_ok, hdlEq]
        simp only [hdm0, ↓reduceIte, hff, bind_ok]
        simp only [hfull, ↓reduceIte]
      rw [hss, Result.ok.injEq] at hss'; subst hss'
      exact hall hfull j hj hjl
    · have hidx_lt : idx.val < r.count.val := by
        have : idx.val ≠ r.count.val := fun e => hfull (UScalar.eq_of_val_eq e)
        omega
      have hidx_sl : idx.val < ss.length := by omega
      obtain ⟨hidx_vl, hidx_free⟩ := hfree hidx_lt
      obtain ⟨r1, ss1, hpl_ok, hcnt1, hdm1, hhold1, hearl1, hmem1, hss1_ref, hss1_len, htv1,
        hfields1, hat1, hlt_other1, hmono1⟩ := put_last_spec mem r idx hwf hidx_lt ss hss
      have hidx_sl1 : idx.val < ss1.length := by omega
      have hidx_vl1 : idx.val < ss1.val.length := by simpa [Slice.length] using hidx_sl1
      obtain ⟨backS, hmutS, hrefS⟩ := sliceLawful_as_mut hwf.laws.1 r1.slots ss1 hss1_ref
      obtain ⟨sl1, idxBack, hidx_post⟩ := slice_index_mut_ok ss1 idx hidx_sl1
      have hidxMut := hidx_post.ok_eq
      have hsl1v := hidx_post.x_eq
      have hidxBack := hidx_post.back_eq
      let newSlot : reasm.Slot :=
        { sl1 with
          phase := .Gathering, key := key, deadline := deadline, first := now,
          timeout_ms := timeout_ms, head := 0#usize, zero := 0#usize,
          total := reasm.UNKNOWN, reach := 0#usize, ecn := 0#u8,
          cast := fictionet_interface_packets.LinkCast.Unicast, next := 0#u8, field := 0#usize,
          zero_quote := Array.repeat 8#usize 0#u8 }
      let ss' := ss1.set idx newSlot
      have hss'_val : ss'.val = ss1.val.set idx.val newSlot := Slice.set_val_eq ss1 idx newSlot
      have hss'_len : ss'.length = ss.length := by
        simp only [Slice.length, hss'_val, List.length_set]; exact hss1_len
      have hss'_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backS ss') = ok ss' :=
        hrefS ss' (by rw [hss'_len, hss1_len])
      have hwake_ex : ∃ w : U64,
          (if deadline = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok deadline) = ok w ∧
          w.val = slotWake deadline := by
        by_cases hdm : deadline = core.num.U64.MAX
        · obtain ⟨z, hz, hzv⟩ := u64_max_sub_one
          refine ⟨z, by simp only [hdm, ↓reduceIte, hz], ?_⟩
          unfold slotWake; rw [hdm, u64_max_val]; simp only [↓reduceIte, hzv]
        · refine ⟨deadline, by simp only [hdm, ↓reduceIte], ?_⟩
          unfold slotWake
          have hne : deadline.val ≠ U64.max := fun e =>
            hdm (UScalar.eq_of_val_eq (by rw [e, u64_max_val]))
          simp only [hne, ↓reduceIte]
      obtain ⟨w, hw, hwv⟩ := hwake_ex
      let earliest' : U64 := if w < r1.earliest then w else r1.earliest
      have hearl_val : earliest'.val = min r.earliest.val (slotWake deadline) := by
        dsimp only [earliest']; rw [hearl1]
        split_ifs with hltw
        · have : w.val < r.earliest.val := by scalar_tac
          rw [hwv] at this ⊢; omega
        · have : r.earliest.val ≤ w.val := by scalar_tac
          rw [hwv] at this; omega
      let r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
        { r1 with slots := backS ss', earliest := earliest' }
      have hopen_eq : (do
          let (s, as_mut_back) ← mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut r1.slots
          let (slot, index_mut_back) ← Slice.index_mut_usize s idx
          let wake ← if deadline = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok deadline
          if wake < r1.earliest then
            ok (idx, { r1 with slots := as_mut_back (index_mut_back { slot with
              phase := .Gathering, key := key, deadline := deadline, first := now,
              timeout_ms := timeout_ms, head := 0#usize, zero := 0#usize,
              total := reasm.UNKNOWN, reach := 0#usize, ecn := 0#u8,
              cast := fictionet_interface_packets.LinkCast.Unicast, next := 0#u8, field := 0#usize,
              zero_quote := Array.repeat 8#usize 0#u8 }), earliest := wake })
          else
            ok (idx, { r1 with slots := as_mut_back (index_mut_back { slot with
              phase := .Gathering, key := key, deadline := deadline, first := now,
              timeout_ms := timeout_ms, head := 0#usize, zero := 0#usize,
              total := reasm.UNKNOWN, reach := 0#usize, ecn := 0#u8,
              cast := fictionet_interface_packets.LinkCast.Unicast, next := 0#u8, field := 0#usize,
              zero_quote := Array.repeat 8#usize 0#u8 }) })) = ok (idx, r') := by
        rw [hmutS, bind_ok]
        show (Std.bind (Slice.index_mut_usize ss1 idx) _) = _
        rw [hidxMut, bind_ok]
        show (Std.bind (if deadline = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok deadline) _) = _
        rw [hw, bind_ok, hidxBack]
        dsimp only [ss', r', earliest', newSlot]
        split_ifs <;> rfl
      have hturn_same : ∀ i (hi : i < r.count.val) (hl1 : i < ss1.val.length) (hl' : i < ss'.val.length),
          (ss'.val[i]'hl').turn = (ss1.val[i]'hl1).turn := by
        intro i hi hl1 hl'
        rw [show ss'.val[i]'hl' = (ss1.val.set idx.val newSlot)[i]'(by rw [← hss'_val]; exact hl') by
          simp only [hss'_val]]
        by_cases heq : i = idx.val
        · subst heq; rw [List.getElem_set_self]; show sl1.turn = _; exact congrArg reasm.Slot.turn hsl1v
        · rw [List.getElem_set_ne (Ne.symm heq)]
      have hwf' : ReasmWf mem r' := by
        refine ReasmWf.congr (r := { r with slots := backS ss' }) hmem1 rfl hcnt1 hdm1 hhold1
          (hwf.with_slots hsl ss' ?slotsRef ?countLe ?slotWf ?heldIff ?keysDistinct ?turnsValid)
        case slotsRef => exact hss'_ref
        case countLe => rw [hss'_len]; exact hcnt
        case slotWf =>
          intro i hi hil'
          rw [show ss'.val[i]'hil' = (ss1.val.set idx.val newSlot)[i]'(by rw [← hss'_val]; exact hil') by
            simp only [hss'_val]]
          by_cases heq : i = idx.val
          · subst heq
            rw [List.getElem_set_self]
            have hwas := hswfs idx.val hidx_lt
            have hfc := hwas.freeClean hidx_free
            refine hwas.frame [.free, .slot .phase, .slot .key, .slot .deadline, .slot .first,
              .slot .timeoutMs, .slot .head, .slot .zero, .slot .total, .slot .reach, .slot .ecn,
              .slot .cast, .slot .next, .slot .field, .slot .zeroQuote] (by reasm_same) ?_
            reasm_rest
            case freeClean => exact fun h => nomatch h
            case reachBound => exact Nat.zero_le _
            case headBound => exact fun _ => Nat.zero_le _
            case zeroBound => exact fun _ => le_refl _
            case tailClean => exact fun _ b _ hb => hfc b hb
            case keyCanon => exact fun _ => hcanon
            case totalBound => exact fun _ => Or.inl rfl
          · rw [List.getElem_set_ne (Ne.symm heq)]
            have hil1 : i < ss1.val.length := by simp only [Slice.length] at *; omega
            have hil0 : i < ss.val.length := by simp only [Slice.length] at *; omega
            rw [hfields1 i hil1 hil0]
            exact (hswfs i hi).frame [] (by reasm_same) (by reasm_rest)
        case heldIff =>
          intro i hi hil'
          rw [show ss'.val[i]'hil' = (ss1.val.set idx.val newSlot)[i]'(by rw [← hss'_val]; exact hil') by
            simp only [hss'_val]]
          by_cases heq : i = idx.val
          · subst heq
            rw [List.getElem_set_self]
            have hnh : ¬ (idx.val = r.holding.val) := by
              intro hh
              have := (hheld idx.val hidx_lt).mpr hh
              rw [hidx_free] at this; cases this
            exact ⟨(fun h => nomatch h), fun h => absurd h hnh⟩
          · rw [List.getElem_set_ne (Ne.symm heq)]
            have hil1 : i < ss1.val.length := by simp only [Slice.length] at *; omega
            have hil0 : i < ss.val.length := by simp only [Slice.length] at *; omega
            rw [hfields1 i hil1 hil0]; exact hheld i hi
        case keysDistinct =>
          intro i j hi hj hili hilj hne hacti hactj
          have hget : ∀ k (hk : k < ss'.val.length),
              ss'.val[k]'hk = (ss1.val.set idx.val newSlot)[k]'(by rw [← hss'_val]; exact hk) := by
            intro k hk; simp only [hss'_val]
          rw [hget i hili] at hacti ⊢
          rw [hget j hilj] at hactj ⊢
          by_cases hiidx : i = idx.val
          · subst hiidx
            have hjne : j ≠ idx.val := Ne.symm hne
            have hj1 : j < ss1.val.length := by simp only [Slice.length] at *; omega
            have hj0 : j < ss.val.length := by simp only [Slice.length] at *; omega
            rw [List.getElem_set_ne (Ne.symm hjne), hfields1 j hj1 hj0] at hactj ⊢
            rw [List.getElem_set_self]
            exact Ne.symm (hfresh ss hss j hj hj0 hactj)
          · by_cases hjidx : j = idx.val
            · subst hjidx
              have hi1 : i < ss1.val.length := by simp only [Slice.length] at *; omega
              have hi0 : i < ss.val.length := by simp only [Slice.length] at *; omega
              rw [List.getElem_set_ne (Ne.symm hiidx), hfields1 i hi1 hi0] at hacti ⊢
              rw [List.getElem_set_self]
              exact hfresh ss hss i hi hi0 hacti
            · have hi1 : i < ss1.val.length := by simp only [Slice.length] at *; omega
              have hj1 : j < ss1.val.length := by simp only [Slice.length] at *; omega
              have hi0 : i < ss.val.length := by simp only [Slice.length] at *; omega
              have hj0 : j < ss.val.length := by simp only [Slice.length] at *; omega
              rw [List.getElem_set_ne (Ne.symm hiidx), hfields1 i hi1 hi0] at hacti ⊢
              rw [List.getElem_set_ne (Ne.symm hjidx), hfields1 j hj1 hj0] at hactj ⊢
              exact huniq i j hi hj hne hacti hactj
        case turnsValid =>
          exact htv1.of_same (by simp only [Slice.length] at *; omega) hturn_same
      refine ⟨idx, r',
        { ok_eq := ?_
          le_count := hidx_le
          count_eq := hcnt1
          data_max_eq := hdm1
          holding_eq := hhold1
          memory_eq := hmem1
          wf := hwf'
          on_full := fun h => absurd h hfull
          on_open := ?_ }⟩
      · unfold reasm.Reassembly.open
        simp only [lift, bind_ok, hdlEq]
        simp only [hdm0, ↓reduceIte, hff, bind_ok]
        simp only [hfull, ↓reduceIte, hpl_ok, bind_ok]
        exact hopen_eq
      · intro _
        refine ⟨hdm_pos, hearl_val, ?_⟩
        intro ss_a ss_b ha hb
        rw [hss, Result.ok.injEq] at ha; subst ha
        rw [hss'_ref, Result.ok.injEq] at hb; subst hb
        refine ⟨⟨hidx_vl, hidx_free⟩, hss'_len, ?_, ?_, ?_, ?_⟩
        · intro h
          have hget : ss'.val[idx.val]'h = newSlot := by
            simp only [hss'_val, List.getElem_set_self]
          refine ⟨by rw [hget], ?_⟩
          rw [hturn_same idx.val hidx_lt hidx_vl1 h]; exact hat1 hidx_vl1
        · intro j hj hj0 hne
          have hj1 : j < ss1.val.length := by simp only [Slice.length] at *; omega
          have hget : ss'.val[j]'hj = ss1.val[j]'hj1 := by
            simp only [hss'_val, List.getElem_set_ne (Ne.symm hne)]
          rw [hget, hfields1 j hj1 hj0]
        · intro j hj hjl hne
          have hj1 : j < ss1.val.length := by simp only [Slice.length] at *; omega
          rw [hturn_same j hj hj1 hjl]
          exact hlt_other1 j hj hj1 hne
        · intro i j hi hj hli hlj hli' hlj' hine hjne hlt
          have hli1 : i < ss1.val.length := by simp only [Slice.length] at *; omega
          have hlj1 : j < ss1.val.length := by simp only [Slice.length] at *; omega
          rw [hturn_same i hi hli1 hli', hturn_same j hj hlj1 hlj']
          exact hmono1 i j hi hj hli hlj hli1 hlj1 hine hjne hlt

/-- When every slot of the table is in use and none is held, the entries of the RFC table are at least as many
as the slots: the active slots have distinct keys, each the key of an entry. -/
theorem reasm_all_used_le
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (hinv : ReasmInv mem cfg r qr) (hhold : r.holding = r.count)
    (hused : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ j < r.count.val, ∀ (hj : j < ss.val.length), (ss.val[j]'hj).phase ≠ .Free) :
    r.count.val ≤ qr.length := by
  obtain ⟨ss, bs, hsl⟩ := hinv.wf.memSlices
  have hss := hsl.slots_ref
  have hbs := hsl.memory_ref
  have hcnt := hsl.count_le
  have hswfs := hsl.slot_wf
  have hheld := hsl.held_iff
  have huniq := hsl.keys_distinct
  obtain ⟨_, hact_qr, _⟩ := hinv.matchSlices ss bs hss hbs
  have hvl : ∀ j, j < r.count.val → j < ss.val.length := by
    intro j hj; simp only [Slice.length] at hcnt; omega
  have hactive : ∀ j (hj : j < r.count.val), (ss.val[j]'(hvl j hj)).phase.isActive = true := by
    intro j hj
    have hnf := hused ss hss j hj (hvl j hj)
    have hnh : (ss.val[j]'(hvl j hj)).phase ≠ .Held := by
      intro hh
      have := (hheld j hj).mp hh
      rw [hhold] at this; omega
    cases hp : (ss.val[j]'(hvl j hj)).phase with
    | Free => exact absurd hp hnf
    | Held => exact absurd hp hnh
    | Gathering => rfl
    | Abandoned => rfl
  let L : List FictionetSpec.Ip.Host.Key :=
    (List.range r.count.val).attach.map (fun j => keyOf (ss.val[j.1]'(hvl j.1 (List.mem_range.mp j.2))).key)
  have hLlen : L.length = r.count.val := by simp [L]
  have hLsub : L ⊆ qr.map Prod.fst := by
    intro x hx
    simp only [L, List.mem_map, List.mem_attach, true_and] at hx
    obtain ⟨⟨j, hj⟩, rfl⟩ := hx
    have hjl := List.mem_range.mp hj
    obtain ⟨q0, hm, _⟩ := hact_qr j hjl (hvl j hjl) (hactive j hjl)
    exact List.mem_map.mpr ⟨_, hm, rfl⟩
  have hLnd : L.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    have hi : i.1 < r.count.val := by have := i.2; omega
    have hj : j.1 < r.count.val := by have := j.2; omega
    simp only [L, List.get_eq_getElem, List.getElem_map, List.getElem_attach, List.getElem_range] at hij
    by_contra hne
    have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    have hk := keyOf_inj
      ((hswfs i.1 hi).keyCanon (hused ss hss i.1 hi (hvl i.1 hi)))
      ((hswfs j.1 hj).keyCanon (hused ss hss j.1 hj (hvl j.1 hj))) hij
    exact huniq i.1 j.1 hi hj hne' (hactive i.1 hi) (hactive j.1 hj) hk
  have hsub : L.Subperm (qr.map Prod.fst) := List.subperm_of_subset hLnd hLsub
  have := hsub.length_le
  simp only [List.length_map] at this
  omega

/-- What `reasm.Reassembly.open` returns under `ReasmInv`: `r` itself when every slot is in use, and
otherwise `r'` matching `qr` with a fresh empty entry for `key` opened at `now`. -/
structure OpenPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key) (now timeout_ms : U64)
    (idx : Usize) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  ok_eq : reasm.Reassembly.open mem r key now timeout_ms = ok (idx, r')
  le_count : idx.val ≤ r.count.val
  count_eq : r'.count = r.count
  data_max_eq : r'.data_max = r.data_max
  holding_eq : r'.holding = r.holding
  /-- No slot opened: `r` unchanged, and with a data area every slot is in use. -/
  on_full : idx = r.count → r' = r ∧ (0 < r.data_max.val → ∀ ss,
      mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ j < r.count.val, ∀ (hj : j < ss.val.length), (ss.val[j]'hj).phase ≠ .Free)
  /-- Slot `idx` opened: `r'` matches `qr` with a fresh empty entry for `key`. -/
  on_open : idx.val < r.count.val →
      0 < r.data_max.val ∧
      ReasmInv mem cfg r'
        (qr ++ [(keyOf key, { first := now.val, deadline := now.val + timeout_ms.val, fragments := [], last := none, zero := none, abandoned := false })])

/-- `reasm.Reassembly.open` under `ReasmInv`: when a slot is allocated (`idx < r.count`),
establishes `ReasmInv` with a fresh empty gathering entry for `(keyOf key, now)`. -/
theorem reasm_open_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (key : reasm.Key) (now timeout_ms : U64)
    (hinv : ReasmInv mem cfg r qr) (hcanon : KeyCanonical key)
    (hfresh : ∀ q, (keyOf key, q) ∉ qr) (hhalf : timeout_ms.val ≤ U64.max / 2) :
    ∃ (idx : Usize) (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6), OpenPost mem cfg r qr key now timeout_ms idx r' := by
  obtain ⟨deadline, hdlEq⟩ : ∃ d, core.num.U64.saturating_add now timeout_ms = d := ⟨_, rfl⟩
  have hfresh_wf : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ j < r.count.val, ∀ (hj : j < ss.val.length),
        (ss.val[j]'hj).phase.isActive = true → (ss.val[j]'hj).key ≠ key := by
    intro ss hss j hj hjl hact heq
    obtain ⟨ss0, bs, hsl0⟩ := hinv.wf.memSlices
    have hss0 := hsl0.slots_ref
    have hbs := hsl0.memory_ref
    rw [hss, Result.ok.injEq] at hss0; subst hss0
    obtain ⟨_, hact_qr, _⟩ := hinv.matchSlices ss bs hss hbs
    obtain ⟨q, hmem, _⟩ := hact_qr j hj hjl hact
    rw [heq] at hmem
    exact hfresh q hmem
  obtain ⟨idx, r', hopen_post⟩ :=
    reasm_open_wf_spec mem r key now timeout_ms deadline hdlEq hinv.wf hcanon hfresh_wf
  have hle := hopen_post.le_count
  have hcnt' := hopen_post.count_eq
  have hdm' := hopen_post.data_max_eq
  have hmem' := hopen_post.memory_eq
  have hwf' := hopen_post.wf
  have hroom := hopen_post.on_open
  refine ⟨idx, r', { hopen_post with on_open := ?_ }⟩
  intro hlt
  obtain ⟨hdm_pos, hearl', hss_eq⟩ := hroom hlt
  obtain ⟨ss, bs, hsl⟩ := hinv.wf.memSlices
  have hss := hsl.slots_ref
  have hbs := hsl.memory_ref
  have hcnt := hsl.count_le
  have hswfs := hsl.slot_wf
  obtain ⟨ss', bs', hsl'⟩ := hwf'.memSlices
  have hss' := hsl'.slots_ref
  have hbs' := hsl'.memory_ref
  have hbs_eq : bs' = bs := by rw [hmem', hbs, Result.ok.injEq] at hbs'; exact hbs'.symm
  subst bs'
  obtain ⟨⟨hidx_vl, hidx_free⟩, hss'_len, hidx_eq, hother_eq, hlt_other, hmono⟩ := hss_eq ss ss' hss hss'
  obtain ⟨hearl, hact_qr, hqr_act⟩ := hinv.matchSlices ss bs hss hbs
  let newQ : FictionetSpec.Ip.Host.Reassembly :=
    { first := now.val, deadline := now.val + timeout_ms.val, fragments := [], last := none, zero := none, abandoned := false }
  have hidx_vl' : idx.val < ss'.val.length := by simp only [Slice.length] at *; omega
  obtain ⟨hnew_fields, hnew_turn⟩ := hidx_eq hidx_vl'
  let newSlot : reasm.Slot := ss'.val[idx.val]'hidx_vl'
  have hwas_inact : (ss.val[idx.val]'hidx_vl).phase.isActive = false := by
    rw [hidx_free]; rfl
  have hearl_eq' : r'.earliest.val = minWake (ss'.val.take r'.count.val) := by
    rw [hcnt', hearl', hearl]
    have hlt_take : idx.val < (ss.val.take r.count.val).length := by
      rw [List.length_take]; simp only [Slice.length] at hcnt; omega
    have hinact_take : ((ss.val.take r.count.val)[idx.val]'hlt_take).phase.isActive = false := by
      rw [List.getElem_take]; exact hwas_inact
    have hmw_set := minWake_set_from_inactive (ss.val.take r.count.val) idx.val newSlot hlt_take hinact_take
      (by show newSlot.phase.isActive = true; rw [show newSlot = _ from hnew_fields]; rfl)
    have hdl_new : newSlot.deadline = deadline := by show (ss'.val[idx.val]'hidx_vl').deadline = _; rw [hnew_fields]
    rw [hdl_new] at hmw_set
    rw [← hmw_set]
    apply minWake_congr
    · simp only [List.length_set, List.length_take]; simp only [Slice.length] at hss'_len; omega
    · intro i h1 h2
      rw [List.getElem_take]
      by_cases heq : i = idx.val
      · subst heq; rw [List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm heq), List.getElem_take]
        have hi' : i < ss'.val.length := by rw [List.length_set, List.length_take] at h1; simp only [Slice.length] at *; omega
        have hi0 : i < ss.val.length := by simp only [Slice.length] at *; omega
        rw [hother_eq i hi' hi0 heq]; rfl
  have hnew_match : SlotMatches cfg r.data_max.val bs idx.val newSlot (keyOf key) newQ := by
    have hclean_idx := (hswfs idx.val hlt).freeClean hidx_free
    have hnf_eq : newSlot =
        { phase := .Gathering, key := key, deadline := deadline, first := now,
          timeout_ms := timeout_ms, head := 0#usize, zero := 0#usize,
          total := reasm.UNKNOWN, reach := 0#usize, ecn := 0#u8,
          cast := fictionet_interface_packets.LinkCast.Unicast, next := 0#u8, field := 0#usize,
          zero_quote := Array.repeat 8#usize 0#u8, turn := newSlot.turn } := hnew_fields
    refine
      { keyEq := by rw [hnf_eq]
        keyCanon := by rw [hnf_eq]; exact hcanon
        phaseMatch := Or.inl ⟨by rw [hnf_eq], rfl⟩
        deadlineEq := by
          rw [hnf_eq]; dsimp only [newQ]
          rw [← hdlEq, core.num.U64.saturating_add_val_eq]; simp
        firstEq := by rw [hnf_eq]
        timeoutEq := by rw [hnf_eq]
        timeoutHalf := by rw [hnf_eq]; exact hhalf
        lastWitness := fun _ _ h => nomatch h
        gathering := fun _ => ?_ }
    refine
      { total_last := Or.inl ⟨by rw [hnf_eq], rfl⟩
        reach_eq := by rw [hnf_eq]; change (0#usize).val = 0; scalar_tac
        fragments_ok := fun _ h => nomatch h
        blocks_marked := ?_
        data_held := fun _ _ first => nomatch first
        ecn_eq := by rw [hnf_eq]; change (0#u8).val = 0; scalar_tac
        ecn_no_mix := by
          rw [hnf_eq]; change ((0#u8).val &&& 9) ≠ 9
          rw [show (0#u8).val = 0 by scalar_tac]; decide
        head_zero_iff := ⟨fun _ => rfl, fun _ => by rw [hnf_eq]; change (0#usize).val = 0; scalar_tac⟩
        headless := fun _ _ h => nomatch h
        zero_source_route := fun _ _ h => nomatch h
        zero_kept := fun _ h => nomatch h }
    intro b hb
    rw [hclean_idx b hb]
    simp only [newQ, Option.some.injEq, List.not_mem_nil, false_and, exists_false, iff_false]
    exact u8_zero_ne_one
  refine ⟨hdm_pos, hinv.frame [.part .slots, .part .earliest, .table]
    (by reasm_same [hmem', hcnt', hdm', hopen_post.holding_eq]) ?_⟩
  reasm_rest
  case wf => exact hwf'
  case pairwise => exact pairwise_append_fresh hinv.pairwise (keyOf key) newQ hfresh
  case matchSlices =>
    intro ss1 bs1 hss1 hbs1
    rw [hss', Result.ok.injEq] at hss1; subst hss1
    rw [hbs', Result.ok.injEq] at hbs1; subst hbs1
    refine ⟨hearl_eq', ?_, ?_⟩
    · intro i hi hilen hact
      by_cases heq : i = idx.val
      · subst heq
        have hke : keyOf (ss'.val[idx.val]'hilen).key = keyOf key := by rw [hnew_fields]
        exact ⟨newQ, by rw [hke]; exact List.mem_append_right _ List.mem_cons_self,
          by rw [hdm', hke]; exact hnew_match⟩
      · have hilen0 : i < ss.val.length := by show i < ss.length; have : i < ss'.length := hilen; omega
        rw [hother_eq i hilen hilen0 heq] at hact ⊢
        obtain ⟨q, hmem, hm⟩ := hact_qr i (by rw [← hcnt']; exact hi) hilen0 hact
        exact ⟨q, List.mem_append_left _ hmem, by
          rw [hdm']; exact hm.frame [] (by reasm_same) (by reasm_rest)⟩
    · intro k q hmem
      rcases List.mem_append.mp hmem with hmem_old | hmem_new
      · obtain ⟨i, hslot⟩ := hqr_act k q hmem_old
        have hicnt := hslot.lt_count
        have hilen := hslot.lt_len
        have hact := hslot.active
        have hm := hslot.slot_matches
        have hine : i ≠ idx.val := by
          intro heq; subst heq
          rw [hwas_inact] at hact; cases hact
        have hilen' : i < ss'.val.length := by simp only [Slice.length] at hss'_len; omega
        refine ⟨i,
            { lt_count := (by rw [hcnt']; exact hicnt), lt_len := hilen', active := ?_, slot_matches := ?_ }⟩
        · rw [hother_eq i hilen' hilen hine]; exact hact
        · rw [hother_eq i hilen' hilen hine, hdm']; exact hm.frame [] (by reasm_same) (by reasm_rest)
      · simp only [List.mem_singleton, Prod.mk.injEq] at hmem_new
        obtain ⟨rfl, rfl⟩ := hmem_new
        refine ⟨idx.val,
            { lt_count := (by rw [hcnt']; exact hlt), lt_len := hidx_vl', active := ?_, slot_matches := ?_ }⟩
        · show newSlot.phase.isActive = true; rw [show newSlot = _ from hnew_fields]; rfl
        · rw [hdm']; exact hnew_match
  case turnOrder =>
    intro ss1 hss1
    rw [hss', Result.ok.injEq] at hss1; subst hss1
    rw [hcnt']
    intro p q hp hq i j hi hj hli hlj hai haj hki hkj
    have hq_le : q ≤ qr.length := by simp only [List.length_append, List.length_singleton] at hq; omega
    have hp_lt : p < qr.length := by omega
    have hkp : ((qr ++ [(keyOf key, newQ)])[p]'(by simp; omega)).1 = (qr[p]'hp_lt).1 := by
      rw [List.getElem_append_left hp_lt]
    rw [hkp] at hki
    have hi_ne : i ≠ idx.val := by
      intro heq; subst heq
      have hke : keyOf (ss'.val[idx.val]'hli).key = keyOf key := by rw [hnew_fields]
      rw [hke] at hki
      exact hfresh (qr[p]'hp_lt).2 (by rw [hki]; exact List.getElem_mem hp_lt)
    have hli0 : i < ss.val.length := by simp only [Slice.length] at *; omega
    by_cases hq_end : q = qr.length
    · subst hq_end
      have hkq : ((qr ++ [(keyOf key, newQ)])[qr.length]'hq).1 = keyOf key := by
        rw [List.getElem_append_right (le_refl _)]; simp
      rw [hkq] at hkj
      have hj_eq : j = idx.val := by
        by_contra hj_ne
        have hlj0 : j < ss.val.length := by simp only [Slice.length] at *; omega
        rw [hother_eq j hlj hlj0 hj_ne] at haj hkj
        obtain ⟨qj, hmj, _⟩ := hact_qr j hj hlj0 haj
        rw [hkj] at hmj
        exact hfresh qj hmj
      subst hj_eq
      rw [hnew_turn]
      exact hlt_other i hi hli hi_ne
    · have hq_lt : q < qr.length := by omega
      have hkq : ((qr ++ [(keyOf key, newQ)])[q]'hq).1 = (qr[q]'hq_lt).1 := by
        rw [List.getElem_append_left hq_lt]
      rw [hkq] at hkj
      have hj_ne : j ≠ idx.val := by
        intro heq; subst heq
        have hke : keyOf (ss'.val[idx.val]'hlj).key = keyOf key := by rw [hnew_fields]
        rw [hke] at hkj
        exact hfresh (qr[q]'hq_lt).2 (by rw [hkj]; exact List.getElem_mem hq_lt)
      have hlj0 : j < ss.val.length := by simp only [Slice.length] at *; omega
      rw [hother_eq i hli hli0 hi_ne] at hai hki
      rw [hother_eq j hlj hlj0 hj_ne] at haj hkj
      exact hmono i j hi hj hli0 hlj0 hli hlj hi_ne hj_ne
        (hinv.turnOrder ss hss p q hp hq_lt i j hi hj hli0 hlj0 hai haj hki hkj)

/-! ### `recount` -/

private theorem recount_loop_spec (count : Usize) (slots : Slice reasm.Slot)
    (hle : count.val ≤ slots.length) :
    ∀ (n : Nat) (k : Usize) (acc : U64), count.val - k.val ≤ n →
      ∃ e : U64, reasm.Reassembly.recount_loop count slots acc k = ok e ∧
        e.val = minWake ((slots.val.take count.val).drop k.val) acc.val := by
  intro n
  induction n with
  | zero =>
    intro k acc hk
    rw [reasm.Reassembly.recount_loop]
    have hnotlt : ¬ (k < count) := by show ¬ (k.val < count.val); omega
    have hnil : (slots.val.take count.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    refine ⟨acc, by simp only [hnotlt, ↓reduceIte], by rw [hnil]; rfl⟩
  | succ n ih =>
    intro k acc hk
    rw [reasm.Reassembly.recount_loop]
    by_cases hlt : k < count
    · have hklt : k.val < count.val := by scalar_tac
      have hksl : k.val < slots.length := by omega
      have hkl : k.val < (slots.val.take count.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hle; omega
      have hdrop : (slots.val.take count.val).drop k.val =
          slots.val[k.val]'(by simpa [Slice.length] using hksl) ::
            (slots.val.take count.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
      obtain ⟨sl, hsl, hslv⟩ := slice_index_ok slots k hksl
      have hphase : (match sl.phase with
          | .Free => ok false | .Gathering => ok true | .Abandoned => ok true | .Held => ok false) =
          ok sl.phase.isActive := by cases sl.phase <;> rfl
      have hwake_ex : ∃ w : U64,
          (if sl.deadline = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok sl.deadline) = ok w ∧
          w.val = slotWake sl.deadline := by
        by_cases hdm : sl.deadline = core.num.U64.MAX
        · obtain ⟨z, hz, hzv⟩ := u64_max_sub_one
          refine ⟨z, by simp only [hdm, ↓reduceIte, hz], ?_⟩
          unfold slotWake; rw [hdm, u64_max_val]; simp only [↓reduceIte, hzv]
        · refine ⟨sl.deadline, by simp only [hdm, ↓reduceIte], ?_⟩
          unfold slotWake
          have hne : sl.deadline.val ≠ U64.max := fun e =>
            hdm (UScalar.eq_of_val_eq (by rw [e, u64_max_val]))
          simp only [hne, ↓reduceIte]
      obtain ⟨w, hw, hwv⟩ := hwake_ex
      let acc1 : U64 := if sl.phase.isActive && (w < acc) then w else acc
      have hacc1_eq : (if sl.phase.isActive && (w < acc) then ok w else ok acc) = ok acc1 := by
        dsimp only [acc1]; split_ifs <;> rfl
      have hacc1_val : acc1.val =
          if sl.phase.isActive && slotWake sl.deadline < acc.val then slotWake sl.deadline else acc.val := by
        dsimp only [acc1]
        cases hact : sl.phase.isActive
        · simp
        · simp only [Bool.true_and, decide_eq_true_eq]
          by_cases hltw : w < acc
          · have hltw' : slotWake sl.deadline < acc.val := by rw [← hwv]; scalar_tac
            simp only [hltw, hltw', ↓reduceIte, hwv]
          · have hgew' : ¬ (slotWake sl.deadline < acc.val) := by rw [← hwv]; scalar_tac
            simp only [hltw, hgew', ↓reduceIte]
      have hcount_max : count.val ≤ Usize.max := by scalar_tac
      obtain ⟨k1, hk1, hk1v⟩ := usize_add1_ok k (by omega)
      obtain ⟨e, he, hev⟩ := ih k1 acc1 (by rw [hk1v]; omega)
      refine ⟨e, ?_, ?_⟩
      · simp only [hlt, ↓reduceIte, hsl, bind_ok]
        have hstep_b : (do
            let used ← match sl.phase with
              | .Free => ok false | .Gathering => ok true | .Abandoned => ok true | .Held => ok false
            let wake ← if sl.deadline = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok sl.deadline
            let acc' ← if used && (wake < acc) then ok wake else ok acc
            let k' ← k + 1#usize
            reasm.Reassembly.recount_loop count slots acc' k') = ok e := by
          rw [hphase, bind_ok, hw, bind_ok, hacc1_eq, bind_ok, hk1, bind_ok, he]
        exact hstep_b
      · rw [hev, hk1v, hdrop]
        unfold minWake
        simp only [List.foldl_cons, ← hslv, hacc1_val]
    · have hge : count.val ≤ k.val := by scalar_tac
      have hnil : (slots.val.take count.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
      refine ⟨acc, by simp only [hlt, ↓reduceIte], by rw [hnil]; rfl⟩

theorem reasm_recount_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ss : Slice reasm.Slot)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss)
    (hcnt : r.count.val ≤ ss.length) :
    ∃ e : U64,
      reasm.Reassembly.recount mem r = ok { r with earliest := e } ∧
      e.val = minWake (ss.val.take r.count.val) := by
  obtain ⟨e, he, hev⟩ := recount_loop_spec r.count ss hcnt r.count.val 0#usize core.num.U64.MAX
    (Nat.sub_le _ _)
  refine ⟨e, ?_, ?_⟩
  · unfold reasm.Reassembly.recount
    rw [hss, bind_ok, he, bind_ok]
  · rw [hev, u64_max_val]
    rw [show (0#usize).val = 0 by scalar_tac, List.drop_zero]

end Engine

end IpLayerReassemble

/-! ### What these calls may do to the reassembly slots -/

namespace IpLayerMoves

open IpLayerWire

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem reasm_recount_slots (ran : reasm.Reassembly.recount mem r = ok r') :
    r'.slots = r.slots ∧ r'.count = r.count ∧ r'.holding = r.holding := by
  walk ran r'
  unfold reasm.Reassembly.recount
  answer_steps
  exact ⟨rfl, rfl, rfl⟩

theorem reasm_open_slots (laws : MemLaws mem) {key : reasm.Key} {setting now : U64} {i : Usize}
    (ran : reasm.Reassembly.open mem r key now (slotTimeout setting key.version) = ok (i, r')) :
    SlotFound mem setting now key.version r r' i ∧ (¬ i.val < r.count.val → r' = r) := by
  unfold reasm.Reassembly.open at ran
  simp only [lift, Std.bind_ok] at ran
  have stay : SlotFound mem setting now key.version r r r.count ∧ (¬ r.count.val < r.count.val → r = r) :=
    ⟨⟨rfl, (SlotsKept.refl _).move _ _ _, fun lt => absurd lt (Nat.lt_irrefl _),
      fun _ => .refl _, Nat.le_refl _⟩, fun _ => rfl⟩
  split at ran
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; exact stay
  · obtain ⟨free, first, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; exact stay
    · rename_i some_
      have inside := reasm_first_free_lt first some_
      obtain ⟨mid, hpl, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨hmid_cnt, hmid_kept⟩ := put_last_slots laws hpl
      obtain ⟨⟨_, _⟩, taken, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨⟨old, _⟩, index, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨read, set⟩ := slot_written laws taken index
      have deadline : ∀ ms : U64, (core.num.U64.saturating_add now ms).val =
          min (now.val + ms.val) U64.max := fun ms => by
        rw [Library.u64_saturating_add_val, Nat.min_comm]
      split at ran <;>
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
        refine ⟨⟨hmid_cnt, ?_, fun _ => ⟨_, (set _).here, by simp, rfl⟩, fun out => absurd inside out,
          Nat.le_of_lt inside⟩, fun out => absurd inside out⟩
        intro j slot get used
        by_cases ne : free.val = j
        · subst ne; cases (set _).here.unique get
          exact .inr ⟨⟨rfl, deadline _, Nat.le_refl _, Nat.le_refl _⟩, id⟩
        · obtain ⟨orig, origRead, same, origUsed⟩ := hmid_kept j slot (((set _).other j slot ne).mp get)
          exact .inl ⟨orig, origRead, origUsed used, same⟩

end IpLayerMoves
