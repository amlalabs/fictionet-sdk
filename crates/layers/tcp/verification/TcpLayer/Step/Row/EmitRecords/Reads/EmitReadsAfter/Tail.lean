import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.EmitRecords.Reads.FinMaskTestBit
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.B.EmitStateOfNoFin
import TcpLayer.Lemmas.Row.PeerFinSynAcked
import TcpLayer.Lemmas.Timers.Burst.Sent.ColdTail
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RowReadsAfterEmitOfCore
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.Kept
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SynCursorKept
import TcpLayer.Lemmas.Stream.ProbeRto
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Row.Ecn.EcnHoldClockAfterEmit
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopTimersRowEmitResidual (PlanFlagFacts)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

section EmitTail

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

theorem emit_reads_after_syn_unseen
    (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowReads deviceMtu row inc)
    (hntw' : row'.state ≠ .TimeWait) (_ : HasFourTuple row'.state)
    (hu' : row'.send.una = row'.send.iss) :
    row'.retrans.probe_seen = false := by
  have hcore := C.hcore
  have hft : HasFourTuple row.state := C.hfour
  have hflags : PlanFlagFacts row s'.built.plan := C.hplan.1
  have huna' : row'.send.una = row.send.una := hcore.send_una_eq
  have hiss' : row'.send.iss = row.send.iss := hcore.send_iss_eq
  have hu : row.send.una = row.send.iss := by rw [← huna', ← hiss']; exact hu'
  have hntw0 : row.state ≠ .TimeWait := fun htw0 => hntw' (by
    change row'.incarnation.state = .TimeWait
    rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
    · exact e.trans htw0
    all_goals (have e2 : row.incarnation.state = .TimeWait := htw0; rw [e2] at e1; cases e1))
  have old := h.syn_unseen hntw0 hft hu
  have text0 : row.send_buffer.len = 0#usize → s'.built.plan.text = 0#u64 := by
    intro hl
    apply UScalar.eq_of_val_eq
    by_contra hne
    have h0 : (0#u64 : U64).val = 0 := rfl
    have hpos : 0 < s'.built.plan.text.val := by omega
    obtain ⟨_, h2, _⟩ := C.hspan hpos
    have : row.send_buffer.len.val = 0 := by rw [hl]; rfl
    omega
  have hz : s'.built.plan.text = 0#u64 ∧ row.send_cold.prev_loss_end = 0#u64 := by
    rcases (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot hft).2 hu with e | e | e | e
    · exact ⟨(hflags.synSent_only e).1, (h.syn_sent e).prev_loss_zero⟩
    · exact ⟨hflags.synRecv_no_text e, (h.syn_recv_fresh e).prev_loss_zero⟩
    · exact ⟨text0 (C.hrm0.syn_unacked_no_text hft hu e),
        (h.fw1_syn_cong (Or.inl e) hu).1.prev_loss_zero⟩
    · exact ⟨text0 (h.closing_no_text e hu), (h.fw1_syn_cong (Or.inr e) hu).1.prev_loss_zero⟩
  have nt := sent_noText_fields _ _ _ _ s'.clock row row' s'.built C.hsent hz.1 hz.2
  show row'.incarnation.retrans.probe_seen = false
  rw [nt.1]; exact old

theorem emit_reads_after_fin_past_iss
    (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowReads deviceMtu row inc)
    (_ : HasFourTuple row'.state) (at' : U64) (hs' : row'.send.fin = .Sent at') :
    row'.send.iss.val < at'.val ∧ at'.val < row'.send.max.val := by
  have hcore := C.hcore
  have hpost := C.hpost
  have hcur := C.hcur
  have hft : HasFourTuple row.state := C.hfour
  have hflags : PlanFlagFacts row s'.built.plan := C.hplan.1
  have hwf := (C.hRowsP.1.slot_wf at_ row C.hslot).connected hft
  have hiu : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := hwf.iss_le_una
  have hunx : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := hwf.una_le_next
  have hfin_b := finMask_testBit s'.built.plan.flags
  have hiss' : row'.send.iss = row.send.iss := hcore.send_iss_eq
  have hmax_le : row.send.max.val ≤ row'.send.max.val := by
    show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val
    rw [hcur.max_val]; omega
  have hmax_lt := C.ready.max_lt
  have hfe := hpost.fin_eq
  cases hb : s'.built.plan.flags.val.testBit 0
  · rw [hfin_b, hb] at hfe
    simp only [Bool.false_eq_true, ↓reduceIte] at hfe
    have hs0 : row.send.fin = conn.Fin.Sent at' := by
      change row'.incarnation.send.fin = _ at hs'; rw [hfe] at hs'; exact hs'
    obtain ⟨h1, h2⟩ := h.fin_past_iss hft at' hs0
    rw [hiss']
    exact ⟨h1, Nat.lt_of_lt_of_le h2 hmax_le⟩
  · rw [hfin_b, hb] at hfe
    simp only [↓reduceIte] at hfe
    have hs2 : row'.incarnation.send.fin = conn.Fin.Sent at' := hs'
    rw [hfe] at hs2
    have hat := conn.Fin.Sent.inj hs2
    subst hat
    have hsq := C.ready.plan_facts.seq_le_max
    have hlim_val : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
    change row.incarnation.send.max.val < seq.LIMIT.val at hmax_lt
    have hlt64 : s'.built.plan.seq.val + s'.built.plan.text.val < 2 ^ 64 := by
      have := end1.hBounds
      have hev := hcur.end_val
      have : end1.val < 2 ^ 64 := end1.hBounds
      split_ifs at hev <;> omega
    have hval : (UScalar.mk (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)) : U64).val =
        s'.built.plan.seq.val + s'.built.plan.text.val := by
      change (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)).toNat = _
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt64
    rw [hval]
    have hmax' : end1.val ≤ row'.send.max.val := by
      show end1.val ≤ row'.incarnation.send.max.val
      rw [hcur.max_val]; omega
    have hev := hcur.end_val
    rw [hfin_b, hb] at hev
    simp only [↓reduceIte] at hev
    refine ⟨?_, by omega⟩
    rw [hiss']
    obtain ⟨hnone, _, huna_seq, _, _⟩ := C.hfinOk hb
    cases hf0 : row.incarnation.send.fin with
    | None => exact absurd hf0 hnone
    | Queued =>
      obtain ⟨hseq, hne⟩ := hflags.fin_queued_at_next hb hf0
      have hne' : row.incarnation.send.next.val ≠ row.incarnation.send.iss.val :=
        fun e => hne (UScalar.eq_of_val_eq e)
      have := congrArg UScalar.val hseq
      show row.incarnation.send.iss.val < _
      omega
    | Sent at0 =>
      rcases hflags.fin_sent_fresh hb at0 hf0 with e | ⟨hseq, hne⟩
      · have h1 : row.incarnation.send.iss.val < at0.val := (h.fin_past_iss hft at0 hf0).1
        show row.incarnation.send.iss.val < _
        omega
      · have hne' : row.incarnation.send.next.val ≠ row.incarnation.send.iss.val :=
          fun e => hne (UScalar.eq_of_val_eq e)
        have := congrArg UScalar.val hseq
        show row.incarnation.send.iss.val < _
        omega

theorem emit_reads_after_iss_guard
    (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowReads deviceMtu row inc) :
    TcpLayerTopRowReads.IssGuard row' := by
  intro _ hu'
  have hcore := C.hcore
  have hpost := C.hpost
  have hcur := C.hcur
  have hft : HasFourTuple row.state := C.hfour
  have hflags : PlanFlagFacts row s'.built.plan := C.hplan.1
  have hwf := (C.hRowsP.1.slot_wf at_ row C.hslot).connected hft
  have hiu : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := hwf.iss_le_una
  have hunx : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := hwf.una_le_next
  have hnxm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := hwf.next_le_max
  have hsyn_b := TcpLayerTopTimersRowEmitActive.synMask_testBit s'.built.plan.flags
  have hfin_b := finMask_testBit s'.built.plan.flags
  have huna' : row'.send.una = row.send.una := hcore.send_una_eq
  have hiss' : row'.send.iss = row.send.iss := hcore.send_iss_eq
  have hmax_le : row.send.max.val ≤ row'.send.max.val := by
    show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val
    rw [hcur.max_val]; omega
  have hmax_lt := C.ready.max_lt
  have hu : row.send.una = row.send.iss := by rw [← huna', ← hiss']; exact hu'
  have hstate := (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot hft).2 hu
  obtain ⟨hold, cut, wait⟩ := h.iss_guard hstate hu
  have text0 : row.send_buffer.len = 0#usize → s'.built.plan.text = 0#u64 := by
    intro hl
    apply UScalar.eq_of_val_eq
    by_contra hne
    have h0 : (0#u64 : U64).val = 0 := rfl
    have hpos : 0 < s'.built.plan.text.val := by omega
    obtain ⟨_, h2, _⟩ := C.hspan hpos
    have : row.send_buffer.len.val = 0 := by rw [hl]; rfl
    omega
  have htext : s'.built.plan.text = 0#u64 := by
    rcases hstate with e | e | e | e
    · exact (hflags.synSent_only e).1
    · exact hflags.synRecv_no_text e
    · exact text0 (C.hrm0.syn_unacked_no_text hft hu e)
    · exact text0 (h.closing_no_text e hu)
  have htv : s'.built.plan.text.val = 0 := by rw [htext]; rfl
  by_cases rep : TcpLayerTopTimersRowEmitResidual.RepeatsSynAck row s'.built.plan
  · refine ⟨by rw [show row'.ecn.timer_hold = row.ecn.timer_hold from hpost.ecn_hold_kept]; exact hold,
      fun _ => ?_, fun hm _ => ?_⟩
    · change (TcpLayerTier1.eceDataEnd row'.incarnation.send).val ≤
        row'.incarnation.ecn.reduced_until.val
      rw [(hpost.repeat_fields rep).2, TcpEffect.greater_val]
      exact Nat.le_max_right _ _
    · exfalso
      have below : s'.built.plan.seq.val < row.incarnation.send.max.val := rep.2.2.1
      have hb1 : s'.built.plan.flags.val.testBit 1 = true := by
        rw [← hsyn_b]; exact bne_iff_ne.mpr rep.2.1
      have hseqv := congrArg UScalar.val (hflags.syn_at_iss hb1).1
      have hmv := congrArg UScalar.val hm
      have hiv := congrArg UScalar.val hiss'
      have hml := hmax_le
      change row'.incarnation.send.max.val = row'.incarnation.send.iss.val at hmv
      change row'.incarnation.send.iss.val = row.incarnation.send.iss.val at hiv
      change row.incarnation.send.max.val ≤ row'.incarnation.send.max.val at hml
      omega
  have hcong : row'.congestion = row.congestion := hpost.congestion_kept rep
  have hru : row'.ecn.reduced_until = row.ecn.reduced_until := hpost.ecn_reduced_kept rep
  have hsq := C.ready.plan_facts.seq_le_max
  have hev := hcur.end_val
  have hafter : ∀ at0, row.send.fin = conn.Fin.Sent at0 →
      end1.val ≤ max row.send.max.val (row.send.iss.val + 1) := by
    intro at0 hf0
    obtain ⟨h1, h2⟩ := h.fin_past_iss hft at0 hf0
    change row.incarnation.send.iss.val < at0.val at h1
    change at0.val < row.incarnation.send.max.val at h2
    change end1.val ≤ max row.incarnation.send.max.val (row.incarnation.send.iss.val + 1)
    rw [hev, hsyn_b, hfin_b]
    cases hb1 : s'.built.plan.flags.val.testBit 1
    · cases hb0 : s'.built.plan.flags.val.testBit 0
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have hle : s'.built.plan.seq.val ≤ at0.val := by
          rcases hflags.fin_sent_fresh hb0 at0 hf0 with e | ⟨e, _⟩
          · omega
          · rcases hflags.fin_sent_at_ge hb0 at0 hf0 with e2 | e2
            · omega
            · have := congrArg UScalar.val e; omega
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · obtain ⟨e1, _, e3⟩ := hflags.syn_at_iss hb1
      have := congrArg UScalar.val e1
      rw [e3]; simp only [↓reduceIte, Bool.false_eq_true]; omega
  have hle := TcpLayerTopTimersRowEmitResidual.eceDataEnd_after_emit_le (n := 0) hcore hcur hpost
    hsq hflags.syn_at_iss hafter (by
      change 0 = s'.built.plan.seq.val + s'.built.plan.text.val -
        max row.incarnation.send.max.val s'.built.plan.seq.val
      omega)
  have hiss_v : row'.send.iss.val = row.send.iss.val := congrArg UScalar.val hiss'
  have hmax_le' : row.send.max.val ≤ row'.send.max.val := hmax_le
  refine ⟨by rw [show row'.ecn.timer_hold = row.ecn.timer_hold from hpost.ecn_hold_kept]; exact hold,
    fun hc => ?_, fun hm hc => ?_⟩
  · rw [hcong] at hc
    rw [hru]
    rw [hiss_v] at hle
    by_cases hde : row.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd row.send).val
    · have := cut hc
      omega
    · have hmi : row.send.max = row.send.iss := by
        cases hf : row.send.fin with
        | Sent at0 =>
          exfalso
          obtain ⟨h1, h2⟩ := h.fin_past_iss hft at0 hf
          rw [TcpLayerTier1.eceDataEnd_val_of_sent hf] at hde
          omega
        | None | Queued =>
          rw [TcpLayerTier1.eceDataEnd_of_not_sent (send := row.send)
            (fun x hx => by rw [hf] at hx; cases hx)] at hde
          apply UScalar.eq_of_val_eq
          change row.incarnation.send.max.val = row.incarnation.send.iss.val
          change ¬ row.incarnation.send.iss.val + 1 ≤ row.incarnation.send.max.val at hde
          omega
      have hw := wait hmi hc
      have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      have hml := hmax_lt
      change row.incarnation.send.max.val < seq.LIMIT.val at hml
      have hb0 : row.incarnation.send.iss.val < 4611686018427387904 := by omega
      have hsat : (core.num.U64.saturating_add row.send.iss 1#u64).val = row.send.iss.val + 1 := by
        rw [core.num.U64.saturating_add_val_eq]
        have h1 : (1#u64 : U64).val = 1 := rfl
        have hb : row.send.iss.val + 1 ≤ UScalar.max .U64 := by
          change row.incarnation.send.iss.val + 1 ≤ UScalar.max .U64
          scalar_tac
        omega
      omega
  · have hmv : row.send.max = row.send.iss := by
      apply UScalar.eq_of_val_eq
      have := congrArg UScalar.val hm
      rw [hiss_v] at this
      have hi := hiu
      change row.incarnation.send.max.val ≤ row'.incarnation.send.max.val at hmax_le'
      change row'.incarnation.send.max.val = row.incarnation.send.iss.val at this
      change row.incarnation.send.max.val = row.incarnation.send.iss.val
      omega
    rw [hcong] at hc
    rw [hru, hiss']
    exact wait hmv hc

theorem emit_reads_after_fw1_keep
    (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowReads deviceMtu row inc)
    (hack_bit : seg.header.flags.ack = s'.built.plan.flags.val.testBit 4)
    (hfw' : row'.state = .FinWait1 ∨ row'.state = .Closing)
    (hu' : row'.send.una = row'.send.iss) :
    (row.state = .FinWait1 ∨ row.state = .Closing ∨ row.state = .SynReceived) ∧
      row.send.una = row.send.iss ∧
      row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end ∧
      seg.isInitialSyn = false ∧
      (seg.header.flags.syn = true → row.send.next = row.send.iss) ∧
      (row'.send.next = row'.send.iss → row.send.next = row.send.iss ∧ seg.header.flags.syn = false) := by
  have hcore := C.hcore
  have hpost := C.hpost
  have hcur := C.hcur
  have hft : HasFourTuple row.state := C.hfour
  have hwf := (C.hRowsP.1.slot_wf at_ row C.hslot).connected hft
  have hiu : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := hwf.iss_le_una
  have hunx : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := hwf.una_le_next
  have hflags : PlanFlagFacts row s'.built.plan := C.hplan.1
  have hsyn_b := TcpLayerTopTimersRowEmitActive.synMask_testBit s'.built.plan.flags
  have hfin_b := finMask_testBit s'.built.plan.flags
  have hst_nofin : s'.built.plan.flags.val.testBit 0 = false → row'.state = row.state := by
    intro hf
    have e := hpost.state_eq
    rw [hfin_b, hf] at e
    exact e
  have huna' : row'.send.una = row.send.una := hcore.send_una_eq
  have hiss' : row'.send.iss = row.send.iss := hcore.send_iss_eq
  have hu : row.send.una = row.send.iss := by rw [← huna', ← hiss']; exact hu'
  have hstate : row.state = .FinWait1 ∨ row.state = .Closing ∨ row.state = .SynReceived := by
    rcases (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot hft).2 hu with e | e | e | e
    · exfalso
      have e0 : row.incarnation.state = .SynSent := e
      have hst := hst_nofin (hflags.synSent_only e0).2.1
      have : row'.incarnation.state = .SynSent := hst.trans e0
      rcases hfw' with f | f <;>
        (change row'.incarnation.state = _ at f; rw [this] at f; cases f)
    · exact Or.inr (Or.inr e)
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  have hns : row.incarnation.state ≠ .SynSent := by
    rcases hstate with e | e | e <;> (change row.incarnation.state = _ at e; rw [e]; intro c; cases c)
  have text0 : row.send_buffer.len = 0#usize → s'.built.plan.text = 0#u64 := by
    intro hl
    apply UScalar.eq_of_val_eq
    by_contra hne
    have h0 : (0#u64 : U64).val = 0 := rfl
    have hpos : 0 < s'.built.plan.text.val := by omega
    obtain ⟨_, h2, _⟩ := C.hspan hpos
    have : row.send_buffer.len.val = 0 := by rw [hl]; rfl
    omega
  have hz : s'.built.plan.text = 0#u64 ∧ row.send_cold.prev_loss_end = 0#u64 := by
    rcases hstate with e | e | e
    · exact ⟨text0 (C.hrm0.syn_unacked_no_text hft hu e),
        (h.fw1_syn_cong (Or.inl e) hu).1.prev_loss_zero⟩
    · exact ⟨text0 (h.closing_no_text e hu), (h.fw1_syn_cong (Or.inr e) hu).1.prev_loss_zero⟩
    · exact ⟨hflags.synRecv_no_text e, (h.syn_recv_fresh e).prev_loss_zero⟩
  have nt := sent_noText_fields _ _ _ _ s'.clock row row' s'.built C.hsent hz.1 hz.2
  have hack4 := hflags.ack_unless_synSent hns
  have hsyn_next : s'.built.plan.flags.val.testBit 1 = true →
      row.incarnation.send.next = row.incarnation.send.iss := fun hb =>
    (hflags.syn_only_at_unacked hb).resolve_left hns
  refine ⟨hstate, hu, nt.2.2.2.2.2, ?_, ?_, ?_⟩
  · show (seg.header.flags.syn && !seg.header.flags.ack) = false
    rw [hack_bit, hack4]; simp
  · intro hs
    exact hsyn_next (by rw [← C.hsyn]; exact hs)
  · intro hn'
    have hnv : row'.incarnation.send.next.val = row'.incarnation.send.iss.val := congrArg UScalar.val hn'
    have hi1 : row'.incarnation.send.iss.val = row.incarnation.send.iss.val :=
      congrArg UScalar.val hcore.send_iss_eq
    have hnx := hcur.next_val
    have hnle : row.incarnation.send.next.val ≤ row'.incarnation.send.next.val := by
      rw [hnx]; split <;> omega
    have hn0 : row.incarnation.send.next = row.incarnation.send.iss :=
      UScalar.eq_of_val_eq (by omega)
    refine ⟨hn0, ?_⟩
    show seg.header.flags.syn = false
    rw [C.hsyn]
    cases hb : s'.built.plan.flags.val.testBit 1
    · rfl
    · exfalso
      obtain ⟨hseq, htx0, hf0⟩ := hflags.syn_at_iss hb
      have hsm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := by
        rw [hsyn_b]; exact hb
      have hfm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
        rw [hfin_b]; exact hf0
      have hz0 : (0#u64 : U64).val = 0 := rfl
      have hev := hcur.end_val
      rw [hsm, hfm, htx0] at hev
      simp only [↓reduceIte, Bool.false_eq_true] at hev
      rw [hz0] at hev
      have hsv := congrArg UScalar.val hseq
      have hne : end1 ≠ s'.built.plan.seq := fun e => by
        have := congrArg UScalar.val e; omega
      simp only [hne, ↓reduceIte] at hnx
      omega

theorem emit_reads_after_rto
    (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowReads deviceMtu row inc)
    (_ : HasFourTuple row'.state) (hhold' : row'.ecn.timer_hold = false)
    (hflight' : row'.send.una.val < row'.send.max.val) :
    row'.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ row'.now.val + max 1000 row'.rtt.rto.val := by
  have hcore := C.hcore
  have hpost := C.hpost
  have hcur := C.hcur
  have hft : HasFourTuple row.state := C.hfour
  have huna' : row'.send.una = row.send.una := hcore.send_una_eq
  have hhold : row.ecn.timer_hold = false := by
    have e : row'.ecn.timer_hold = row.ecn.timer_hold := hpost.ecn_hold_kept
    rw [← e]; exact hhold'
  have hu : row'.send.una.val = row.send.una.val := by rw [huna']
  have owed : (0 < s'.built.plan.text.val ∨
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∨
      row.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ s'.clock.val + max 1000 row.rtt.rto.val := by
    by_cases hfl : row.send.una.val < row.send.max.val
    · rcases h.rto_armed hft hhold hfl with a | a
      · exact Or.inr (Or.inl a)
      · right; right; rw [← C.hnow]; exact a
    · left
      apply hcur.end_ne.mp
      intro heq
      have hm := hcur.max_val
      rw [heq] at hm
      have hsq := C.ready.plan_facts.seq_le_max
      change row'.incarnation.send.una.val < row'.incarnation.send.max.val at hflight'
      change ¬ row.incarnation.send.una.val < row.incarnation.send.max.val at hfl
      change row'.incarnation.send.una.val = row.incarnation.send.una.val at hu
      omega
  obtain ⟨_, _, hrtt, hres⟩ := TcpLayerTopTimersBurstSent.sent_retransmit_armed _ _ _ _ s'.clock row row'
    s'.built C.ready.rto_ge owed C.hsent
  have hnow' : row'.now = s'.clock := hcore.now_eq.trans C.hnow
  rcases hres with a | a | ⟨hh, _⟩
  · exact Or.inl a
  · right; rw [hnow']; exact a
  · rw [hhold] at hh; cases hh


theorem emit_reads_after_probe_sync
    (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowReads deviceMtu row inc)
    (_ : HasFourTuple row'.state) :
    (row'.retrans.probe_seen = true ↔
      ((withPrefix (inc.proto ++ [.sent tx])).any fun pe => match pe.2 with
        | .sent x => isEffProbe inc.agreed pe.1 x.seg | _ => false) = true) ∧
    (row'.probe_answered = conn.Answered.Yes → row'.retrans.probe_seen = true) := by
  have htx := C.htx
  subst htx
  have hpost := C.hpost
  have hft : HasFourTuple row.state := C.hfour
  have hflags : PlanFlagFacts row s'.built.plan := C.hplan.1
  have hwf := (C.hRowsP.1.slot_wf at_ row C.hslot).connected hft
  have hiu : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := hwf.iss_le_una
  have hunx : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := hwf.una_le_next
  have hnxm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := hwf.next_le_max
  obtain ⟨hold_iff, hold_ans⟩ := h.probe_sync hft
  have hseen' : row'.retrans.probe_seen =
      (row.retrans.probe_seen || isEffProbe inc.agreed inc.proto seg) := by
    by_cases ht : 0 < s'.built.plan.text.val
    · have text0 : row.send_buffer.len = 0#usize → s'.built.plan.text = 0#u64 := by
        intro hl
        apply UScalar.eq_of_val_eq
        by_contra hne
        have h0 : (0#u64 : U64).val = 0 := rfl
        have hpos : 0 < s'.built.plan.text.val := by omega
        obtain ⟨_, h2, _⟩ := C.hspan hpos
        have : row.send_buffer.len.val = 0 := by rw [hl]; rfl
        omega
      have htv0 : ∀ e : s'.built.plan.text = 0#u64, False := fun e => by
        rw [e] at ht; exact absurd ht (by decide)
      have hu_ne : row.send.una ≠ row.send.iss := by
        intro hu
        rcases (C.hRowsP.1.syn_una_iss_sync at_ row C.hslot hft).2 hu with e | e | e | e
        · exact htv0 (hflags.synSent_only e).1
        · exact htv0 (hflags.synRecv_no_text e)
        · exact htv0 (text0 (C.hrm0.syn_unacked_no_text hft hu e))
        · exact htv0 (text0 (h.closing_no_text e hu))
      have hntw : row.state ≠ .TimeWait := fun htw => htv0 (hflags.tw_ack_only htw).1
      have hnss : row.incarnation.state ≠ .SynSent := fun e => htv0 (hflags.synSent_only e).1
      have hnosyn : s'.built.plan.flags.val.testBit 1 = false := by
        cases hb : s'.built.plan.flags.val.testBit 1
        · rfl
        · exact (htv0 (hflags.syn_at_iss hb).2.1).elim
      have hsynmask : (s'.built.plan.flags &&& arrive.SYN) = 0#u8 := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.val_and]
        have hs : (arrive.SYN : U8).val = 2 ^ 1 := arrive.SYN_val
        rw [hs, Nat.and_two_pow, hnosyn]
        rfl
      have hiu' : row.send.iss.val < row.send.una.val := by
        have hne : row.incarnation.send.una.val ≠ row.incarnation.send.iss.val :=
          fun e => hu_ne (UScalar.eq_of_val_eq e)
        show row.incarnation.send.iss.val < row.incarnation.send.una.val
        omega
      have hum : row.send.una.val ≤ row.send.max.val := by
        show row.incarnation.send.una.val ≤ row.incarnation.send.max.val
        omega
      have hadz := adoptedZero_iff_window C.hrm0 hft hntw hiu' hum
      by_cases hw : row.incarnation.send.window = 0#u64
      · have hw' : row.send.window = 0#u64 := hw
        have hctx : coldTx row = true := by
          unfold coldTx
          have hft0 := hft
          cases hs : row.state <;> rw [hs] at hft0 <;>
            first
              | (simp [hw']; done)
              | exact absurd hs hnss
              | (simp [HasFourTuple] at hft0)
        have cold := TcpLayerTopTimersBurstSent.textColdTail_of_tx row.incarnation.cold_mask
          (C.ready.cold_tx_sound hctx)
        have hn := sent_probe_seen_text _ _ _ _ s'.clock row row' s'.built C.hsent ht
          (fun _ => cold)
        have hss := C.hrm0.snd_sync hft (Nat.lt_of_lt_of_le hiu' hum)
        have hsegsyn : seg.header.flags.syn = false := C.hsyn.trans hnosyn
        have low := (C.hspan ht).1
        have high : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := C.ready.plan_facts.seq_le_max
        have span : row.incarnation.send.max.val - row.incarnation.send.una.val +
            finRoom row.incarnation.send.fin ≤ 1073741826 := hwf.send_room.1
        have hiseff : isEffProbe inc.agreed inc.proto seg = true ↔
            TcpEffect.ProbeText row.incarnation.send s'.built.plan := by
          simp only [isEffProbe, Bool.and_eq_true, beq_iff_eq]
          unfold Segment.firstDataSeq
          rw [hsegsyn, C.hdlen, C.hseq, hss.2.1]
          simp only [Bool.false_eq_true, ↓reduceIte]
          constructor
          · rintro ⟨⟨one, first⟩, -⟩
            refine ⟨UScalar.eq_of_val_eq one, UScalar.eq_of_val_eq ?_⟩
            have same := congrArg UInt32.toNat first
            simp only [UInt32.toNat_ofNat'] at same
            change _ = row.incarnation.send.una.val % 4294967296 at same
            change row.incarnation.send.una.val ≤ _ at low
            omega
          · rintro ⟨one, first⟩
            exact ⟨⟨by rw [one]; rfl, by rw [first]⟩, hadz.mpr hw⟩
        rw [hn]
        by_cases probe : TcpEffect.ProbeText row.incarnation.send s'.built.plan
        · rw [ite_eq_left ⟨hw, hsynmask, probe⟩, hiseff.mpr probe]
          simp
        · rw [ite_eq_right (fun both => probe both.2.2), Bool.eq_false_iff.mpr (mt hiseff.mp probe)]
          simp
      · have hn := sent_probe_seen_text _ _ _ _ s'.clock row row' s'.built C.hsent ht
          (fun hw0 => absurd hw0 hw)
        rw [ite_eq_right (fun hc => hw hc.1)] at hn
        have hadf : adoptedZero inc.agreed inc.proto = false := by
          cases h0 : adoptedZero inc.agreed inc.proto
          · rfl
          · exact absurd (hadz.mp h0) hw
        have hiseff : isEffProbe inc.agreed inc.proto seg = false := by
          simp [isEffProbe, hadf]
        rw [hn, hiseff]
        simp
    · have hz : s'.built.plan.text = 0#u64 := by
        apply UScalar.eq_of_val_eq
        have h0 : (0#u64 : U64).val = 0 := rfl
        omega
      have hn := sent_probe_seen_noText _ _ _ _ s'.clock row row' s'.built C.hsent hz
      have hdl : seg.data.length = 0 := by rw [C.hdlen]; omega
      have hiseff : isEffProbe inc.agreed inc.proto seg = false := by
        simp [isEffProbe, hdl]
      rw [hn, hiseff]
      simp
  refine ⟨?_, fun hans => ?_⟩
  · rw [TcpProtoSpec.Progress.withPrefix_append, List.any_append, hseen']
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    constructor
    · intro hx
      rw [Bool.or_eq_true] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (hold_iff.mp hx)
      · exact Or.inr hx
    · intro hx
      rw [Bool.or_eq_true] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (hold_iff.mpr hx)
      · exact Or.inr hx
  · rw [hseen', hold_ans (hpost.probe_answered_le hans)]
    rfl

end EmitTail

end TcpLayerTopRowEmitRecords
