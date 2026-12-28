import TcpLayer.Effect.Output.SentZwp
import TcpLayer.Lemmas.Emit.Plan.PreparedFin
import TcpLayer.Lemmas.Emit.Retrans.Probe
import TcpLayer.Lemmas.Stream.ProbeRto

/-! # A segment that asks for the window is a probe the specification counts

`Conn::sent` marks text or a FIN that goes at SND.UNA into a closed window
(`TcpEffect.AsksWindow`). `isEffProbe_iff` says that these are the segments the specification
counts as probes (`isEffProbe`, RFC 9293 section 3.8.6.1). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopEmitRetransProbe (synMask_zero_iff)
open TcpLayerTopTimersRowEmitResidual (PlanFlagFacts)

set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

variable {deviceMtu : Aeneas.Std.U32} {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {matched : Prop} {l : List (CallsEv Msg)} {nm : Nat}
  {row : conn.Conn Bf Rn} {inc : Inc Msg} {plan : output.Plan} {seg : TcpProtoSpec.Segment}

/-- Text or a FIN at SND.UNA goes only after our SYN was acknowledged. -/
theorem iss_lt_una_of_asks (wf : ConnectedRowWfWith laws matched row) (flags : PlanFlagFacts row plan)
    (finOk : TcpLayerSegmentFin.FinOk row plan)
    (textAcked : 0 < plan.text.val → row.send.iss.val < row.send.una.val)
    (asks : TcpEffect.AsksWindow row.incarnation.send plan) : row.send.iss.val < row.send.una.val := by
  obtain ⟨atUna, asks⟩ := asks
  by_cases text : 0 < plan.text.val
  · exact textAcked text
  · have fin := asks.resolve_left text
    exact TcpLayerTopEmitPlanFinPlace.iss_lt_una_of_fin_at_una wf flags finOk
      ((arrive.flag_mask_testBit _ _ 0 arrive.FIN_val).symm.trans (bne_iff_ne.mpr fin))
      (Nat.eq_zero_of_not_pos text) (congrArg UScalar.val atUna)

/-- The segments that ask for the window are the probes the specification counts. -/
theorem isEffProbe_iff (wf : ConnectedRowWfWith laws matched row) (flags : PlanFlagFacts row plan)
    (finOk : TcpLayerSegmentFin.FinOk row plan)
    (textAcked : 0 < plan.text.val → row.send.iss.val < row.send.una.val)
    (same : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row.state) (live : row.state ≠ .TimeWait)
    (span : TcpLayerSegmentFin.PlanTextSpan row plan) (high : plan.seq.val ≤ row.send.max.val)
    (seq : seg.header.seq = UInt32.ofNat plan.seq.val) (len : seg.data.length = plan.text.val)
    (syn : seg.header.flags.syn = plan.flags.val.testBit 1)
    (fin : seg.header.flags.fin = plan.flags.val.testBit 0) :
    isEffProbe inc.agreed inc.proto seg = true ↔
      row.incarnation.send.window = 0#u64 ∧ (plan.flags &&& arrive.SYN) = 0#u8 ∧
        TcpEffect.AsksWindow row.incarnation.send plan := by
  have room : row.send.max.val - row.send.una.val + finRoom row.send.fin ≤ 1073741826 := wf.send_room.1
  have unaMax : row.send.una.val ≤ row.send.max.val := wf.una_le_next.trans wf.next_le_max
  have issUna := wf.iss_le_una
  have finBit := arrive.flag_mask_testBit plan.flags _ 0 arrive.FIN_val
  have kind : (seg.data.length != 0 || seg.header.flags.fin) = true ↔
      plan.text > 0#u64 ∨ (plan.flags &&& arrive.FIN) ≠ 0#u8 := by
    rw [len, fin, ← finBit, Bool.or_eq_true, bne_iff_ne, bne_iff_ne]
    exact or_congr_left Nat.pos_iff_ne_zero.symm
  have start (asks : plan.text > 0#u64 ∨ (plan.flags &&& arrive.FIN) ≠ 0#u8) :
      row.send.una.val ≤ plan.seq.val ∧ plan.flags.val.testBit 1 = false := by
    rcases asks with text | fin
    · have placed := span text
      exact ⟨placed.1, placed.2.2⟩
    · have placed := finOk (finBit.symm.trans (bne_iff_ne.mpr fin))
      exact ⟨placed.2.2.1, placed.2.1⟩
  have first (noSyn : plan.flags.val.testBit 1 = false)
      (sent : row.send.iss.val < row.send.max.val) (low : row.send.una.val ≤ plan.seq.val) :
      (seg.firstDataSeq == (sndState inc.agreed inc.proto).una) = true ↔
        plan.seq = row.incarnation.send.una := by
    unfold Segment.firstDataSeq
    rw [syn, noSyn, seq, (same.snd_sync four sent).2.1, beq_iff_eq]
    refine ⟨fun same => UScalar.eq_of_val_eq ?_, fun same => by rw [same]; rfl⟩
    have same := congrArg UInt32.toNat same
    simp only [Bool.false_eq_true, ↓reduceIte, UInt32.toNat_ofNat'] at same
    simp only [conn.Conn.send] at *
    omega
  have acked := iss_lt_una_of_asks wf flags finOk textAcked
  have closed (acked : row.send.iss.val < row.send.una.val) := adoptedZero_iff_window same four live acked unaMax
  unfold isEffProbe
  rw [Bool.and_eq_true, Bool.and_eq_true, kind]
  constructor
  · rintro ⟨⟨asks, begins⟩, zero⟩
    obtain ⟨low, noSyn⟩ := start asks
    have sent : row.send.iss.val < row.send.max.val := by
      by_contra none
      have atUna : plan.seq = row.incarnation.send.una := UScalar.eq_of_val_eq (by
        simp only [conn.Conn.send] at *; omega)
      have := acked ⟨atUna, asks⟩
      omega
    have atUna := (first noSyn sent low).mp begins
    exact ⟨(closed (acked ⟨atUna, asks⟩)).mp zero, (synMask_zero_iff _).mpr noSyn, atUna, asks⟩
  · rintro ⟨shut, -, atUna, asks⟩
    obtain ⟨low, noSyn⟩ := start asks
    have acked := acked ⟨atUna, asks⟩
    exact ⟨⟨asks, (first noSyn (acked.trans_le unaMax) low).mpr atUna⟩, (closed acked).mpr shut⟩

end TcpLayerTopRowEmitRecords
