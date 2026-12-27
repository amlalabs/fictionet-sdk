import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Effect.Arrive.AckOfSyn
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Core
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.ArriveAckWith

/-! # TcpLayerTopCloseArriveAckSyncSpec: SYN observation and advancing Karn specs -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec TcpLayerTopCloseArriveUnaSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveAckSyncSpec

section SyncAck
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- **The RTT state after the ACK of our SYN** (RFC 6298 sections 2.1 to 2.5 and 5.7). On the
rows of `accept_ack_stage_detail_spec`, an ACK with SND.UNA = ISS < SEG.ACK first ends the
handshake's RTT state (`begin_data`), then observes the ACK's RTT sample, if any, on that row
`x` (`AckRttObservation`); `after_ack` keeps it. -/
theorem accept_ack_syn_observation_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : PlanningFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (_huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c') ∧
      (c.incarnation.send.una = c.incarnation.send.iss → c.send.una.val < ack.val →
        ∃ (x : conn.Conn B E) (valid : (RttProofs.config x.incarnation.rtt_config).Valid),
          x.incarnation.rtt_config = c.incarnation.rtt_config ∧
          fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok x.incarnation.rtt ∧
          AckRttObservation iR iM eR eM x seg.stamps ack c'.incarnation.rtt valid ∧
          x.now = c.now ∧ x.incarnation.karn = c.incarnation.karn ∧
          x.incarnation.agreed = c.incarnation.agreed ∧
          x.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset) := by
  obtain ⟨step, c', r, ⟨run, -⟩, haa, -, syn, -⟩ := accept_ack_stage_core iR iM eR eM lwB lwE c seg
    sack sack_len ack hir hstate hcms hsend_buf flightWf hsacked hiss_lo hiss_hi huna_ge _huna_le_max hmax_lim
    huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  refine ⟨step, c', run, fun synEdge adv => ?_⟩
  rw [after_ack_rtt iR iM eR eM r haa]
  exact syn synEdge adv

#print axioms accept_ack_syn_observation_spec

/-- **The Karn marker after an advancing ACK through `accept_ack`, in any synchronized
state** (RFC 6298 section 3, Karn's algorithm: the timed segment's sample is taken or the
marker cleared once the ACK covers it): `AckAdvancingKarn`, the marker's sequence number and
send time kept, and a marker active after the ACK active before, not covered by it
(SEG.ACK < its end), with Timestamps off. Unlike the RTT observation this needs no
acknowledged SYN, so it holds for the ACK of our SYN as well. -/
theorem accept_ack_advancing_karn_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : PlanningFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    {step : arrive.Step} {c' : conn.Conn B E}
    (hrun : arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c'))
    (advancing : c.send.una.val < ack.val) :
    AckAdvancingKarn c c' ack := by
  obtain ⟨step0, c0, r, ⟨run, -⟩, haa, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -,
      -, -, -, -,
      -,
      -, -, -, karn, -⟩ :=
      accept_ack_stage_core iR iM eR eM lwB lwE c seg
    sack sack_len ack hir hstate hcms hsend_buf flightWf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
    huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  rw [hrun] at run
  have hc0 : c' = c0 := (Prod.mk.inj (TcpLayerArrive.ok_inj run)).2
  rw [← hc0] at haa
  have e := (after_ack_sender_frame iR iM eR eM r haa).1
  obtain ⟨kseq, ksent, kact⟩ := karn advancing
  refine ⟨?_, ?_, fun hact => kact ?_⟩
  · show c'.incarnation.karn.seq = _
    rw [e]; exact kseq
  · show c'.incarnation.karn.sent_at = _
    rw [e]; exact ksent
  · change c'.incarnation.karn.active = true at hact
    rw [e] at hact
    exact hact

#print axioms accept_ack_advancing_karn_spec

/-- **The RTT state after the ACK of our SYN, through `arrive_ack_with`**: as
`accept_ack_syn_observation_spec`, after `ack_of_syn`, which writes only ssthresh, the send window and
the cold mask. -/
theorem arrive_ack_with_syn_observation_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (inRange : TcpEffect.AckInside c ack)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : PlanningFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      (c.incarnation.send.una = c.incarnation.send.iss → c.send.una.val < ack.val →
        ∃ (x : conn.Conn B E) (valid : (RttProofs.config x.incarnation.rtt_config).Valid),
          x.incarnation.rtt_config = c.incarnation.rtt_config ∧
          fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok x.incarnation.rtt ∧
          AckRttObservation iR iM eR eM x seg.stamps ack c'.incarnation.rtt valid ∧
          x.now = c.now ∧ x.incarnation.karn = c.incarnation.karn ∧
          x.incarnation.agreed = c.incarnation.agreed ∧
          x.incarnation.send_cold.ts_offset = c.incarnation.send_cold.ts_offset) := by
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have inside := inRange
  have hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    ⟨Nat.le_trans (TcpEffect.window_low_le_ackLow c) inRange.low, inRange.high⟩
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  obtain ⟨wrapper, initial⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack lifted inside notSynReceived
  by_cases synAck : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
  · obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
    obtain ⟨wnd, hwnd, -⟩ :=
      TcpEffect.offered_by_val iR iM eR eM c seg hsh
    obtain ⟨cm, -, -, hcms1, hrun⟩ := initial synAck wnd pos hpos hwnd
    set mw : U64 := if wnd > c.send.max_window then wnd else c.send.max_window with hmw
    have hmwv : mw.val = max c.send.max_window.val wnd.val :=
      TcpLayerTopCloseArriveAckOfSynSpec.max_if_val wnd c.send.max_window
    have hir1 : c.send.una.val - mw.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      have := hir.1; omega
    obtain ⟨step, c', hacc, syn⟩ :=
      accept_ack_syn_observation_spec iR iM eR eM lwB lwE
        { c with incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := { TcpEffect.ackOfSynSend c.send wnd pos ack with max_window := mw } }
        seg sack sack_len ack hir1 hstate hcms1 hsend_buf ⟨flightWf.bounds, flightWf.beforeSyn⟩ hsacked hiss_lo hiss_hi huna_ge
        huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
    exact ⟨step, c', hrun.trans hacc, syn⟩
  · obtain ⟨step, c', hacc, -⟩ :=
      accept_ack_syn_observation_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir hstate hcms
        hsend_buf flightWf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
        hvalid hbound hflight_usize
    exact ⟨step, c', (wrapper synAck).trans hacc, fun synEdge adv => absurd ⟨synEdge, adv⟩ synAck⟩

#print axioms arrive_ack_with_syn_observation_spec

/-- **The Karn marker after an advancing ACK through `arrive_ack_with`, in any synchronized
state, the ACK of our SYN included** (RFC 6298 section 3): `accept_ack_advancing_karn_spec`,
after `ack_of_syn` when the ACK first acknowledges our SYN, which writes only ssthresh, the send window
and the cold mask, not the Karn marker or the Agreed options. -/
theorem arrive_ack_with_advancing_karn_spec
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (inRange : TcpEffect.AckInside c ack)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (flightWf : PlanningFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (advancing : c.send.una.val < ack.val) :
    ∃ (step : arrive.Step) (c' : conn.Conn B E),
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c') ∧
      AckAdvancingKarn c c' ack := by
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have inside := inRange
  have hir : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    ⟨Nat.le_trans (TcpEffect.window_low_le_ackLow c) inRange.low, inRange.high⟩
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hstate with h | h | h | h | h | h <;> rw [h] <;> intro e <;> cases e
  obtain ⟨wrapper, initial⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack lifted inside notSynReceived
  by_cases synAck : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
  · obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
    obtain ⟨wnd, hwnd, -⟩ :=
      TcpEffect.offered_by_val iR iM eR eM c seg hsh
    obtain ⟨cm, -, -, hcms1, hrun⟩ := initial synAck wnd pos hpos hwnd
    set mw : U64 := if wnd > c.send.max_window then wnd else c.send.max_window with hmw
    have hmwv : mw.val = max c.send.max_window.val wnd.val :=
      TcpLayerTopCloseArriveAckOfSynSpec.max_if_val wnd c.send.max_window
    have hir1 : c.send.una.val - mw.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      have := hir.1; omega
    obtain ⟨step, c', hacc, -⟩ :=
      accept_ack_syn_observation_spec iR iM eR eM lwB lwE
        { c with incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := { TcpEffect.ackOfSynSend c.send wnd pos ack with max_window := mw } }
        seg sack sack_len ack hir1 hstate hcms1 hsend_buf ⟨flightWf.bounds, flightWf.beforeSyn⟩ hsacked hiss_lo hiss_hi huna_ge
        huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
    exact ⟨step, c', hrun.trans hacc,
      accept_ack_advancing_karn_spec iR iM eR eM lwB lwE
        { c with incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := { TcpEffect.ackOfSynSend c.send wnd pos ack with max_window := mw } }
        seg sack sack_len ack hir1 hstate hcms1 hsend_buf ⟨flightWf.bounds, flightWf.beforeSyn⟩ hsacked hiss_lo hiss_hi huna_ge
        huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize hacc advancing⟩
  · obtain ⟨step, c', hacc, -⟩ :=
      accept_ack_syn_observation_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir hstate hcms
        hsend_buf flightWf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
        hvalid hbound hflight_usize
    exact ⟨step, c', (wrapper synAck).trans hacc,
      accept_ack_advancing_karn_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir hstate hcms
        hsend_buf flightWf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf
        hvalid hbound hflight_usize hacc advancing⟩

#print axioms arrive_ack_with_advancing_karn_spec

end SyncAck

end TcpLayerTopCloseArriveAckSyncSpec
