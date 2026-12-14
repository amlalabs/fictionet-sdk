import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.InRange

/-! # The synchronized ACK keeps the SMSS

`accept_ack` on a synchronized row writes no SMSS (`congestion.mss`): the congestion
updates of an ACK (RFC 5681 section 3.1, RFC 6582 section 3.2) change cwnd, ssthresh and
the recovery state, never SMSS. Read off `accept_ack_sync_detail_spec` for the run given.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopCloseArriveCcSpec
set_option autoImplicit false

namespace TcpLayerTopCloseArriveAckSyncSpec

section SyncAck
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A synchronized `accept_ack` run keeps the SMSS. -/
theorem accept_ack_sync_mss_kept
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
    (run : arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack = ok (step, c')) :
    c'.congestion.mss = c.congestion.mss := by
  obtain ⟨_, final, run0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, mss⟩ :=
    accept_ack_sync_detail_spec iR iM eR eM lwB lwE c seg sack sack_len ack hir
      hstate hcms hsend_buf flightWf hsacked hiss_lo hiss_hi huna_ge huna_le_max hmax_lim
      huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
  obtain ⟨-, same⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (run.symm.trans run0))
  rw [same]
  exact mss

#print axioms accept_ack_sync_mss_kept

end SyncAck

end TcpLayerTopCloseArriveAckSyncSpec
