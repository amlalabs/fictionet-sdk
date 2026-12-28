import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveTextFinBoard
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinWait1FinUnackedOfGo
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RetransOriginSyncSame
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralGo (tailOwes aogw_go_tail)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects ChecksPass)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopDataProcText (ArriveTextOpenPost arrive_text_nofin_open_bytes_spec)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvGoTail

section Tail

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopCloseArriveTextSpec (OpenTailState) in
/-- **The recovery record across the receive tail of an open row** past the
ACK check: `RowRecovery.of_tail` with its state premises read from
`OpenTailState`. A row the tail leaves in TIME-WAIT was in TIME-WAIT
(`DeferredOriginRowInv.non_live_no_handoff`) or FIN-WAIT-2
(`DeferredOriginRowInv.fin_acked_no_handoff`); the FIN-WAIT-1-acked arm does
not follow the ACK check (`finWait1_fin_unacked_of_go`). -/
theorem rowRecovery_of_open_tail (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c c2 c5 c6 : conn.Conn B E} {a p rs}
    {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {inc : TcpProtoSpec.HostForm.Inc Msg}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hst5 : c5.state = c2.state) (hsend5 : c5.send = c2.send)
    (h : TcpLayerTopRowRecovery.RowRecovery c5 inc) (four : HasFourTuple c5.state)
    (open_ : OpenTailState c5 c6) (k : TcpLayerTopRowRecovery.TailKeep c5 c6)
    (timer : c6.timers.retransmit = c5.timers.retransmit ∨
      (c6.state = .TimeWait ∧ c6.timers.retransmit = seq.FAR))
    (fastGate : TcpLayerTopRowRecovery.FastGate c5 inc → TcpLayerTopRowRecovery.FastGate c6 inc)
    (resend : c6.incarnation.resend = c5.incarnation.resend)
    (settings : c6.settings.reports = c5.settings.reports := by rr_keep)
    (answered : TcpEffect.resendAnswered c6 = TcpEffect.resendAnswered c5 := by rr_keep)
    (iwRow : TcpLayerTopRowIwCount.IwCount c5 inc → TcpLayerTopRowIwCount.IwCount c6 inc := by iw_row)
    (ltRow : TcpLayerTopRowIwCount.LtCredit c5 inc → TcpLayerTopRowIwCount.LtCredit c6 inc := by lt_row) :
    TcpLayerTopRowRecovery.RowRecovery c6 inc := by
  have d := h.deferred_origin four
  have tw := openTail_timeWait_of open_ (finWait1_fin_unacked_of_go lwB lwE env hgo hst5 hsend5)
  have ns := openTail_new_state open_
  refine h.of_tail (fun _ => four) (fun hs => ?_) (fun c l t => ?_) (fun nl => ?_) (fun fw => ?_)
    k timer fastGate resend settings answered iwRow ltRow
  · rcases ns with e | e | e | e
    · exact e.symm.trans hs
    all_goals (rw [e] at hs; cases hs)
  · refine ⟨fun e => by rw [e] at four; exact four, fun e => by rw [e] at four; exact four,
      fun e => ?_⟩
    rcases ns with e' | e' | e' | e'
    · exact t (e'.trans e)
    · rcases open_ with e'' | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact t (e''.trans e)
      all_goals (rw [e] at h1; cases h1)
    · rcases open_ with e'' | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact t (e''.trans e)
      all_goals (rw [e] at h1; cases h1)
    · exact t e'
  · rcases nl with e | e | e
    · rcases ns with e' | e' | e' | e'
      · exact d.non_live_no_handoff (Or.inl (e'.symm.trans e))
      all_goals (rw [e'] at e; cases e)
    · rcases ns with e' | e' | e' | e'
      · exact d.non_live_no_handoff (Or.inr (Or.inl (e'.symm.trans e)))
      all_goals (rw [e'] at e; cases e)
    · rcases tw e with e' | f2
      · exact d.non_live_no_handoff (Or.inr (Or.inr (e'.symm.trans e)))
      · exact d.fin_acked_no_handoff f2
  · rcases ns with e' | e' | e' | e'
    · exact d.fin_acked_no_handoff (e'.symm.trans fw)
    all_goals (rw [e'] at fw; cases fw)

#print axioms rowRecovery_of_open_tail

end Tail
end TcpLayerTopHandshakeSynRecvGoTail
