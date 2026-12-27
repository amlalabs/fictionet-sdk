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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoLogFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGoAckObs (ReactEntry cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopFrame (Fld)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoMatch

section AckDeadline

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`ProcRowOk.ack_deadline_armed` of the processed CLOSING or LAST-ACK row**
for the arrival alone (`TcpLayerTopDataGeneralGoAdvRow.ack_armed_react` adds
the reaction). The arrival owes no acknowledgment (`needsAck_after_fin`); an
older segment keeps its cover: an ACK owed stays owed, the deferred bit and the
delayed-ACK timer stay as they were while the row stays in CLOSING or LAST-ACK
(`arrive_ack_with_stage_detail_spec`). Entering TIME-WAIT stops the delayed-ACK
timer, so there `hcover` says a segment covered only by it has its ACK owed. Any segment the ACK
check takes: an acceptable one, or one with the zero-window allowance, with or without a FIN. -/
theorem close_go_ack_armed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l0 l' : List (CallsEv Msg)} {nm nm0 : Nat} {clock clock' : Nat}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hsub : ∀ e ∈ l0, e ∈ l') (hclk : clock ≤ clock')
    (hold : AckArmed c inc.agreed inc.proto l0 nm0 clock)
    (hcover : c'.state = .TimeWait → ∀ idx rx, inc.proto[idx]? = some (.received rx) →
      TcpProtoSpec.needsAck inc.agreed (inc.proto.take idx) rx = true →
      (∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
        TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx tx = false) →
      c.ack_owed = true) :
    AckArmed c' inc.agreed (inc.proto ++ [.received x]) l' nm0 clock' := by
  have k := close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨-, hst2, -, -, -, -, -, -, -, -, -, -, -, -, -, htm, -, -, -, -, -, -, hdef, howed,
    -, -, hao_owes, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  obtain ⟨hsend, hstate, -⟩ :=
    TcpLayerTopCloseArriveClosingGoFields.close_go_send_any lwB lwE env hst hrfin hseg hrst hsyn
      hack hverd hgo hrun
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have hdef2 := (hin2 hrangeInside).deferred_mask
  -- The ACK stage keeps the ACK owed, and the delayed-ACK timer unless it enters TIME-WAIT.
  have c2_owed := close_ack_stage_owed lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd hgo hrun
  have hdef' : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hdef, hdef2]
    rcases hst2 with h | h | h | h <;> rw [h]
  obtain ⟨rs0, hrs0, -, hrfd, -⟩ := hm.rcv_sync hft hnss
  rw [env.rcv] at hrs0
  have hrseq := Option.some.inj hrs0
  subst hrseq
  have hfd : rs.finDone = true := hrfd.trans hrfin
  have hstates : c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.state ≠ .SynSent := by
    rcases k.state with h | h | h | h <;> rw [h] <;> exact ⟨by nofun, by nofun, by nofun⟩
  intro idx rx hidx hneed hnoack
  by_cases hlt : idx < inc.proto.length
  · rw [List.getElem?_append_left hlt] at hidx
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hneed hnoack
    have hnoack0 : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
        TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx tx = false := by
      intro j tx hj hjt
      have hj' : j < inc.proto.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_gt hge)] at hjt
        cases hjt
      apply hnoack j tx hj
      rw [List.getElem?_append_left hj']; exact hjt
    obtain ⟨-, -, -, hdisj⟩ := hold idx rx hidx hneed hnoack0
    refine ⟨hstates.1, hstates.2.1, hstates.2.2, ?_⟩
    rcases hdisj with ⟨ao, -⟩ | ⟨ao, dz, d⟩ | ⟨ne, lt⟩
    · exact Or.inl ⟨howed (c2_owed.1.trans ao), hao_owes (c2_owed.1.trans ao)⟩
    · exact Or.inr (Or.inl ⟨howed (c2_owed.1.trans ao), by rw [hdef']; exact dz,
        d.imp (TcpLayerTopDataKept.ackDeferredBelow_mono hsub) (fun h => Nat.le_trans h hclk)⟩)
    · by_cases htw : c'.state = .TimeWait
      · exact Or.inl ⟨howed (c2_owed.1.trans (hcover htw idx rx hidx hneed hnoack0)),
          hao_owes (c2_owed.1.trans (hcover htw idx rx hidx hneed hnoack0))⟩
      · -- off TIME-WAIT the receive tail keeps the delayed-ACK timer
        have hta : c'.timers.ack = c2.timers.ack := by
          rcases htm with ⟨-, h, -⟩ | ⟨htw2, -⟩
          · exact h
          · exact absurd (hstate.trans htw2) htw
        refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · rw [hta, c2_owed.2 htw]; exact ne
        · rw [hta, c2_owed.2 htw]; exact lt
  · exfalso
    have hge : inc.proto.length ≤ idx := Nat.le_of_not_gt hlt
    rw [List.getElem?_append_right hge] at hidx
    have h0 : idx - inc.proto.length = 0 := by
      by_contra hne
      rw [List.getElem?_eq_none (by simp; omega)] at hidx
      cases hidx
    rw [h0] at hidx
    simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at hidx
    subst hidx
    have hidx' : idx = inc.proto.length := by omega
    subst hidx'
    have htk : (inc.proto ++ [Event.received x]).take inc.proto.length = inc.proto := by simp
    rw [htk, needsAck_after_fin inc.agreed inc.proto x rs env.rcv hfd] at hneed
    cases hneed

#print axioms close_go_ack_armed

end AckDeadline
end TcpLayerTopCloseArriveClosingGoMatch
