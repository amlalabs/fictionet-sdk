import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AdvancingAckUrgentSync
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Send.SendDataIwKept
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog
open TcpLayerTopDataGeneralGoAckObs (ReactEntry cwndOnly_proj proto_procInc CwndOnly)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGo (tailEcn tailOwes IdleView aogw_go_tail)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects ChecksPass)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoReplies

section Urgent

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## `urgent_sync` with our FIN in flight -/

/-- **`urgent_sync` of the processed CLOSING or LAST-ACK row**, our FIN queued
or sent and not acknowledged (RFC 9293 section 3.7.5: the urgent pointer
stays until the ACK reaches it). The old log's acknowledged stream offset is
SND.UNA - ISS - 1 once our SYN is acknowledged
(`TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin`,
`ackedStreamOffset_eq_of_finSent`) and 0 while SND.UNA = ISS
(`TcpLayerTopDataSend.ackedStreamOffset_zero_of_synAcked_false`). An advancing
ACK clears the urgent flag exactly when it reaches SND.UP (`AdvanceUnaTimers`,
through `TcpLayerTopDataGeneralGoAdvRow.advancing_ack_urgent_sync_of_offset`,
the ACK of our SYN included: the log with the receive appended has it
acknowledged, `close_go_snd_sync_syn`); an ACK that acknowledges nothing new
keeps SND.UP, its flag and the acknowledged offset. -/
theorem close_go_urgent_sync (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {net : Network}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened staleOffer handedOff (cookie := inc.own.any Ev.isRebuilt))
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
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0))
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val) :
    Fld.urgent_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have k := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst
    hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  -- the old log's acknowledged stream offset
  have hold_off : ackedStreamOffset inc.agreed inc.proto = c.send.una.val - (c.send.iss.val + 1) := by
    by_cases hiu : c.send.iss.val < c.send.una.val
    · have hts : textStart c = c.send.una.val := by unfold textStart; omega
      cases hf : c.send.fin with
      | Sent at' =>
        obtain ⟨hua, hmx⟩ := hfin_flight at' hf
        exact TcpLayerTopDataSend.ackedStreamOffset_eq_of_finSent lwB lwE htr hm hft hf hiu hua ((hfinpos at' hf).1 hua)
          hmx env.flight_le
      | None =>
        have h := TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin lwB lwE htr hm.butKarn hft (Or.inl hf)
          env.iss_le_una env.una_le_max env.flight_le (by rw [hf] at hsmb; simpa using hsmb)
        rwa [hts] at h
      | Queued =>
        have h := TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin lwB lwE htr hm.butKarn hft (Or.inr hf)
          env.iss_le_una env.una_le_max env.flight_le (by rw [hf] at hsmb; simpa using hsmb)
        rwa [hts] at h
    · have hsa0 : (sndState inc.agreed inc.proto).synAcked = false := by
        obtain ⟨-, -, -, hsa', -⟩ := hm.snd_sync hft hiss_max
        rw [hsa']
        exact decide_eq_false hiu
      have h0 := TcpLayerTopDataSend.ackedStreamOffset_zero_of_synAcked_false (entries inc.log)
        htr.1 htr.events_ok hsa0
      change ackedStreamOffset inc.agreed inc.proto = 0 at h0
      rw [h0]
      omega
  obtain ⟨hsend, -⟩ := TcpLayerTopCloseArriveClosingGoFields.close_go_send_any lwB lwE env hst hrfin
    hseg hrst hsyn hack hverd hgo hrun
  -- SND.UNA and the SYN latch of the log with the receive appended
  have hes0 : ∀ e ∈ ([] : List (Entry Msg)), ReactEntry e := fun _ h => by cases h
  have hsnd1 : Fld.snd_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc [Entry.received x m]) := by
    by_cases hiu : c.send.iss.val < c.send.una.val
    · exact TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync (es := []) lwB lwE env hm hst
        hrfin (Or.inl hiu) hshift hseg hrst hsyn hack hverd hxa hact hgo hrun hes0
    · have hui : c.send.una = c.send.iss :=
        UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
      by_cases hadv' : c.send.una.val < c'.send.una.val
      · exact TcpLayerTopCloseArriveClosingGoMatch.go_snd_sync_syn lwB lwE env hm hft
          hui hiss_max hshift hseg hsyn hack hxa hact hgo hsend hes0 hadv'
      · exact TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync (es := []) lwB lwE env hm hst
          hrfin (Or.inr (UScalar.eq_of_val_eq (by have := k.una_ge; omega)))
          hshift hseg hrst hsyn hack hverd hxa hact hgo hrun hes0
  have hsnew := hsnd1 hft' (by
    have := congrArg UScalar.val k.iss
    have := congrArg UScalar.val k.max
    have := k.una_ge
    have := env.una_le_max
    omega)
  have hproto1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
    rw [proto_procInc inc x m []]; exact List.append_nil _
  have hnew := hsnew.2.1
  have hsaNew := hsnew.2.2.2.1
  rw [hproto1] at hnew hsaNew
  change (sndState inc.agreed (inc.proto ++ [.received x])).una = _ at hnew
  change (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = _ at hsaNew
  -- the ACK stage
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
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
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    hrangeInside.window_range
  have inRangeFacts := hin2 hrangeInside
  have a_una := inRangeFacts.una_after
  have a_urg := inRangeFacts.urgent_send_kept
  have a_fa := inRangeFacts.fin_transition
  obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_non, -, -, -, r_adv, r_fa⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _ lwB lwE c sg sack
      sack_len ack hlift hrangeInside env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun3
  obtain ⟨-, hc3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  subst c3
  -- the final row's urgent pointer and flag are the ACK stage's
  have hcold' : c'.send_cold = c2.send_cold := by rw [hshape]
  have hcold : c2.send_cold = r.send_cold := by
    obtain ⟨hF, -, hT2⟩ := r_fa
    cases hfa : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false)
    · rw [(hF hfa).2]
    · rcases hst with h | h | h
      · exfalso
        cases hcf : c.send.fin with
        | Sent at' =>
          exact TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_not_sent hm h hrfin at' hcf
        | _ => rw [hcf] at hfa; cases hfa
      · obtain ⟨-, tm, htm, -⟩ := hT2 hfa h
        rw [htm]
      · obtain ⟨hdrop, -⟩ := (a_fa.2 hfa).2.2.1 h
        cases hdrop
  have k_urg : c'.send_cold.urgent = c.send_cold.urgent := by rw [hcold']; exact a_urg
  have hune : c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) := by
    rw [hsend]; exact a_una
  by_cases hadv : c.send.una.val < ack.val
  · have hua : c'.send.una = ack := by rw [hune]; simp [hadv]
    rw [hua] at hnew
    have k_uact : c'.send_cold.urgent_active =
        (if c.send_cold.urgent_active && (ack >= c.send_cold.urgent) then false
         else c.send_cold.urgent_active) := by
      rw [hcold', hcold]
      exact (r_adv hadv).1.2.2.2.2.2
    have hsa : c.send.iss.val < c.send.una.val ∨
        (c.send.una = c.send.iss ∧
          (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true) := by
      by_cases hiu : c.send.iss.val < c.send.una.val
      · exact Or.inl hiu
      · refine Or.inr ⟨UScalar.eq_of_val_eq (by have := env.iss_le_una; omega), ?_⟩
        rw [hsaNew, k.iss, hua]
        exact decide_eq_true (by have := env.iss_le_una; omega)
    exact TcpLayerTopDataGeneralGoAdvRow.advancing_ack_urgent_sync_of_offset hm hft hold_off
      env.una_le_max env.flight_le hsa hadv hrange.2 hnew hes k.iss k_urg k_uact
  · have hua : c'.send.una = c.send.una := by rw [hune]; simp [hadv]
    have k_uact : c'.send_cold.urgent_active = c.send_cold.urgent_active := by
      rw [hcold', hcold]
      exact (r_non hadv).2.2.1.2
    rw [hua, ← env.snd_una] at hnew
    have hlt : lt32 (sndState inc.agreed inc.proto).una (sndState inc.agreed inc.proto).una =
        false := by
      rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
      unfold TcpProtoSpec.Before.lt32
      simp [UInt32.sub_self]
    have hrx := TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_received inc.agreed
      inc.proto x
    simp only [hnew, hlt, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hrx
    have hws := cwndOnly_proj hes
    have hcw : ackedStreamOffset inc.agreed (inc.proto ++ [.received x] ++ proj es) =
        ackedStreamOffset inc.agreed (inc.proto ++ [.received x]) :=
      TcpLayerTopDataGeneralGoAdvRow.cwnd_list (fun p => ackedStreamOffset inc.agreed p)
        (fun p t => TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_cwndReduced
          inc.agreed p t) _ _ hws
    have hnew_off : ackedStreamOffset (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto = ackedStreamOffset inc.agreed inc.proto := by
      rw [proto_procInc]
      change ackedStreamOffset inc.agreed _ = _
      rw [hcw, hrx]
    have hurgE : urgentEndOffset (entries (procInc inc (Entry.received x m :: es)).log) =
        urgentEndOffset (entries inc.log) := by
      rw [procInc_entries]
      rw [show entries inc.log ++ Entry.received x m :: es =
          entries inc.log ++ [Entry.received x m] ++ es by simp]
      rw [TcpLayerTopDataGeneralGoAdvRow.urgentEndOffset_react _ es hes,
        TcpLayerTopDataArriveRfcCore.urgentEndOffset_snoc_rx]
    have hold := hm.urgent_sync hft
    dsimp only [Fld.holds]
    intro _
    rw [hurgE, k_urg, k_uact, hnew_off, k.iss]
    exact hold

#print axioms close_go_urgent_sync

end Urgent
end TcpLayerTopCloseArriveClosingGoReplies
