import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakePhase3
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Timestamps
import TcpLayer.Lemmas.Handshake.SynRecv.Due.ArriveSynRecvDueSentCs
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Observers.SynRecvEstablishedFalse
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.Arrive.RecordsPreservedArriveOfLeaves
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ListenTick.Plus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Due.R2
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Unsent.R2
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.FinishSynSentDueClosedPlus
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Progress.Wrap.HeldBackOfOwedPos
import TcpLayer.Lemmas.Dispatch.FreeKept

/-! # Route 10: the R2 return of a passive SYN-RECEIVED row to LISTEN, carried

A sent passive `SYN-RECEIVED` row (not reopened from TIME-WAIT) whose wake is due, not
idle-closed, retransmission timer due and R2 hit: the tick returns the row to LISTEN
(`synRecv_due_r2_after`). The native receive keeps the selected slot, so that listener takes
the segment, beside any other listener on its port
(`TcpLayerTopRowsInvPlusArriveListenTick.listen_tick_plus`).

If the tick closed the row instead, `synRecv_due_r2_closed` finishes it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvDue
open TcpLayerTopHandshakeSynRecvDuePlus
open TcpLayerStepClock (effNow)
open TcpLayerTopTimersTickRtoShape (RtoR2Hit)
open TcpLayerTopRowsInvPlus
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopCloseArriveCommon
open TcpLayerTopRowsInvPlusArrive (arrive_listen_syn_usable_plus arrive_transport_decoded_over)
open TcpLayerTopRowsInvPlusArriveSynRecvDueR2 (synRecv_due_r2_after synRecv_due_r2_closed)
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecvDueR2Listen

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- A passive R2 arrival retains the return of the selected record in the
arrival's own events. If the tick closed the row instead, remember that write. -/
theorem synRecv_due_r2_listen_receipt {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s'')) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) =
          false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynReceived →
      ((row.send.iss.val < row.send.max.val ∧
          (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)) ∧
        ¬ ((row.user_timeout_at.val ≤ (effNow s now).val ∧
            row.user_timeout_at.val < seq.FAR.val) ∨
          TcpLayerTopTimersTickRow.idleUtAtFar row (effNow s now)) ∧
        (row.timers.retransmit.val ≤ (effNow s now).val ∧
          row.timers.retransmit.val < seq.FAR.val) ∧
        RtoR2Hit row (effNow s now) ∧
        TcpLayerReturnsToListen.returnsToListen row = true) →
      TcpEffect.V6Device net deviceMtu →
      FreeToTick mem s (TcpLayerStepClock.effNow s now) (.Upward (.Transport proto dg)) →
      TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
        (fun next log crossings => TcpTopInvPlus mem laws config key cookieKey deviceMtu next log crossings ∧
          TcpLayerTopJoin.RetiresWaits mem s next (log.drop l.length))
        s l h now (.Upward (.Transport proto dg)) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast hsy hign
    hfind hslot hsr ⟨⟨hsent, hwake⟩, hnoIdle, hret, hr2, _⟩ v6ev free
  obtain ⟨sg, wireSeg, ce, cs0, s0, after, current, closed, events, hsg, hign_sg, ceRead,
    hrec_raw, hseg_hdr, hcontrol, _, heff_clk, hs0_clk_eq, hs0_owed, hs0_owed_len, s0Rows,
    steppedReads, hfind_s0, hslot_s0, htick, hframe, hslot_after, hafter_clk, hPlus_after, hAt,
    hOT, hpublic, outcome, startRows, codec, branch⟩ :=
    synRecv_due_r2_after H haddr hnet hbytes hdec hunicast hsy hign hfind hslot hsr hsent hwake
      hnoIdle hret hr2
  have free := free.of_same_rows startRows codec.1 codec.2
  cases outcome with
  | closed current hst =>
    have priorSlot {j old} (other : j ≠ slot) (present : SlotSome mem s j old) : SlotSome mem after j old := by
      obtain ⟨n, counted, inside, read⟩ := present
      exact (hframe.slotSome_iff_of_ne other).mpr
        ⟨n, startRows.1.trans counted, inside, (startRows.2 j).trans read⟩
    exact TcpLayerTopArriveOver.ArriveOblOver.mono
      (fun _ _ _ related => ⟨related.1, related.2.after_closed_tick hslot_after hst (fun _ _ => priorSlot)⟩)
      (synRecv_due_r2_closed (v6ev := v6ev) H prepareTotal haddr hnet hbytes hdec hunicast hsy hign hsr hsg
        hign_sg ceRead hcontrol heff_clk hs0_clk_eq hs0_owed hs0_owed_len s0Rows hfind_s0
        hslot_s0 htick hframe hslot_after hafter_clk hPlus_after hAt hOT hpublic
        (.closed _ hst) hst)
  | synRecv _ hst _ _ _ _ _ =>
    rcases branch with hcl | ⟨hls, _⟩
    · rw [hcl] at hst; cases hst
    · rw [hls] at hst; cases hst
  | listen _ hlis _ _ hport hbound hpassive _ =>
    obtain closedHere | ⟨_, _, sameRecord, returned⟩ := branch
    · rw [hlis] at closedHere; cases closedHere
    have prepare : 0 < s.owed_len.val → OwesReply mem s now := fun pos =>
      TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem now H.toRel pos
        (prepareTotal now H)
    refine TcpLayerTopArriveOver.ArriveOblOver.mono (fun _ _ _ related => ?_)
      (TcpLayerTopRowsInvPlusArriveListenTick.listen_tick_plus (v6ev := v6ev) prepare haddr hnet hbytes hdec hsg
        hsy ceRead hign hign_sg hunicast hcontrol hs0_clk_eq
        (hframe.owed_len.trans hs0_owed_len) hfind_s0 htick
        (TcpLayerTopHandshakeSynRecvDue.listenerTakes_after_return_listen steppedReads s0Rows hframe
          hslot_s0 hsr hpassive hslot_after hlis hport hbound hfind_s0)
        hslot_after hlis hafter_clk heff_clk hPlus_after hAt hOT hpublic)

    obtain ⟨inv, _, _, _, _, _, keepsReturn, otherSlots⟩ := related
    exact ⟨inv, (TcpLayerTopJoin.ClearsWaits.of_slot_return hslot
      (fun j other => (otherSlots j other).trans ((hframe.other j other).trans (startRows.2 j)))
      (sameRecord ▸ keepsReturn _ returned)).toRetiresWaits⟩

/-- The arrival obligation of the passive R2 route. -/
theorem synRecv_due_r2_listen_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s'')) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) =
          false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynReceived →
      ((row.send.iss.val < row.send.max.val ∧
          (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)) ∧
        ¬ ((row.user_timeout_at.val ≤ (effNow s now).val ∧
            row.user_timeout_at.val < seq.FAR.val) ∨
          TcpLayerTopTimersTickRow.idleUtAtFar row (effNow s now)) ∧
        (row.timers.retransmit.val ≤ (effNow s now).val ∧
          row.timers.retransmit.val < seq.FAR.val) ∧
        RtoR2Hit row (effNow s now) ∧
        TcpLayerReturnsToListen.returnsToListen row = true) →
      TcpEffect.V6Device net deviceMtu →
      FreeToTick mem s (TcpLayerStepClock.effNow s now) (.Upward (.Transport proto dg)) →
      ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast hsy hign
    hfind hslot hsr due v6ev free
  exact TcpLayerTopArriveOver.ArriveOblOver.mono (fun _ _ _ related => related.1)
    (synRecv_due_r2_listen_receipt H prepareTotal proto dg src dst net bytes decoded sy slot row
      haddr hnet hbytes hdec hunicast hsy hign hfind hslot hsr due v6ev free)

end TcpLayerTopRowsInvPlusArriveSynRecvDueR2Listen
