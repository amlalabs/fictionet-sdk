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
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Timestamps
import TcpLayer.Lemmas.Handshake.SynRecv.Due.ArriveSynRecvDueSentCs
import TcpLayer.Lemmas.Handshake.SynRecv.Due.SettleListenEquiv
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Observers.SynRecvEstablishedFalse
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.Arrive.RecordsPreservedArriveOfLeaves
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Due.R2
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Unsent.R2
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.FinishSynSentDueClosedPlus
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape

/-! # Route 10: the R2 return of a passive SYN-RECEIVED row to LISTEN, carried

A sent passive `SYN-RECEIVED` row (not reopened from TIME-WAIT) whose wake is due, not
idle-closed, retransmission timer due and R2 hit: the tick returns the row to LISTEN
(`synRecv_due_r2_after`). The arrival on the ticked host goes to that listener:

* a reset owed and no `<RST>`: `arrive_transport_decoded_plus` on the post-tick host, lifted
  back with `arriveOblPlus_of_open_tick_owed_pos`;
* otherwise the listener takes the segment
  (`TcpLayerTopRowsInvPlusArriveSynRecvUnsentR2.listen_room_or_rst_taken_plus`) and
  `arriveOblPlus_of_open_tick_taken` lifts it back.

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
open TcpLayerTopRowsInvPlusArrive (arrive_listen_syn_usable_plus arrive_transport_decoded_plus)
open TcpLayerTopRowsInvPlusArriveSynRecvDueR2 (synRecv_due_r2_after synRecv_due_r2_closed)
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveSynRecvDueR2Listen

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem slot_row_eq {s : Tcp M Bf Rn Rw Ow} {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

/-- **Route 10 (R2, passive return to LISTEN), carried.** -/
theorem synRecv_due_r2_listen_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key s l h)
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s'')) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) =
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
        ¬ (row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∧
        row.opened = conn.Opened.Passive) →
      ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast hsy hign
    hfind hslot hsr ⟨⟨hsent, hwake⟩, hnoIdle, hret, hr2, hnotSaved, _⟩
  obtain ⟨sg, wireSeg, ce, cs0, s0, after, current, closed, events, hsg, hign_sg, ceRead,
    hrec_raw, hseg_hdr, hcontrol, hnow_le, heff_clk, hs0_clk_eq, hs0_owed, hs0_owed_len, s0Rows,
    steppedReads, hfind_s0, hslot_s0, htick, hframe, hslot_after, hafter_clk, hPlus_after, hAt,
    hOT, hpublic, outcome, branch⟩ :=
    synRecv_due_r2_after H haddr hnet hbytes hdec hunicast hsy hign hfind hslot hsr hsent hwake
      hnoIdle hret hr2
  cases outcome with
  | closed _ hst =>
    exact synRecv_due_r2_closed H prepareTotal haddr hnet hbytes hdec hunicast hsy hign hsr hsg
      hign_sg ceRead hcontrol hnow_le heff_clk hs0_clk_eq hs0_owed hs0_owed_len s0Rows hfind_s0
      hslot_s0 htick hframe hslot_after hafter_clk hPlus_after hAt hOT hpublic
      (.closed _ hst) hst
  | timeWait _ htw _ _ _ _ _ _ _ =>
    rcases branch with hcl | ⟨_, hsv⟩ | ⟨hls, _⟩
    · rw [hcl] at htw; cases htw
    · exact absurd hsv hnotSaved
    · rw [hls] at htw; cases htw
  | synRecv _ hst _ _ _ _ _ =>
    rcases branch with hcl | ⟨htw, _⟩ | ⟨hls, _⟩
    · rw [hcl] at hst; cases hst
    · rw [htw] at hst; cases hst
    · rw [hls] at hst; cases hst
  | listen _ hlis hnowEq hwakeFar hport hbound hpassive hnotTwRow =>
    have prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now := fun pos =>
      TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem now H.toRel pos
        (prepareTotal now H)
    have hs0_clk : Tcp.step_clock mem s0 (effNow s now) = ok (effNow s now, s0) :=
      TcpLayerStepClock.step_clock_at_clock mem hs0_clk_eq
    obtain ⟨cs1, _, rowsPlus1, hNb1, _⟩ := hPlus_after.witness
    have hRel_after := hPlus_after.toRel
    have hfind_after := find_for_after_return_listen steppedReads s0Rows rowsPlus1.1 hframe
      hslot_s0 hsr hpassive hnotTwRow hslot_after hlis hport hbound hfind_s0
    have sameRow : ∀ slot' row', Tcp.find_for mem after net decoded.fields.source_port
        decoded.fields.destination_port = ok (some slot') → SlotSome mem after slot' row' →
        row'.state = .Listen := by
      intro slot' row' found occupied
      rw [hfind_after] at found
      obtain rfl := Option.some.inj (ok_inj found)
      obtain rfl := slot_row_eq occupied hslot_after
      exact hlis
    have hnotEst : current.state ≠ .Established := by rw [hlis]; exact conn.State.noConfusion
    have hneCl : current.state ≠ .Closed := by rw [hlis]; exact conn.State.noConfusion
    have hnotWake : ¬ (current.timers.wake.val ≤ (effNow s now).val ∧
        current.timers.wake.val < seq.FAR.val) := by
      intro due; rw [hwakeFar] at due; exact Nat.lt_irrefl _ due.2
    have hnotFar : ¬ (effNow s now = seq.FAR ∧ current.incarnation.tw_at_far = true) := by
      intro far
      have quiet : current.incarnation.tw_at_far = false := (hNb1.time_wait_only slot current
        hslot_after (by rw [hlis]; exact conn.State.noConfusion)).2
      have atFar := far.2
      rw [quiet] at atFar
      cases atFar
    by_cases hposRst : 0 < s.owed_len.val ∧ ((sg.flags &&& arrive.RST) != 0#u8) = false
    · have hobl : ArriveOblPlus mem laws config key after (l ++ events) h (effNow s now)
          (.Upward (.Transport proto dg)) :=
        arrive_transport_decoded_plus (effNow s now) proto dg src dst net bytes decoded hPlus_after
          haddr hnet hbytes hdec hunicast
          (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
            (effNow s now) hPlus_after.toRel pos (prepareTotal (effNow s now) hPlus_after))
          (fun slot' row' occupied listens _ r0 w0 =>
            TcpLayerTopHandshakeArriveListenSyn.listener_timestamp_of_row_readback slot' row'
              occupied listens r0 w0 (fun _ hm => hm.settings_reads.1))
          (fun sy' slot' row' syns' adm' found occupied listens rst ack syn usable =>
            arrive_listen_syn_usable_plus (effNow s now) proto dg src dst net bytes decoded sy'
              slot' row' hPlus_after haddr hnet hbytes hdec hunicast syns' adm' found occupied
              listens rst ack syn usable)
          (fun _ slot' row' _ _ found occupied st => absurd
            ((sameRow slot' row' found occupied).symm.trans st) conn.State.noConfusion)
          (fun _ slot' row' _ _ found occupied st => absurd
            ((sameRow slot' row' found occupied).symm.trans st) conn.State.noConfusion)
          (fun _ slot' row' _ _ found occupied st => by
            rw [sameRow slot' row' found occupied] at st; simp [IsOpenDataState] at st)
          (fun _ slot' row' _ _ found occupied st => by
            rw [sameRow slot' row' found occupied] at st; simp [IsClosingState] at st)
      exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_owed_pos hposRst.1
        prepare (hcontrol hposRst.2) hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec
        hsg hsy ceRead hign_sg hrec_raw hseg_hdr hfind_s0 htick hfind_after hslot_after
        hnotEst hneCl hnotWake hnotFar hnowEq hPlus_after hAt hOT hpublic hobl
    · obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
      obtain ⟨sg', hsg', _, _, hsg_fl, _, _, _, _⟩ :=
        TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
      rw [hsg] at hsg'
      obtain rfl := ok_inj hsg'
      have rstBit : (Flags.ofNat decoded.fields.flags.val).rst =
          ((sg.flags &&& arrive.RST) != 0#u8) := by
        have test := TcpLayerArrive.has_rst sg.flags
        rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test
        rw [← hsg_fl]
        exact (ok_inj test).symm
      have roomOrRst : after.owed_len.val < ((owedLaw laws).view after.owed).length ∨
          (Flags.ofNat decoded.fields.flags.val).rst = true := by
        by_cases hpos : 0 < s.owed_len.val
        · right
          rw [rstBit]
          cases h0 : ((sg.flags &&& arrive.RST) != 0#u8)
          · exact absurd ⟨hpos, h0⟩ hposRst
          · rfl
        · left
          have hlen : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
          have positive := hRel_after.clock_inv.owed_cap_pos
          rw [hlen]; omega
      obtain ⟨final, es, arrived, plus, atTime, onTime⟩ :=
        TcpLayerTopRowsInvPlusArriveSynRecvUnsentR2.listen_room_or_rst_taken_plus (effNow s now)
          proto dg src dst net bytes decoded sy slot current hPlus_after haddr hnet hbytes hdec
          hunicast hsy hign hfind_after hslot_after hlis roomOrRst
      exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_taken hs0_clk
        hafter_clk heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw
        hseg_hdr hfind_s0 htick hfind_after hslot_after hnotEst hneCl hnotWake hnotFar
        hnowEq hPlus_after hAt hOT hpublic ⟨final, es, arrived, plus, atTime, onTime⟩

end TcpLayerTopRowsInvPlusArriveSynRecvDueR2Listen
