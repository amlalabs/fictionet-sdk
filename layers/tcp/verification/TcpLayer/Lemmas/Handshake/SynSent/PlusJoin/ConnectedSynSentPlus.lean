import RfcFormTcpReading
import RttProofs
import TcpProtoSpec.SendStream
import Pool
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynSent.Compose.ConnectedSynSentOfProcess
import TcpLayer.Lemmas.Handshake.SynSent.Due.ArriveSynSentDue
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.SynSentRemainderOfPlus
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.React.SynAckRttOff
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ConnectedSynSentOfRemainder
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SlotInvSeatSynIssUnsentSynSent
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SynSentDeferredRetryWaitingFields
import TcpLayer.Lemmas.Handshake.SynSent.Process.PathRoomOkOfPlus
import TcpLayer.Lemmas.Handshake.SynSent.Process.SynSentRemainderOf
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Receipts
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Progress.Wrap.HeldBackOfOwedPos
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.UnsentPlus

/-! # The connected `SYN-SENT` arrival over the carried relation

`synSentRemainder_plus` discharges the unsent slice of `SynSentRemainder` with
`arrive_synSent_unsent_plus`, and `connected_synSent_plus` joins it into the
connected `SYN-SENT` arrival. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerStepClock (effNow)
open TcpLayerTopRowsInvPlus
open TcpLayerArrive (ok_inj)
open TcpLayerTopHandshakeArriveBase (netOf)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSpecs (step_noop_event_with)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentPlusJoin

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

/-- **`SynSentRemainder` over the carried relation,** with the unsent slice discharged by
`arrive_synSent_unsent_plus`. -/
theorem synSentRemainder_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after l' h →
      0 < after.owed_len.val → (OwesPrepare (tcpTakes mem) after (effNow s now) ∨ HeldBack (tcpTakes mem) after (effNow s now)))
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      TcpLayerTopTimersTickRtoOk.TickDeferredDue)
    (tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInvPlus mem laws config key cookieKey deviceMtu s cs l →
      SlotSome mem s slot row → row.state = .SynSent →
      TcpLayerTopTimersTickRtoOk.TickRecordInputsCs deviceMtu laws config key cookieKey cs slot row (effNow s now))
    (pathRoom : TcpLayerTopHandshakeSynSentProcess.PathRoomOk mem laws config key cookieKey deviceMtu)
    (react : (TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk cookieKey deviceMtu))
    (text : (TcpLayerTopHandshakeSynSentProcess.SynAckTextArriveOk cookieKey deviceMtu)) :
    SynSentRemainder mem laws config key cookieKey deviceMtu s l h now :=
  TcpLayerTopHandshakeSynSentDuePlus.synSentRemainder_of_plus H prepare
    (fun proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
        syns admitted find selected state notSent v6ev =>
      (arrive_synSent_unsent_plus H prepare prepareAfter unheld proto dg src dst net bytes decoded
        sy slot row addresses network datagram decode unicast syns admitted find selected state
        notSent v6ev).toArriveObl)
    { tickInputs := tickInputs
      prepareAfter := prepareAfter
      processOwedPos := fun proto dg src dst net bytes decoded sy slot current _ Ha clock
          addresses network datagram decode unicast syns admitted find selected state _ sent quiet
          process =>
        TcpLayerTopHandshakeSynSentProcess.process_after_tick prepareAfter pathRoom
          crossingRowOk_of_records TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records
          react text proto dg src dst net bytes decoded sy slot current Ha clock addresses
          network datagram decode unicast syns admitted find selected state sent quiet process
      processTakenEmptyQueue := fun proto dg src dst net bytes decoded sy slot current empty Ha
          clock addresses network datagram decode unicast syns admitted find selected state
          currentNow sent quiet process =>
        TcpLayerTopHandshakeSynSentCompose.takenEmpty_of_process pathRoom crossingRowOk_of_records
          TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records react text proto dg src dst
          net bytes decoded sy slot current empty Ha clock addresses network datagram decode
          unicast syns admitted find selected state currentNow sent quiet process }
    (fun _ _ _ _ _ _ _ _ _ _ addresses network datagram decode unicast syns admitted find selected
        state sent quiet process _ =>
      TcpLayerTopHandshakeSynSentProcess.arrive_synSent_process H prepare pathRoom
        crossingRowOk_of_records TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records
        react text addresses network datagram decode unicast syns admitted find selected state sent
        quiet process)

/-- **The connected SYN-SENT arrival over the carried relation**
(`ConnectedHandshakeArrival ... .SynSent` unfolded), with both sent and unsent `SYN-SENT`
slices discharged unconditionally. -/
theorem connected_synSent_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      TcpLayerTopTimersTickRtoOk.TickDeferredDue)
    (tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInvPlus mem laws config key cookieKey deviceMtu s cs l →
      SlotSome mem s slot row → row.state = .SynSent →
      TcpLayerTopTimersTickRtoOk.TickRecordInputsCs deviceMtu laws config key cookieKey cs slot row (effNow s now))
    (pathRoom : TcpLayerTopHandshakeSynSentProcess.PathRoomOk mem laws config key cookieKey deviceMtu)
    (react : (TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk cookieKey deviceMtu))
    (text : (TcpLayerTopHandshakeSynSentProcess.SynAckTextArriveOk cookieKey deviceMtu)) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      TcpEffect.V6Device net deviceMtu →
      ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  have prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now) :=
    fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now H.toRel pos (prepareTotal now H)
  have prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after l' h →
      0 < after.owed_len.val → (OwesPrepare (tcpTakes mem) after (effNow s now) ∨ HeldBack (tcpTakes mem) after (effNow s now)) :=
    fun {after _} hPlus hpos =>
      TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
        (effNow s now) hPlus.toRel hpos (prepareTotal (effNow s now) hPlus)
  have stampsOff (slot : Usize) (row : conn.Conn Bf Rn)
      (selected : SlotSome mem s slot row) (state : row.state = .SynSent) :
      row.agreed.stamps = .Off := by
    obtain ⟨_, _, rows, _, _⟩ := H.witness
    have four : HasFourTuple row.state := by rw [state]; trivial
    obtain ⟨_, last, _, _⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows.rows selected four
    exact ((rows.reads selected last).syn_sent state).stamps_off
  exact connected_synSent_of_remainder_stamps H.toRel prepare
    (synSentRemainder_plus H prepare prepareAfter unheld tickInputs pathRoom react text)
    (fun slot row selected state _ => stampsOff slot row selected state)

end TcpLayerTopHandshakeSynSentPlusJoin

#print axioms TcpLayerTopHandshakeSynSentPlusJoin.synSentRemainder_plus
#print axioms TcpLayerTopHandshakeSynSentPlusJoin.connected_synSent_plus
