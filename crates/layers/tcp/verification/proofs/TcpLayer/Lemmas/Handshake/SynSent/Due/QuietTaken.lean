import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRouteQuiet
import RfcFormTcpReading
import RttProofs
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Data.Arrive.Prep.TcpTopRelClockStepCore
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Recv
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Reclaim.NoPendingSnocNonClosed
import TcpLayer.Lemmas.Data.Take.Predicted
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Conn.Rst.Log
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.ConnRstStepRel
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Host.Specs.StepHostNonConnEvent
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst.Item
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynSent.ConnRstRow
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.SynSentDropStepRel
import TcpLayer.Lemmas.Handshake.SynSent.Due.SynSentSentControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ArriveSynSentQuietOfStampsOff
import TcpLayer.Lemmas.Handshake.SynSent.Recv
import TcpLayer.Lemmas.Handshake.SynSent.ResetStep
import TcpLayer.Lemmas.Handshake.SynSent.UnsentEcho
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Lemmas.Flow.WithFlows
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Lemmas.Close.Abort.Records.PathLimitGe32OfRoom
import TcpLayer.Lemmas.Frame.V6Device

/-! # A quiet `SYN-SENT` arrival as `TakenArriveObl`

`takenArrive_selected_of_general_step_unicast` takes a unicast arrival for the selected
row; `arrive_synSent_quiet_taken_of_stampsOff` and `arrive_synSent_quiet_taken` are the
`TakenArriveObl` versions of `TcpLayerTopHandshakeSynSentFolded.arrive_synSent_quiet`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralDefs (TcpObsEq tcpTopRel_of_obsEq)
open TcpLayerTopDataGeneralRx (rxRcvNxt rxRcvWnd)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec lifted)
open TcpLayerTopHandshakeArriveDispatch (take_eq_take_general_of_phase1 controlOnly_of_row_would_owe_reset)
open TcpLayerTopHandshakeSpecs (step_noop_event)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)
open TcpLayerTopTimersTickRelOut (TickFrame)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentDue

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

/-- `TakenArriveObl` counterpart of `TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast`
when `b = .Upward (.Transport proto dg)` is already known to be unicast. -/
theorem takenArrive_selected_of_general_step_unicast
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (target : TargetsRow mem s b at_ row hasFin)
    (route : TcpLayerArriveSynMtu.CeRoute mem s now b)
    (step : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective,
      let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      let t := r.clock l now
      let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)).localGroup) = false →
      syns_of dg = ok sy → TcpEffect.dgCe dg = ce →
      (if ce then base = s ∧ effective = now
       else TcpObsEq mem base (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
         effective = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock)) →
      TcpTopRel mem laws config key cookieKey deviceMtu base (l ++ prelude) h →
      r.clock (l ++ prelude) effective = t →
      TargetsRow mem base b at_ row hasFin →
      ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
        TcpTopRel mem laws config key cookieKey deviceMtu after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r (l ++ prelude) es t t) :
    TakenArriveObl mem laws config key cookieKey deviceMtu s l h now b := by
  have selected := target
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addr, network, datagram, decode,
    syns, _, _, _, _⟩ := selected
  obtain ⟨src', dst', net', bytes', _, marked, input, addr', network', datagram',
    _, readCe, inputBytes, inputLocal, broadcast, _, pairNet, below, clockOnly, _⟩ :=
      TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
  rw [addr] at addr'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addr')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [datagram] at datagram'
  obtain rfl := Result.ok_injective datagram'
  by_cases group : input.facts.broadcastDestination = true
  · obtain ⟨eff, clock, effVal, _, _⟩ := TcpLayerStepClock.step_clock_spec mem s now
    have hostTime : ∀ event ∈ toHostLog l, ∀ time, event.time = some time →
        time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      intro event member time recorded
      have before := rel.clock_inv.host_time_le event member time recorded
      rw [rel.clock_inv.clock_eq] at before
      exact Nat.le_trans before (Nat.le_max_right _ _)
    obtain ⟨seg, wire, _⟩ := TcpLayerCalls.decode_received_rfc_detailed net bytes (.Ok decoded) decode
    have received : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept seg) := by
      cases net <;> exact wire
    let arriving : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, seg⟩
    let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
    let event : HostEv Msg := .ignored t arriving
    have accepted : arriving.Accepted :=
      ⟨TcpLayerTopHandshakeArriveBase.netSwap (netOf net), pairNet _ _, by
        rw [inputBytes]; exact TcpLayerTopHandshakeArriveBase.received_swap _ _ _ received⟩
    obtain ⟨nextRel, timing, onTime⟩ := TcpLayerTopHandshakeHostSpecs.step_host_non_conn_event
      (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
      now eff event rel effVal hostTime
      (fun _ _ hc => by simp [event] at hc) rfl rfl
      (fun _ cs _ => HostForm.evOk_ignored_group (mmsS := (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsSAtOpen) cs (toHostLog l) t arriving inputLocal accepted group)
      (fun _ _ _ hc => by simp [event] at hc)
      (by simp [event, arriving, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, below])
      (by simp [event, CallsEv.above, HostEv.above, tookAbove, answer])
      (by simp [event, CallsEv.up, HostEv.up, ups, answer])
      (by simp [event, CallsEv.down, HostEv.down, downs, answer])
    exact ⟨{ s with clock := eff }, [.host event], clockOnly s now eff group clock,
      by simpa only [answer] using nextRel, timing, onTime⟩
  have unicast := broadcast.symm.trans (Bool.eq_false_iff.mpr group)
  have done : ∀ {i ce after es}, TcpEffect.dgCe dg = ce →
      Tcp.take_with_ce mem s net bytes sy ce now = ok (.Row i, after) →
      TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ es) (h ++ [.below (.Upward (.Transport proto dg))]) →
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) es →
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
      TakenArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
    intro i ce after es hce ht hrel hat htime
    have harr := TcpLayerArriveSynMtu.arrive_ready_of_ceRoute route addr network datagram syns hce ht
      unicast
    exact ⟨after, es, harr, hrel, hat, htime⟩
  cases marked
  case true =>
    have ce := readCe
    obtain ⟨i, after, es, take, post, atTime, onTime⟩ :=
      step proto dg src dst net bytes sy true s now rfl addr network datagram unicast syns ce
        ⟨rfl, rfl⟩ (by simpa only [↓reduceIte, List.append_nil] using rel)
        (by simp only [↓reduceIte, List.append_nil]) target
    exact done ce (by simpa only [TcpLayerTakeWithCe.take_with_ce_eq, ↓reduceIte] using take)
      (by simpa only [↓reduceIte, List.append_nil] using post) atTime
      (by simpa only [↓reduceIte, List.append_nil] using onTime)
  case false =>
    have ce := readCe
    obtain ⟨_, _, rows, notBefore, _⟩ := rel.witness
    obtain ⟨base, baseObs, fold⟩ := TcpLayerTopDataTakePredicted.take_route rows notBefore rel.host_queue
      net bytes sy now decoded decode
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let clockEvents : List (CallsEv Msg) := [.clockTick t]
    let effective := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
    obtain ⟨clockRel, clockAt, clockOnTime⟩ :=
      TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core now [] (by simp [tookBelow])
        (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
    have baseRel : TcpTopRel mem laws config key cookieKey deviceMtu base (l ++ clockEvents) h :=
      tcpTopRel_of_obsEq baseObs (by simpa only [List.append_nil, TcpLayerStepClock.stepped] using clockRel)
    have baseTarget : TargetsRow mem base (.Upward (.Transport proto dg)) at_ row hasFin := by
      have sameRows : (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s).rows = s.rows := by
        split <;> rfl
      have sameCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count base.rows =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by
        simpa only [sameRows] using baseObs.2.1
      have sameRow (j : Usize) : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row base.rows j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
        simpa only [sameRows] using baseObs.2.2 j
      obtain ⟨p, d, a, z, n, bs, decoded, sy', hb, haddr, hnet, hbytes,
        hdecode, hsyns, hign, hfind, hslot, hfin⟩ := target
      refine ⟨p, d, a, z, n, bs, decoded, sy', hb, haddr, hnet, hbytes,
        hdecode, hsyns, hign, ?_, ?_, hfin⟩
      · exact TcpLayerTopDataTake.find_for_congr mem s base n _ _ sameCount sameRow _ hfind
      · simpa only [SlotSome, sameCount, sameRow] using hslot
    have effectiveTime : effective.val = t := by
      change (TcpLayerStepClock.effNow s now).val = max (callTime now) (r.latest l)
      rw [TcpLayerStepClock.effNow_val, rel.clock_inv.clock_eq]
    have baseClock : r.clock (l ++ clockEvents) effective = t := by
      have latestClock : r.latest (l ++ clockEvents) = t :=
        TcpLayerTopDataKept.latest_snoc_at
          (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
      change max (callTime effective) (r.latest (l ++ clockEvents)) = t
      rw [latestClock]
      exact Nat.max_eq_right (effectiveTime ▸ TcpLayerStepClock.callTime_le effective)
    obtain ⟨i, after, es, take, post, atTime, onTime⟩ :=
      step proto dg src dst net bytes sy false base effective
        rfl addr network datagram unicast syns ce ⟨baseObs, rfl⟩ baseRel baseClock baseTarget
    obtain ⟨folded, takeFolded, obs⟩ := fold (.Row i) after take
    refine done (es := clockEvents ++ es) ce
      (by simpa only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte] using takeFolded)
      (by simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
        TcpLayerTopInv.TcpTopInv.with_flows (tcpTopRel_of_obsEq obs post) folded.flows) ?_ ?_
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact clockAt event inClock at' time
      · exact atTime event inStep at' time
    · intro recover
      simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
        onTime (clockOnTime recover)

/-- `TakenArriveObl` version of `TcpLayerTopHandshakeSynSentFolded.arrive_synSent_quiet_of_stampsOff`. -/
theorem arrive_synSent_quiet_taken_of_stampsOff
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool} {outcome : RxAction}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentQuietOutcome laws s ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row
        decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded) outcome)
    (stampsOff : row.agreed.stamps = .Off) :
    TakenArriveObl mem laws config key cookieKey deviceMtu s l h now b := by
  refine takenArrive_selected_of_general_step_unicast rel target
    (TcpLayerArriveSynMtu.ceRoute_of_hostQuiet rel target (by rw [state]; nofun) (by rw [state]; nofun) (by rw [state]; nofun) quiet) ?_
  intro proto dg src dst net bytes sy ce base effective r t prelude hb addresses netRead datagram
    unicast synsRead _ baseObservation baseRel clock selected
  obtain ⟨p, packet, source, destination, selectedNet, selectedBytes, decoded, selectedSyns,
    input, addr, network, data, decode, syns, ignore, find, slot, _⟩ := selected
  have sameDatagram : packet = dg := by
    have equal := input.symm.trans hb
    cases equal
    rfl
  subst packet
  rw [addresses] at addr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addr)
  rw [netRead] at network
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network)
  rw [datagram] at data
  obtain rfl := TcpLayerArrive.ok_inj data
  rw [synsRead] at syns
  obtain rfl := TcpLayerArrive.ok_inj syns
  have fourTuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨cs, reads, rows, notBefore, due⟩ := baseRel.witness
  obtain ⟨inc, last, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot fourTuple
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segment, _, ackBits, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  obtain ⟨spec, received, _, optionsRep, _, _, _, _, _, _, stampsEq, flagSpec, _, specAck, _, sourcePort, destPort⟩ :=
    decode_received_ok_spec_facts decode segment
  have guard : SynSentQuietOutcome laws s t row sg.flags sg.ack sg.stamps outcome := by
    rw [flags, ackBits, stampsEq]
    exact controls hb addresses netRead datagram decode
  have wireAck : spec.header.flags.ack = ((sg.flags &&& arrive.ACK) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.ACK))
  have wireRst : spec.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.RST))
  obtain ⟨destEq, sourceEq, networkMatch⟩ :=
    find_for_conn_ends mem base net _ _ at_ row find slot fourTuple
  have reverseNetwork : NetMatches net row.ends.network := by
    cases first : net <;> cases second : row.ends.network <;>
      rw [first, second] at networkMatch <;> unfold NetMatches at networkMatch ⊢ <;>
      first | exact False.elim networkMatch | exact ⟨networkMatch.2.symm, networkMatch.1.symm⟩
  obtain ⟨_, _, _, addrRead, matchedNet, _, _, families⟩ := dg_addresses_ok dg
  rw [addresses] at addrRead
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addrRead)
  rw [netRead] at matchedNet
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj matchedNet)
  have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src := by
    rcases families with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> rfl
  obtain ⟨remoteAddr, localAddr, pairNetwork⟩ :=
    pair_addrs_and_network_of_match families reverseNetwork
  have pair := matched.pair_eq fourTuple
  rw [pair] at remoteAddr localAddr pairNetwork
  let x : Rx :=
    { t := t
      bytes := tcpOcts bytes.val
      arrival := dgArrival dg net spec
      d :=
        { rcvNxt := rxRcvNxt row
          rcvWnd := rxRcvWnd row
          inWindow := spec.isSyn
          tsVal := none
          invalidate := false
          verdict := .outsideWindow
          action := outcome
          ceHonored := false
          queued := ((receiveState inc.agreed inc.proto).map (·.queued)).getD []
          rstEcho := if spec.header.flags.rst then (spec.tsValues.map (·.2)).head? else none } }
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have reading : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)) := by
    rw [hb, remoteAddr, localAddr]
    refine (below_transport_exact h proto dg addresses netRead datagram).trans ?_
    simp only [Rx.input, x, m, dgArrival, source]
  have ports : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧ m.localAddress = inc.pair.localSocket.address := by
    refine ⟨?_, ?_, localAddr.symm⟩
    · show spec.header.dstPort = inc.pair.localSocket.port
      rw [← pair, destPort, ← destEq]
      cases row.ends.network <;> rfl
    · show spec.header.srcPort = inc.pair.remoteSocket.port
      rw [← pair, sourcePort, ← sourceEq]
      cases row.ends.network <;> rfl
  obtain ⟨noIgnore, localAdmitted⟩ := syn_ignored_false_facts synsRead notIgnored flagSpec
  have heldPair := (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads rows inc.pair).mpr
    ⟨at_, row, slot, fourTuple, pair⟩
  have dispatch : Lookup.Dispatch (held cs (toHostLog (l ++ prelude))) inc.pair x.arrival (.tcb inc.pair) :=
    ⟨by
      unfold Lookup.discardsIngress discardsBroadcast
      refine Bool.or_eq_false_iff.mpr ⟨?_, noIgnore⟩
      show (dgArrival dg net spec).broadcastDestination = false
      unfold dgArrival
      cases net <;> exact unicast, rfl, heldPair⟩
  have bound := (rows.slot_wf at_ row slot).connected fourTuple
  have cycle := bound.iss_min
  have issUna := bound.iss_le_una
  have unaNext := bound.una_le_next
  have nextMax := bound.next_le_max
  have maxLimit := bound.max_lt_limit
  have flight := bound.send_room
  have cycleValue : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  rw [cycleValue] at cycle
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  have una := (rows.syn_una_iss_sync at_ row slot fourTuple).1 (Or.inl state)
  obtain ⟨ack, lift, value⟩ := ok_of_spec (lift_seq_spec row.send.una sg.ack unaLimit)
  rw [una] at value
  have maxBound := ((rows.pre_sync_clean at_ row slot).2.2 state).2.2.1
  have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
  have wireBound : sg.ack.val < 4294967296 := by have bound := sg.ack.hBounds; simpa using bound
  have badWire :
      (le32 (UInt32.ofNat sg.ack.val) (UInt32.ofNat row.send.iss.val) = true ∨
        lt32 (UInt32.ofNat (row.send.iss.val + 1)) (UInt32.ofNat sg.ack.val) = true) ↔
      ((ack <= row.send.iss) || (ack > row.send.max)) = true := by
    rw [← bad_ack_iff _ _ cycle wireBound, ← value, ← maxEq]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Iff.rfl
  have action : ActionOk (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x := by
    have phase := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
    have echoAccepted := TcpLayerTopHandshakeSynSentRecv.rstEchoAccepted_tcp (deviceMtu := deviceMtu) (config.receive_bytes (slotRecordId at_ row)) key
      inc.agreed inc.proto x
    have echoEq : TcpEffect.echoesUnsentAt row t sg.stamps =
        synSentUnsentEcho (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.proto x :=
      TcpLayerTopHandshakeSynSentUnsentEcho.echoesUnsentAt_eq_synSentUnsentEcho (x := x)
        reads rows slot list matched state sent optionsRep.ts segment
    have cfgCheck : (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).checkSynSentTsEcho = true := rfl
    unfold ActionOk
    rw [phase, echoAccepted, cfgCheck, ← echoEq]
    dsimp only [x, Rx.seg, dgArrival]
    obtain ⟨iss, _, next, _⟩ := matched.snd_sync fourTuple sent
    rw [iss, next, maxEq, specAck]
    cases outcome <;> simp only [SynSentQuietOutcome] at guard
    case dropSilent =>
      have drop : SynSentDropGuard row t sg.flags sg.ack sg.stamps := guard
      have synFalse (notRst : spec.header.flags.rst = false) : spec.header.flags.syn = false := by
        have nativeNotRst := wireRst.symm.trans notRst
        have noSyn := drop.1.resolve_right (fun rst => by rw [nativeNotRst] at rst; cases rst)
        rw [flagSpec]
        exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans (by
          rw [TcpLayerHas.has_eq, noSyn]))
      by_cases ackEnabled : spec.header.flags.ack = true
      · have check := drop.2 (wireAck.symm.trans ackEnabled) ack lift
        rw [← wireRst] at check
        cases rst : spec.header.flags.rst
        · rw [rst] at check
          obtain ⟨goodAck, goodEcho⟩ := Bool.or_eq_false_iff.mp check
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
            true_and, Option.getD_some, badWire, goodAck, goodEcho, synFalse rst]
        · rw [rst] at check
          rcases Bool.or_eq_true_iff.mp check with badAck | badEcho
          · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
              true_and, Option.getD_some, badWire, badAck]
          · by_cases badAck : ((ack <= row.send.iss) || (ack > row.send.max)) = true
            · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
                true_and, Option.getD_some, badWire, badAck]
            · have goodAck := Bool.eq_false_iff.mpr badAck
              simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
                true_and, Option.getD_some, badWire, goodAck, badEcho]
      · have ackOff := Bool.eq_false_iff.mpr ackEnabled
        cases rst : spec.header.flags.rst
        · simp [ackOff, synFalse rst]
        · simp [ackOff]
    case reset =>
      have reset : SynSentResetGuard row t sg.flags sg.ack sg.stamps := guard
      have good := reset.2.2 ack lift
      obtain ⟨goodAck, goodEcho⟩ := Bool.or_eq_false_iff.mp good
      have ackEnabled := wireAck.trans reset.1
      have rstEnabled := wireRst.trans reset.2.1
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
        true_and, Option.getD_some, badWire, goodAck, goodEcho, rstEnabled]
    case replyRst =>
      have reply : SynSentReplyResetGuard row t sg.flags sg.ack sg.stamps := guard.1
      have bad := reply.2.2 ack lift
      have ackEnabled := wireAck.trans reply.1
      have rstDisabled := wireRst.trans reply.2.1
      rcases Bool.or_eq_true_iff.mp bad with badAck | badEcho
      · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
          true_and, Option.getD_some, badWire, badAck, rstDisabled]
      · by_cases badAck : ((ack <= row.send.iss) || (ack > row.send.max)) = true
        · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
            true_and, Option.getD_some, badWire, badAck, rstDisabled]
        · have goodAck := Bool.eq_false_iff.mpr badAck
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ackEnabled,
            true_and, Option.getD_some, badWire, goodAck, badEcho, rstDisabled]
  have outside : x.d.inWindow = x.seg.isSyn := rfl
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by
    simp [ChallengeArrivalOk, x]
  have echo : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none := by
    dsimp only [x, Rx.seg, dgArrival]
    by_cases reset : spec.header.flags.rst = true
    · simpa only [reset, ↓reduceIte] using
        TcpLayerTopDataGeneralRxRecv.optionChoice_head (spec.tsValues.map (·.2))
    · simp only [reset, Bool.false_eq_true, ↓reduceIte]
  have returnRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    change false = true → _
    intro impossible
    cases impossible
  have receivedInput : ∀ n, HostForm.network inc.pair = some n → Received n x.bytes (.accept x.seg) := by
    intro n same
    rw [pairNetwork] at same
    cases same
    exact received
  have readAction : ∀ n, HostForm.network inc.pair = some n →
      if discardsSyn x.arrival || (x.seg.header.flags.syn && n.localGroup) then
        x.d.action = .dropSilent else ActionOk n (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x := by
    intro n found
    rw [pairNetwork] at found
    cases found
    have kept : discardsSyn x.arrival = false := noIgnore
    have unicast : (x.seg.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup) = false :=
      localAdmitted
    simp only [kept, unicast, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact action
  obtain ⟨nativeClock, _, nativeTime, _, _⟩ :=
    TcpLayerStepClock.step_clock_spec mem base effective
  have clockAtMax : nativeClock.val = max (callTime effective) base.clock.val :=
    nativeTime.trans (Nat.max_comm _ _)
  have nativeAt : nativeClock.val = t := by
    rw [clockAtMax, baseRel.clock_inv.clock_eq]
    exact clock
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
  have quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have dueTime : row.timers.wake.val ≤ nativeClock.val := due
    rw [nativeAt] at dueTime
    exact quiet ⟨dueTime, finite⟩
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerFindFor.find_for_same find rfl
  have notTimeWait : row.state ≠ .TimeWait := by
    rw [state]
    intro impossible
    cases impossible
  have far : ¬ (nativeClock = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, flag⟩
    have twFar : row.incarnation.tw_at_far = false := (notBefore.time_wait_only at_ row slot
          ⟨notTimeWait, Or.inl (fun waiting => conn.State.noConfusion (state.symm.trans waiting))⟩).2
    rw [twFar] at flag
    cases flag
  cases outcome <;> simp only [SynSentQuietOutcome] at guard
  case dropSilent =>
    have drop : SynSentDropGuard row nativeClock.val sg.flags sg.ack sg.stamps := by
      rw [nativeAt]; exact guard
    obtain ⟨rowsFinal, take, count, atRow, other⟩ :=
      TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_drop
        mem laws base net bytes sy ce effective decode segment notIgnored nativeFind slot state
        sent clockAtMax oldClock quietAtClock far unaLimit una drop
    have reports : (row.reports.pending || base.reports_owed) = base.reports_owed := by
      cases pending : base.reports_owed
      · rw [baseRel.host_queue.reports_owed_sound pending at_ row slot]; rfl
      · exact Bool.or_true _
    have advice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
      cases pending : base.advice_owed
      · rw [baseRel.host_queue.advice_owed_sound pending at_ row slot]; rfl
      · exact Bool.or_true _
    rw [reports, advice] at take
    let afterHost : Tcp M Bf Rn Rw Ow := { base with clock := nativeClock, rows := rowsFinal }
    obtain ⟨related, atTime, onTime⟩ :=
      TcpLayerTopHandshakeSynSentDropStep.synSent_drop_step_rel (s' := afterHost) (n' := nativeClock)
        baseRel reads rows notBefore due slot state sent list matched
        (x := x) (m := m) rfl receivedInput echo
        rfl rfl rfl rfl rfl readAction rfl outside
        clock.symm reading ports returnRoute dispatch challenge
        clockAtMax rfl rfl rfl rfl rfl rfl rfl rfl rfl count other atRow rfl oldClock
    rw [clock] at atTime onTime
    exact ⟨at_, afterHost, _, take, related, atTime, onTime⟩
  case reset =>
    have reset : SynSentResetGuard row t sg.flags sg.ack sg.stamps := guard
    obtain ⟨after, rows', resetNative, take, count, get, other⟩ :=
      TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_reset_ack
        mem laws base net bytes sy ce effective decode segment notIgnored nativeFind slot state
        clockAtMax oldClock quietAtClock far unaLimit una reset.1 reset.2.1
        (fun ack' lift' => by
          change (((ack' <= row.send.iss) || (ack' > row.send.max)) ||
            TcpEffect.echoesUnsentAt row nativeClock.val sg.stamps) = false
          rw [nativeAt]; exact reset.2.2 ack' lift')
    have advice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
      cases has : base.advice_owed
      · rw [baseRel.host_queue.advice_owed_sound has at_ row slot]
        rfl
      · exact Bool.or_true _
    rw [advice] at take
    let afterHost : Tcp M Bf Rn Rw Ow := { base with clock := nativeClock, rows := rows', reports_owed := true }
    obtain ⟨related, atTime, onTime⟩ :=
      TcpLayerTopHandshakeSynSentResetStep.synSent_reset_step_rel (s' := afterHost)
        baseRel reads rows notBefore due slot state sent list matched resetNative
        (x := x) (m := m) rfl receivedInput echo
        rfl rfl rfl rfl rfl readAction rfl outside
        clock.symm reading ports returnRoute dispatch challenge clockAtMax
        rfl rfl rfl rfl rfl rfl rfl rfl rfl count other get (Nat.le_refl _)
    rw [clock] at related atTime onTime
    exact ⟨at_, afterHost, _, take, related, atTime, onTime⟩
  case replyRst =>
    obtain ⟨reply, originalRoom⟩ := guard
    have room : base.owed_len.val < ((owedLaw laws).view base.owed).length := by
      cases ce
      · have eq := baseObservation.1.1
        have owedEq : base.owed = s.owed :=
          (congrArg (fun host : Tcp M Bf Rn Rw Ow => host.owed) eq).trans (by split <;> rfl)
        have lenEq : base.owed_len = s.owed_len :=
          (congrArg (fun host : Tcp M Bf Rn Rw Ow => host.owed_len) eq).trans (by split <;> rfl)
        rw [owedEq, lenEq]
        exact originalRoom
      · have eq := baseObservation.1
        subst base
        exact originalRoom
    have geometry := baseRel.clock_inv
    obtain ⟨after, rowsFinal, ends, present, ecr, tos, item, take, frame, count, atRow, other,
      cap, len, older, queuedItem, endRead, _, tosRead, itemEnds, itemTos, itemHop,
      itemPresent, itemStamp, itemEcho, itemMss, itemSeq, itemAck, itemFlags⟩ :=
      TcpLayerTopHandshakeSynSentDropStep.take_general_synSent_reply_reset
        mem laws base net bytes sy ce effective decode segment notIgnored nativeFind slot state
        sent clockAtMax oldClock quietAtClock far unaLimit una reply.1 reply.2.1
        (fun ack' lift' => by
          change (((ack' <= row.send.iss) || (ack' > row.send.max)) ||
            TcpEffect.echoesUnsentAt row nativeClock.val sg.stamps) = true
          rw [nativeAt]; exact reply.2.2 ack' lift')
        geometry.owed_cap_pos geometry.owed_cap_ok geometry.owed_start_lt room
        stampsOff
    have endMatch : ends = row.ends :=
      TcpLayerArrive.ok_inj (endRead.symm.trans (ends_of_eq_row_ends reverseNetwork
        sourceEq.symm destEq.symm))
    have tosMatch : tos = row.tos &&& 252#u8 :=
      TcpLayerArrive.ok_inj (tosRead.symm.trans (tx_tos_rst_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := nativeClock, owes := true }))
    let hold := rstHeld inc.agreed (inc.proto ++ [.received x])
    have itemMatches := owedItem_replyRst item x m t present ecr hold matched fourTuple pairNetwork
      (itemEnds.trans endMatch) (itemTos.trans tosMatch) itemHop itemPresent itemStamp itemEcho
      (by change spec.header.ack = UInt32.ofNat item.seq.val; rw [itemSeq, specAck])
      itemAck itemFlags ports.1 ports.2.1
    have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched
    have notCrossing :=
      TcpLayerTopHandshakeSynSentDropSpec.crossingSynAck_false_of_peerSyn_none noPeer x
    have receive := TcpLayerTopHandshakeSynSentRecv.recvOk_preSync_np _ _ inc.agreed inc.proto x
      noPeer (by change RxAction.replyRst ≠ .process; decide)
      (receivedInput _ pairNetwork) echo rfl rfl rfl rfl rfl
      (readAction _ pairNetwork) rfl outside
    have phaseEq := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
    have phaseStarted : phase inc.agreed inc.proto ≠ .start := by rw [phaseEq]; decide
    have ackTrue : x.seg.header.flags.ack = true := wireAck.trans reply.1
    have reports : (row.reports.pending || base.reports_owed) = base.reports_owed := by
      cases pending : base.reports_owed
      · rw [baseRel.host_queue.reports_owed_sound pending at_ row slot]; rfl
      · exact Bool.or_true _
    have advice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
      cases pending : base.advice_owed
      · rw [baseRel.host_queue.advice_owed_sound pending at_ row slot]; rfl
      · exact Bool.or_true _
    have ip := TcpLayerTopDataReclaim.abortRstMore_ipFields tcpEndpointConfig
      inc.pair.localSocket.address (entries inc.log ++ [.received x m])
    have bounds : TcpLayerTopFrame.RowBounds row :=
      TcpLayerTopFrame.rowBounds_of_rowsInv rows slot fourTuple
    have timeEq : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ prelude) effective = t := clock
    have stateFacts := matched.state_sync fourTuple
    have notTw : timeWait inc.agreed inc.proto = false := by rw [stateFacts.1, state]
    have notLastAck : lastAck inc.agreed inc.proto = false := by rw [stateFacts.2.2.1, state]
    have flightBound : (sndState inc.agreed inc.proto).iss.isSome = true →
        ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
          2147483648 := by
      intro _
      have sync := matched.snd_sync fourTuple sent
      rw [sync.2.1, sync.2.2.1, UInt32.toNat_sub]
      simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
      omega
    have hostTimes : ∀ e ∈ toHostLog (l ++ prelude), ∀ te, e.time = some te → te ≤ t := by
      intro e member te recorded
      have before := baseRel.clock_inv.host_time_le e member te recorded
      rw [← nativeAt, clockAtMax]
      exact Nat.le_trans before (Nat.le_max_right _ _)
    obtain ⟨-, -, noPending, -⟩ := TcpLayerTopHandshakeConnRstLog.connRst_hostReads
      (stamp := rstStamp present ecr) (hold := hold) (more := rstMore inc x m)
      reads matched.in_names list pairNetwork hostTimes rfl matched.not_ended
      matched.not_awaiting_rst matched.not_pending_abort notLastAck notTw matched.no_abort_call
      matched.no_pending_obl phaseStarted flightBound matched.path_room
      (by
        cases net <;> simp [Network.version, LocalConfig.pathVersion, tcpLocalConfigOf, fixedHeaderLen, TcpLayerTopCloseArriveUntaken.netSwap, TcpSegmentRfc.netOf]
        · exact TcpLayerTopCloseAbort.tcpDeviceMms_ge_32_of_range .v4
            baseRel.clock_inv.device_mtu_range (fun e => nomatch e)
        · exact TcpLayerTopCloseAbort.tcpDeviceMms_ge_32_of_range .v6
            baseRel.clock_inv.device_mtu_range
            (fun _ => (matched.v6_version fourTuple pairNetwork rfl).imp id
              (fun _ => by omega))) rfl
      challenge receive rfl ackTrue
      (fun _ => TcpLayerTopHandshakeSynSentRecv.tsOkNow_false_of_peerSyn_none _
        (TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched))
      notCrossing ports returnRoute dispatch (rstHeld_ok _ _) rfl ip rows.handOffs_complete
    have matchedAfter := TcpLayerTopHandshakeSynSentConnRstRow.rowMatchesInc_snoc_synSent_connRst
      (bufLaw laws) (runsLaw laws) (t := t) (row := { row with now := nativeClock }) state
      (TcpLayerTopTimersTickRfc.rmi_now_bump matched oldClock) rfl ackTrue rfl bounds noPending
    have step := TcpLayerTopHandshakeConnRstStep.connRst_step_rel
      (s' := after) (x := x) (m := m) (stamp := rstStamp present ecr) (hold := hold)
      (hs'_gen := by rw [frame]) (hs'_ck := by rw [frame]) (hs'_am := by rw [frame]) (hs'_dev := by rw [frame])
      (more := rstMore inc x m) (item := item) (ow := true)
      baseRel reads rows notBefore due slot (Or.inl state) list matched phaseStarted pairNetwork
      rfl ackTrue
      (fun _ => TcpLayerTopHandshakeSynSentRecv.tsOkNow_false_of_peerSyn_none _
        (TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched))
      notCrossing clock.symm reading ports returnRoute dispatch challenge receive
      (rstHeld_ok _ _) rfl ip (by rw [frame]; exact clockAtMax) (by rw [frame]) cap len room
      older queuedItem (by rw [timeEq]; exact itemMatches) (by rw [frame]) (by rw [frame])
      (by rw [frame]; exact reports) (by rw [frame]; exact advice) (by rw [frame]) (by rw [frame])
      (by rw [frame]; exact count) (fun j ne => by rw [frame]; exact other j ne)
      nativeClock oldClock (by rw [frame]) (by rw [frame]; exact atRow) (fun _ => rfl)
      (by rw [timeEq]; exact matchedAfter)
    obtain ⟨related, atTime, onTime⟩ := step
    rw [clock] at related atTime onTime
    exact ⟨at_, after, _, take, related, atTime, onTime⟩

/-- `TakenArriveObl` version of `TcpLayerTopHandshakeSynSentFolded.arrive_synSent_quiet`. -/
theorem arrive_synSent_quiet_taken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool} {outcome : RxAction}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentQuietOutcome laws s ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row
        decoded.fields.flags decoded.fields.acknowledgment (decodedStamps decoded) outcome)
    (stampsOff : TcpLayerTopHandshakeSynSentFolded.SynSentStampsOff mem laws config key cookieKey deviceMtu) :
    TakenArriveObl mem laws config key cookieKey deviceMtu s l h now b :=
  let ⟨_, hR, hRows, _, _⟩ := rel.witness
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := target
  arrive_synSent_quiet_taken_of_stampsOff rel target state sent quiet controls
    (stampsOff rel hR hRows hslot state sent)

#print axioms takenArrive_selected_of_general_step_unicast
#print axioms arrive_synSent_quiet_taken_of_stampsOff
#print axioms arrive_synSent_quiet_taken

end TcpLayerTopHandshakeSynSentDue
