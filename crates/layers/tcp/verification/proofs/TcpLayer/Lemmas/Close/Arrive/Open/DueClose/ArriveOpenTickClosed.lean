import TcpLayer.Lemmas.Close.Arrive.DeferredControl
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Close.Arrive.Tw.Leaves.DispatchListenerAfterTimeout
import TcpLayer.Lemmas.Handshake.Cookie.Path2.ConfirmCases
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Take
import TcpLayer.Step.Handshake.Arrive.Cookie.AfterTickSeated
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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Due.TickCloses
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Due.ArriveTimeWaitDueRoom
import TcpLayer.Lemmas.Close.Arrive.Due.ArriveTimeWaitDueRst
import TcpLayer.Lemmas.Close.Arrive.Open.DueClose.OpenAfterClosingTickLookup
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.FinishListenerAccept
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakePhase3
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTake
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ObserveListenerIgnoredSegment
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.RowsInvPlus.Arrive.AfterTickNoRow
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Effect.Conn.V6Arrival
import TcpLayer.Lemmas.Dispatch.FreeKept

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopAssembly TcpLayerTopCloseArriveUntaken
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerTopTimersTickRtoOk (TickDeferredDue TickHeldDeferred DeferredDeadlineDue)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
open TcpLayerTopCloseArriveClosingDueClose (ClosingDeferredDue)

namespace TcpLayerTopCloseArriveOpenDueClose

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Complete post-closing-tick `ArriveObl` dispatcher for an arrival whose `tick_row_for_take` closed slot `i`, covering all
second-lookup listener arms and all closed-port arms (`Untaken`, `<RST>` drop,
and queued `<RST>`). -/
theorem finish_open_after_closing_tick
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    {i : Usize} {row current : conn.Conn Bf Rn} {hasFin : Bool}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {traffic : U8} {rows : Rw}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → OwesReply mem s now)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead deviceMtu laws)
    (four : HasFourTuple row.state)
    (unicast : TcpLayerTopCloseArriveCommon.DestinationUnicast b)
    (startRel : TcpTopRel mem laws config key cookieKey deviceMtu { s with rows := rows } l h)
    (observed : ∃ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
      Tcp.find_for mem { s with rows := rows } net decoded.fields.source_port
        decoded.fields.destination_port = ok (some i) ∧
      SlotSome mem { s with rows := rows } i row ∧ dg.traffic_class = traffic)
    (startTarget : TargetsRow mem { s with rows := rows } b i row hasFin)
    (publicRun : ∀ r final, TcpEffect.takeGeneral mem { s with rows := rows } net bytes sy traffic now deviceMtu =
        ok (r, final) →
      Tcp.arrive_ready mem s now b = ok (.Done, final))
    (step : Tcp.step_clock mem { s with rows := rows } now =
      ok (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now,
        stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now))
    (tick : Tcp.tick_row_for_take mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) i
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) = ok (true, after))
    (frame : TickFrame mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) after i)
    (currentSlot : SlotSome mem after i current)
    (closed : current.state = .Closed)
    (kept : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (atTime : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val events)
    (onTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val)
    (controlOf : ∀ proto dg src dst decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (v6ev : TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu b)
    (free : FreeToTick mem { s with rows := rows } (TcpLayerStepClock.effNow s now) b := by assumption) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b := by
  have v6b := v6ev
  clear v6ev
  have v6ev : TcpEffect.V6Device net deviceMtu := by
    obtain ⟨proto, dg, src, dst, _, input, addresses, network, _⟩ := observed
    subst input
    exact TcpEffect.v6Device_of_arrival v6b addresses network
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have free := free.after_step laws tick
  obtain ⟨proto, dg, src, dst, decoded, input, addresses, network, data, decode, syns,
    keep, _, _, ceRead⟩ := observed
  obtain ⟨p, d, src', dst', net', bytes', decoded', seg, sy', transport, addresses',
    network', data', decode', segment, syns', keepSeg, findStepped, lookup⟩ :=
      open_after_closing_tick_lookup now b startRel startTarget four step tick frame currentSlot closed
  have consistent := input.symm.trans transport
  injection consistent with upwardEq
  injection upwardEq with _ _
  subst p
  subst d
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [data] at data'
  obtain rfl := Result.ok_injective data'
  rw [decode] at decode'
  injection (Result.ok_injective decode') with _
  subst decoded'
  rw [syns] at syns'
  obtain rfl := Result.ok_injective syns'
  have inputEq : b = .Upward (.Transport proto dg) := input
  subst input
  have broadcastFree := unicast _ _ _ _ _ rfl addresses network
  have clockAfter : after.clock = effNow start now := frame.clock.trans (stepped_clock start now)
  have clockBefore : (effNow start now).val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now startRel.clock_inv
  have sameLen : after.owed_len = s.owed_len := by
    rw [frame.owed_len]
    unfold stepped
    split <;> rfl
  have sameOwed : after.owed = s.owed := by
    rw [frame.owed]
    unfold stepped
    split <;> rfl
  have fullBefore (full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)) :
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) := by
    rw [← sameLen, ← sameOwed]
    exact full
  have atTime' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) events := by
    rw [← clockBefore]
    exact atTime
  have onTime' : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
    rw [← clockBefore]
    exact onTime
  rcases lookup with ⟨index, listener, _, slot, listening, found⟩ |
      ⟨unmatched, restart, receiveReset⟩
  · -- Second lookup found a matching listener at another slot.
    have readRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows index =
        ok (some listener) := by
      obtain ⟨_, _, _, read⟩ := slot
      exact read
    -- The confirm hook on the listener: a confirming <ACK> it seats (RFC 4987 §3.6), or the
    -- host as it was.
    rcases TcpLayerCookieListenSplit.confirm_cases laws (mtu := deviceMtu) (net := net) (decoded := decoded)
        (sg := seg) (syns := sy) (eff := effNow start now) readRow with quiet | seated
    rotate_left
    · exact TcpLayerCookieListenSplit.arriveObl_of_seated_after_tick (v6ev := v6ev) addresses network data syns
        decode segment keepSeg broadcastFree step (.moved findStepped tick found) slot listening
        (TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows slot listening found)
        clockAfter kept clockBefore atTime onTime publicRun seated
    exact TcpLayerTopCloseArriveTwLeaves.dispatch_listener_after_timeout (deviceMtu := deviceMtu) now
      (effNow start now) sy traffic step decode segment keepSeg findStepped tick found slot listening
      kept.clock_inv.owed_len_le
      (fun ignore => TcpLayerTopCloseArriveDue.finish_time_wait_due_listener_ignored now (effNow start now)
        proto dg addresses network data syns decode segment keepSeg broadcastFree step findStepped
        tick found slot listening ignore clockAfter clockBefore kept atTime onTime publicRun)
      (fun noRst full take => TcpLayerTopCloseArriveDue.finish_time_wait_due_untaken now _ rel
        (fullBefore full) prepare
        (controlOf proto dg src dst decoded seg inputEq addresses network data decode segment
          (fullBefore full) (by simp [noRst]))
        (publicRun _ _ take) kept atTime' onTime')
      (fun noRst ackSet room => TcpLayerTopCloseArriveTwListener.finish_listener_reset_ack (v6ev := v6ev) now
        (effNow start now) proto dg addresses network data syns ceRead decode segment keepSeg broadcastFree
        step findStepped tick found slot listening noRst ackSet room clockAfter clockBefore kept atTime
        onTime publicRun)
      (fun noRst noAck synSet noFin usable => TcpLayerTopCloseArriveTwListener.finish_listener_accept (v6ev := v6ev) now
        (effNow start now) proto dg addresses network data syns decode segment keepSeg broadcastFree
        step findStepped tick found slot listening noRst noAck synSet noFin usable clockAfter clockBefore
        kept atTime onTime publicRun)
      (fun noRst noAck synSet noFin rejected room => TcpLayerTopCloseArriveTwListener.finish_listener_zero_mss
        offerRead now (effNow start now) proto dg addresses network data syns ceRead decode segment keepSeg
        broadcastFree step findStepped tick found slot listening noRst noAck synSet noFin rejected room
        clockAfter clockBefore kept atTime onTime publicRun)
      quiet
  · -- Second lookup found no matching row after the closing tick.
    cases resetFlag : ((seg.flags &&& arrive.RST) != 0#u8)
    · have resume (r next) (run : TcpEffect.takeGeneral mem after net bytes sy traffic
          (effNow start now) deviceMtu = ok (r, next)) :
          Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, next) :=
        publicRun r next ((restart traffic (.inl resetFlag)).trans run)
      refine TcpLayerTopRowsInvPlusArrive.finish_after_tick_no_row now (effNow start now) proto dg
        addresses network data decode syns ceRead keep broadcastFree unmatched
        clockAfter clockBefore kept atTime onTime resume fun full => ?_
      have fs := fullBefore (UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact full))
      refine ⟨prepare ?_, controlOf proto dg src dst decoded seg inputEq addresses network data decode segment fs resetFlag⟩
      rw [fs, Slice.len_val]; exact rel.clock_inv.owed_cap_pos
    · obtain ⟨owed, view, raw⟩ := receiveReset traffic resetFlag
      have arrived := publicRun .Closed { after with owed := owed } raw
      obtain ⟨src'', dst'', net'', bytes'', _, _, _, addresses'', network'', data'',
        _, _, inputBytes, inputLocal, broadcast, _, pairNet, below, _, _⟩ :=
        TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
      rw [addresses] at addresses''
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses'')
      rw [network] at network''
      obtain rfl := Option.some.inj (Result.ok_injective network'')
      rw [data] at data''
      obtain rfl := Result.ok_injective data''
      obtain ⟨wireSegment, received, header, _⟩ :=
        TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
      have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
        cases net <;> exact received
      obtain ⟨_, _, _, offset, _⟩ := decode_received_ok_hdr_facts decode
      obtain ⟨rawSegment, readSegment, _, _, flags, _⟩ := seg_of_spec decoded bytes offset
      rw [segment] at readSegment
      obtain rfl := Result.ok_injective readSegment
      have nativeRst := TcpLayerArrive.has_rst seg.flags
      rw [TcpLayerHas.has_eq, resetFlag] at nativeRst
      have wireRst : wireSegment.header.flags.rst = true := by
        rw [header, ← flags]
        exact (Result.ok_injective nativeRst).symm
      obtain ⟨suffix, related, later, timed, -⟩ :=
        TcpLayerTopHandshakeArriveDispatch.observe_closed_port_reset (effNow start now) proto dg
          kept clockAfter view network unmatched wire (by rw [header]) (by rw [header])
          wireRst inputBytes inputLocal (broadcast.trans broadcastFree) pairNet below
      refine ⟨.Done, _, arrived, trivial, .inl ⟨events ++ suffix, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simpa only [answer, ← List.append_assoc] using related
      · rw [← clockBefore]
        intro event member time recorded
        rcases List.mem_append.mp member with early | late
        · exact atTime event early time recorded
        · exact later event late time recorded
      · rw [← clockBefore]
        intro recoverable
        simpa only [List.append_assoc] using timed (onTime recoverable)
      · intro impossible
        cases impossible
      · intro _ impossible
        cases impossible

/-- `ArriveObl` for an arrival on an open data row whose tick at the arrival
closed the row: the cause from `tick_closes` gives `controlOnly` for a
full reset ring (an idle close by `idle_close_control_guard`, an outstanding R2
abort by `SND.UNA < SND.MAX`, a deferred first send's R2 abort by
`deferredControl`), and `finish_open_after_closing_tick` dispatches the second
lookup. The tick's records are the caller's. -/
theorem arrive_open_tick_closed
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row current : conn.Conn Bf Rn} {hasFin : Bool}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {traffic : U8} {rows : Rw}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → OwesReply mem s now)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead deviceMtu laws)
    (openRow : IsOpenDataState row.state)
    (unicast : TcpLayerTopCloseArriveCommon.DestinationUnicast b)
    (startRel : TcpTopRel mem laws config key cookieKey deviceMtu { s with rows := rows } l h)
    (startReads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (startRecords : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key cookieKey deviceMtu
      { s with rows := rows } cs l)
    (observed : ∃ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
      Tcp.find_for mem { s with rows := rows } net decoded.fields.source_port
        decoded.fields.destination_port = ok (some i) ∧
      SlotSome mem { s with rows := rows } i row ∧ dg.traffic_class = traffic)
    (startTarget : TargetsRow mem { s with rows := rows } b i row hasFin)
    (publicRun : ∀ r final, TcpEffect.takeGeneral mem { s with rows := rows } net bytes sy traffic now deviceMtu =
        ok (r, final) →
      Tcp.arrive_ready mem s now b = ok (.Done, final))
    (step : Tcp.step_clock mem { s with rows := rows } now =
      ok (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now,
        stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now))
    (tick : Tcp.tick_row_for_take mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) i
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) = ok (true, after))
    (frame : TickFrame mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) after i)
    (currentSlot : SlotSome mem after i current)
    (closed : current.state = .Closed)
    (kept : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (atTime : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val events)
    (onTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val)
    (finPast : TcpLayerTopRowReads.FinPastIss row)
    (deferredControl : ClosingDeferredDue row (effNow s now) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      (∀ proto dg net bytes decoded seg,
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        arrive.seg_of decoded (Slice.len bytes) = ok seg →
        ((seg.flags &&& arrive.RST) != 0#u8) = false →
        MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
          (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))))))
    (v6ev : TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu b)
    (free : FreeToTick mem { s with rows := rows } (TcpLayerStepClock.effNow s now) b := by assumption) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b := by
  have v6b := v6ev
  clear v6ev
  have v6ev : TcpEffect.V6Device net deviceMtu := by
    obtain ⟨proto, dg, src, dst, _, input, addresses, network, _⟩ := observed
    subst input
    exact TcpEffect.v6Device_of_arrival v6b addresses network
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have four : HasFourTuple row.state := open_four openRow
  have ⟨_, _, _, _, selectedDecode, _, _, _, _, dec0, _, _, startFind, startSlot, _⟩ := observed
  obtain ⟨_, reads, startRows, notBefore, dueBefore⟩ := startRel.witness
  obtain ⟨_, sameRows, _, _, steppedRel, _, _, _, _, _, _⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now startRel reads startRows notBefore dueBefore
  have steppedSlot : SlotSome mem (stepped start now) i row := by
    unfold SlotSome
    rw [show (stepped start now).rows = start.rows from sameRows]
    exact startSlot
  have notTw : row.state ≠ .TimeWait := fun waiting => by rw [waiting] at openRow; exact openRow
  have closes := TcpLayerTopCloseArriveClosingDueClose.tick_closes steppedRel
    (stepped_clock start now) steppedSlot four notTw tick
  refine finish_open_after_closing_tick (v6ev := v6b) rel prepare offerRead four unicast startRel observed
    startTarget publicRun step tick frame currentSlot closed kept atTime onTime ?_
  intro proto' dg' src' dst' decoded' seg' input' addr' net' data' dec' segOf' full noRst'
  have sameDecoded : selectedDecode = decoded' := by
    injection (Result.ok_injective (dec0.symm.trans dec'))
  subst decoded'
  have control := fun guard => due_controlOnly (h := h) (proto := proto') startRel four guard
    addr' net' data' dec0 segOf' startFind startSlot noRst'
  rcases closes with orphan | idle | outstanding | defDue | unanswered
  · obtain ⟨owner, waiting, _⟩ := TcpEffect.isFinWait2Due_iff.mp orphan
    exact control (.inr (.inl ⟨owner, waiting⟩))
  · rcases TcpLayerTopCloseArriveClosingDueClose.idle_close_control_guard startRel startSlot four notTw idle with
      outstanding | waiting | keepAlive | unanswered
    · exact control (.inl (.inl outstanding))
    · exact TcpLayerTopCloseArriveDeferredControl.fourTuple_handoff_controlOnly
        startReads startRecords startTarget four waiting proto' dg' net bytes selectedDecode seg'
        input' data' dec' segOf' noRst'
    · exact control (.inl (.inr keepAlive))
    · exact control (.inr (.inr ⟨unanswered, notTw, finPast⟩))
  · exact control (Or.inl (Or.inl outstanding))
  · exact deferredControl defDue full proto' dg' net bytes selectedDecode seg'
      input' data' dec' segOf' noRst'
  · exact control (Or.inr (Or.inr ⟨unanswered, notTw, finPast⟩))

#print axioms finish_open_after_closing_tick
#print axioms arrive_open_tick_closed

end TcpLayerTopCloseArriveOpenDueClose
