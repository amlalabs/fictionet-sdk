import TcpLayer.Lemmas.Handshake.Cookie.Compose.Seat
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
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
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrival.Inputs.TimeWaitDueListener
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Due.ArriveTimeWaitDueRoom
import TcpLayer.Lemmas.Close.Arrive.Due.ArriveTimeWaitDueRst
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Tw.Leaves.DispatchListenerAfterTimeout
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.FinishListenerAccept
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ObserveListenerIgnoredSegment
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Cookie.Path2.ConfirmCases
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Front

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopAssembly TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveTwClassify
open TcpLayerTopCloseArriveTimeWait TcpLayerTopCloseArriveSpec
open TcpLayerTopHandshakeArriveBase TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArrivalRoute TcpLayerTopCloseArrivalInputs

set_option autoImplicit false

namespace TcpLayerTopCloseArriveTwLeaves

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}

/-- A due TIME-WAIT arrival: the actual timeout, then the CLOSED port path,
the consumed reset or the offered segment, or the listener found by the
second lookup. -/
theorem time_wait_due_full [noCookie : NoCookieKey cookieKey]
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (rel : TcpTopRel mem laws config key cookieKey s l h)
    (prepare : 0 < s.owed_len.val → Machines.Calls.OwesPrepare (tcpTakes mem) s now)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin)
    (state : row.state = .TimeWait) (due : TimeWaitArrivalDue s row now) :
    ArriveObl mem laws config key cookieKey s l h now b := by
  have seat : TcpLayerCookieListenSplit.CookieSeatStep cookieKey := TcpLayerCookieCompose.cookieSeatStep
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have phase : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (by rw [state]; trivial)⟩
  refine arrive_close_transport now b rel phase fun unicast => ?_
  have deadline : TcpLayerTopCloseSpec.isTimeWaitDue row (effNow s now) = true := due
  obtain ⟨net, bytes, sy, ce, rows, startRel, _, observed, startTarget, publicRun⟩ :=
    TcpLayerTopCloseArriveDue.time_wait_public_take_general now b rel selected.target state unicast
  obtain ⟨proto, dg, src, dst, decoded, input, addresses, network, data, decode, syns,
    keep, find, startSlot, ceRead⟩ := observed
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have deadlineStart : TcpLayerTopCloseSpec.isTimeWaitDue row (effNow start now) = true := deadline
  obtain ⟨p, d, src', dst', net', bytes', decoded', seg, sy', transport, addresses',
    network', data', decode', segment, syns', keepSeg, findStepped, after, _, events,
    step, tick, frame, _, _, kept, atTime, onTime, lookup⟩ :=
      TcpLayerTopCloseArriveDue.time_wait_arrival_after_tick now b startRel startTarget deadlineStart
  have consistent := (input.symm.trans transport)
  injection consistent with upwardEq
  injection upwardEq with protoEq datagramEq
  subst p
  subst d
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [data] at data'
  obtain rfl := Result.ok_injective data'
  rw [decode] at decode'
  injection (Result.ok_injective decode') with decodeEq
  subst decoded'
  rw [syns] at syns'
  obtain rfl := Result.ok_injective syns'
  subst input
  have broadcastFree := unicast _ _ _ _ _ rfl addresses network
  have clockAfter : after.clock = effNow start now := frame.clock.trans (stepped_clock start now)
  have clockBefore : (effNow start now).val = (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now :=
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
  have atTime' : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).At
      ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now) events := by
    rw [← clockBefore]
    exact atTime
  have onTime' : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags none)) l events
      ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now)
      ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now) := by
    rw [← clockBefore]
    exact onTime
  rcases lookup with ⟨index, listener, different, slot, listening, found⟩ |
      ⟨unmatched, restart, receiveReset, untaken⟩
  · -- The listener found by the second lookup. The confirm hook runs on it
    -- before any arm (`lib.rs` runs it before the owed-ring check): seated, or quiet.
    rcases TcpLayerCookieListenSplit.confirm_cases laws (net := net) (decoded := decoded) (sg := seg) (syns := sy)
        (eff := effNow start now) (by obtain ⟨_, _, _, read⟩ := slot; exact read) with _quiet | seated
    rotate_left
    · obtain ⟨cs, reads, rows, notBefore, dueInv⟩ := kept.witness
      obtain ⟨r, final, suffix, run, related, atSuffix, onSuffix, -⟩ :=
        TcpLayerCookieListenSplit.seatOut_of_datagram (ce := ce) seat addresses network data syns
          decode segment keepSeg broadcastFree step (.moved findStepped tick found) slot listening
          (TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows slot listening found)
          clockAfter kept reads rows notBefore dueInv seated
      exact TcpLayerTopCloseArriveTwListener.finish_after_listener now (effNow start now) _
        clockBefore atTime onTime (publicRun r final run) related atSuffix onSuffix
    refine dispatch_listener_after_timeout (laws := laws) now (effNow start now) sy ce
      step decode segment keepSeg findStepped tick found slot listening kept.clock_inv.owed_len_le
      ?_ ?_ ?_ ?_ ?_
    · intro ignore
      exact TcpLayerTopCloseArriveDue.finish_time_wait_due_listener_ignored now (effNow start now)
        proto dg addresses network data syns decode segment keepSeg broadcastFree step findStepped
        tick found slot listening ignore clockAfter clockBefore kept atTime onTime publicRun
    · intro noRst full take
      have control := due_control (h := h) (proto := proto) startRel state addresses network data
        decode segment find startSlot (by simp [noRst])
      exact TcpLayerTopCloseArriveDue.finish_time_wait_due_untaken now _ rel
        (fullBefore full) prepare control (publicRun _ _ take) kept atTime' onTime'
    · intro noRst ackSet room
      exact TcpLayerTopCloseArriveTwListener.finish_listener_reset_ack now (effNow start now) proto dg
        addresses network data syns decode segment keepSeg broadcastFree step findStepped tick found
        slot listening noRst ackSet room clockAfter clockBefore kept atTime onTime publicRun
        (seat := seat)
    · intro noRst noAck synSet noFin usable
      exact TcpLayerTopCloseArriveTwListener.finish_listener_accept now (effNow start now) proto dg
        addresses network data syns decode segment keepSeg broadcastFree step findStepped tick found
        slot listening noRst noAck synSet noFin usable clockAfter clockBefore kept atTime onTime publicRun
    · intro noRst noAck synSet noFin rejected room
      exact TcpLayerTopCloseArriveTwListener.finish_listener_zero_mss offerRead now (effNow start now)
        proto dg addresses network data syns decode segment keepSeg broadcastFree step findStepped tick
        found slot listening noRst noAck synSet noFin rejected room clockAfter clockBefore kept atTime onTime publicRun
  · -- No row matches after the timeout.
    cases resetFlag : ((seg.flags &&& arrive.RST) != 0#u8)
    · by_cases full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)
      · have arrived := publicRun .Untaken after (untaken ce full resetFlag)
        have control := due_control (h := h) (proto := proto) startRel state addresses network data decode segment find
          startSlot resetFlag
        exact TcpLayerTopCloseArriveDue.finish_time_wait_due_untaken now _ rel (fullBefore full)
          prepare control arrived kept atTime' onTime'
      · have roomAfter : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
          have le := kept.clock_inv.owed_len_le
          have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := by
            intro same
            apply full
            apply UScalar.eq_of_val_eq
            rw [Slice.len_val]
            exact same
          omega
        have resume (r next) (run : Tcp.take_general mem after net bytes sy ce (effNow start now) =
            ok (r, next)) :
            (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, next) := by
          apply publicRun r next
          rw [restart ce (.inr full)]
          exact run
        exact TcpLayerTopCloseArriveDue.finish_time_wait_due_closed now (effNow start now) proto dg
          addresses network data decode syns ceRead keep broadcastFree unmatched roomAfter
          clockAfter clockBefore kept atTime onTime resume
    · obtain ⟨owed, view, raw⟩ := receiveReset ce resetFlag
      have arrived := publicRun .Closed { after with owed := owed } raw
      obtain ⟨src'', dst'', net'', bytes'', _, _, inputSpec, addresses'', network'', data'',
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
      · intro x impossible
        cases impossible

/-- The `time_wait_due_listener` field of `CloseArrivalLeaves`. -/
theorem time_wait_due_listener [noCookie : NoCookieKey cookieKey]
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (rel : TcpTopRel mem laws config key cookieKey s l h)
    (total : PrepareTotal mem laws config key cookieKey)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws) :
    ∀ i row hasFin,
      SelectedCloseArrival mem laws config key cookieKey s l b i row hasFin →
      row.state = .TimeWait → TimeWaitArrivalDue s row now →
      TimeWaitDueListener mem laws config key cookieKey s l h now i → ArriveObl mem laws config key cookieKey s l h now b :=
  fun _ _ _ selected state due _ =>
    time_wait_due_full rel (prepare_owed total now rel) offerRead selected state due

#print axioms time_wait_due_full
#print axioms time_wait_due_listener

end TcpLayerTopCloseArriveTwLeaves
