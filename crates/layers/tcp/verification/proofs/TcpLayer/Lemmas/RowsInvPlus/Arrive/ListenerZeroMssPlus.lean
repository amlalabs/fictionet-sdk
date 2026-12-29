import TcpLayer.Lemmas.RowsInvPlus.Arrive.WaitReceipt
import TcpLayer.Lemmas.RowsInvPlus.Arrive.WaitRecords
import TcpLayer.Lemmas.Handshake.Listen.MappedAfterTimeout
import TcpLayer.Lemmas.Handshake.Listen.NoRoomReply
import TcpLayer.Lemmas.Handshake.Listen.UntakenMtu
import RfcFormTcpReading
import RttProofs
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.ZeroMss.ReplaceListenerAfterZeroMss
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Listen.Backpressure
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerIgnoredSegmentWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Step.Handshake.Arrive.Cookie.SeatsAt

/-! # A rejected zero-MSS `<SYN>` at a `LISTEN` row over the carried relation

`arrive_transport_listener_zero_mss_records` / `_plus` (the reset queue has room) and
`arrive_listener_zero_mss_full_records` / `_plus` (the reset queue is full), as
`ArriveOblRecords` and over `TcpTopInvPlus`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeArriveListenSyn TcpLayerTopHandshakeListenBackpressure
open TcpLayerTopRowsInvPlus TcpLayerTopArriveOver TcpLayerTopRowReads
open TcpLayerTopRowRecovery TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A `<SYN>` for a listener whose MSS leaves no room is answered with a reset, from the witness `cs`. -/
theorem arrive_transport_listener_zero_mss_records
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (input : SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (slot : Usize) (row : conn.Conn Bf Rn)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu host log events)
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admit : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (listen : row.state = .Listen)
    (localPort : decoded.fields.destination_port = row.ends.local_port)
    (room : host.owed_len.val < ((owedLaw laws).view host.owed).length)
    (rejected : ¬ ListenSynMssUsable deviceMtu net row decoded)
    (synsRead : syns_of dg = ok sy)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (unicast : input.facts.broadcastDestination = false)
    (broadcast : input.facts.broadcastDestination =
      ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup))
    (sourceValid : input.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) && !(netSwap (netOf net)).remoteGroup))
    (dispatch : ∀ (cs : Nat → List (Inc Msg)) (incoming : HostForm.Arriving),
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu host cs log →
      incoming.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
                       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ →
      discardsSyn incoming.arrival = false → discardsBroadcast incoming.arrival = false →
      ∃ listener, Lookup.Dispatch (held cs (toHostLog log)) incoming.pair incoming.arrival (.listen listener) ∧
        Holds cs (toHostLog log) (slotRecordId slot row) (.listen listener))
    (offer : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu host cs log →
      row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (fin : (Flags.ofNat decoded.fields.flags.val).fin = false)
    (inputLocal : input.ip.localAddress = tcpToAddr dst)
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ = some (netSwap (netOf net)))
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (finish : ∀ r next,
      Tcp.take_with_mtu mem host net bytes sy ce now host.device_mtu = ok (r, next) →
      Tcp.arrive_ready mem host now (.Upward (.Transport proto dg)) = ok (.Done, next))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu host cs log)
    (hnb : NotBeforeInv deviceMtu mem laws host cs log) (hdue : DueInv deviceMtu mem laws host cs log) :
    TakenOver mem config key cookieKey deviceMtu
      (fun s' l' h' => TcpTopRel mem laws config key cookieKey deviceMtu s' l' h' ∧
        RecordsStep mem laws config key cookieKey deviceMtu host cs s' l' ∧
        TcpLayerTopJoin.RetiresWaits mem host s' (l'.drop log.length))
      host log events now (.Upward (.Transport proto dg)) := by
  by_cases hmap : TcpEffect.mappedOf net = true
  · obtain ⟨final, suffix, taken, rel', atTime, onTime, rec, stable⟩ :=
      TcpLayerListenMappedAfterTimeout.listener_mapped_run_direct_core (ce := ce) now proto dg
        network synsRead decode admit inputBytes inputLocal unicast broadcast sourceValid pairNet below
        find selected listen rst ack syn fin hmap (.inl room) rel hreads hrows hnb hdue
    exact ⟨final, suffix, finish _ final taken, ⟨rel', rec, .of_stable stable⟩, atTime, onTime⟩
  have unmapped : TcpEffect.mappedOf net = false := by simpa using hmap
  obtain ⟨seg, rawReceive, header, options⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    cases net <;> exact rawReceive
  let incoming : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, seg⟩
  have incomingPair : incoming.pair =
      ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [incoming, Arriving.pair, header]
  have acceptedWire : incoming.Accepted := ⟨netSwap (netOf net),
    by rw [incomingPair]; exact pairNet _ _,
    by change Received _ input.bytes (.accept seg)
       rw [inputBytes]
       exact received_swap (netOf net) _ _ wire⟩
  have decodedFlags : seg.header.flags = Flags.ofNat decoded.fields.flags.val := by rw [header]
  obtain ⟨actualSyns, synsRun, guard⟩ := TcpLayerHost.syn_ignored_rfc dg net decoded.fields.flags seg decodedFlags
  have syEq := ok_inj (synsRun.symm.trans synsRead)
  subst actualSyns
  rw [admit] at guard
  have admitted : discardsSyn incoming.arrival = false := by
    have native : discardsSyn
        ({ segment := seg
           broadcastDestination := (match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup
           sourceValid := (match dg.source_class with | .Broadcast | .Anycast => false | _ => true) && !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : Arrival) = false := by
      cases net <;> exact (ok_inj guard).symm
    rw [netOf_source_of_network network] at native
    simpa [discardsSyn, HostForm.Arriving.arrival, incoming, broadcast, sourceValid] using native
  have notGroup : discardsBroadcast incoming.arrival = false := unicast
  obtain ⟨eff, start, clocked, back, sg, ends, present, echo, effVal, equiv, tick,
    rowMut, takeEq, segRead, endsRead, marks, clockedReports, clockedAdvice, _, reach⟩ :=
    take_listen_room now net bytes sy ce decoded slot row rel decode admit find selected listen room syn
      (TcpLayerTopHandshakeArriveListenSyn.listenSynMssUsable_ne_zero_of_not rejected)
  obtain ⟨sequence, acknowledgment, flags, _, _, text, _, stamps⟩ :=
    TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) sg segRead
  have sequenceWire : seg.header.seq = UInt32.ofNat sg.seq.val := by rw [header, sequence]
  have ackWire : seg.header.ack = UInt32.ofNat sg.ack.val := by rw [header, acknowledgment]
  have flagsWire : seg.header.flags = Flags.ofNat sg.flags.val := by rw [header, flags]
  have textWire : sg.text.val = seg.data.length := by
    rw [wire.2.2.2.2.2.2.1, text, Slice.len_val]
    unfold TcpProtoSpec.payload TcpProtoSpec.headerLen
    have offset := congrArg Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader] at offset
    rw [List.length_drop, offset]
    simp only [tcpOcts, List.length_map, Slice.length]
  have textBound : sg.text.val < 4294967296 := by
    have longest := wire.2.1
    have h : TcpProtoSpec.maxSegmentLen (netOf net) ≤ 65535 := by
      cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen]
    simp only [tcpOcts, List.length_map] at longest
    rw [text, Slice.len_val, Slice.length]; omega
  obtain ⟨checkedEnds, endsRun, endsLocal, endsRemote, endsNet⟩ :=
    ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  have endsEq := ok_inj (endsRun.symm.trans endsRead)
  subst checkedEnds
  obtain ⟨wake, inc, latest, matched, _⟩ :=
    (hrows.slot_wf slot row selected).listener listen
  have rowOpen : row.opened = .Passive := by
    have logListens := (matched.listen_sync listen).2.1
    unfold listening at logListens
    simp only [Bool.and_eq_true, beq_iff_eq] at logListens
    have passive : openedPassively (entries inc.log) = true := by
      unfold openedPassively
      exact beq_iff_eq.mpr logListens.1.1.1
    have native := matched.settings_sync.2.2.2.2.2.2.2.2.2
    rw [passive] at native
    cases mode : row.opened with
    | Active => rw [mode] at native; cases native
    | Passive => rfl
  have ordinary : row.reopen.from_tw = false := by
    cases read : row.reopen.from_tw
    · rfl
    · have conflicting := hrows.reopen_saved_sync slot row inc
        ⟨selected, by rw [listen]; exact conn.State.noConfusion, latest, matched⟩ read
      rw [listen] at conflicting; cases conflicting.1
  obtain ⟨startOwed, startHead, startLen, startKey, startTurn, _, _, startReports, startAdvice,
    startMask, startDeferred, startClock, startCount, startRows, startGen, startCookies, ⟨-, startAckMtu, startDeviceMtu, -⟩⟩ := equiv
  have owed : clocked.owed = host.owed := tick.owed.trans startOwed
  have head : clocked.owed_start = host.owed_start := tick.owed_start.trans startHead
  have len : clocked.owed_len = host.owed_len := tick.owed_len.trans startLen
  have clock : clocked.clock = eff := tick.clock.trans startClock
  have clockedRoom : clocked.owed_len.val < ((owedLaw laws).view clocked.owed).length := by rwa [owed, len]
  let stepped : conn.Conn Bf Rn := { row with now := eff }
  have noRst : seg.header.flags.rst = false := by rw [header]; exact rst
  have noAck : seg.header.flags.ack = false := by rw [header]; exact ack
  have hasSyn : seg.header.flags.syn = true := by rw [header]; exact syn
  have noFin : seg.header.flags.fin = false := by rw [header]; exact fin
  obtain ⟨next, listener, answerAck, item, taken, nextRows, hlis_next, _, _, _, _, sameReports,
    _, _, cold, _, stored, itemEnds, itemSeq, itemAck, itemFlags, _, _, _, _, resetRun,
    accepted, restored, offset, mask, accepts, restore, shape, clear, enqueue⟩ :=
    take_listener_zero_mss_with_room laws host clocked net unmapped bytes sy ce now eff decoded sg seg
      slot stepped back ends present echo reach marks rowMut endsRead clockedRoom
      (by rw [owed]; exact rel.clock_inv.owed_cap_ok)
      (by rw [owed, head]; exact rel.clock_inv.owed_start_lt)
      (Nat.le_refl _) wake listen rowOpen ordinary rejected stamps flagsWire sequenceWire textWire textBound
      noRst noAck hasSyn noFin
  let writes : Tcp M Bf Rn Rw Ow :=
    { clocked with rows := back (some listener), reports_owed := listener.reports.pending || clocked.reports_owed }
  obtain ⟨queued, enqueueRun, _, nextKey, nextTurn, _, _, nextReports, nextAdvice, nextMask,
    nextDeferred, nextHead, nextCap, _, queuedMarks⟩ :=
    owe_with_ts_spec_full laws writes (by rw [show writes.owed = host.owed from owed]; exact rel.clock_inv.owed_cap_pos)
      (by rw [show writes.owed = host.owed from owed]; exact rel.clock_inv.owed_cap_ok)
      (by rw [show writes.owed = host.owed from owed, show writes.owed_start = host.owed_start from head];
          exact rel.clock_inv.owed_start_lt)
      clockedRoom ends (.ResetAck answerAck) 0#u8 none present 0#u32 echo
  have enqueue : Tcp.owe_with_ts mem writes ends (.ResetAck answerAck) 0#u8 none present 0#u32 echo = ok next := enqueue
  have queuedEq := ok_inj (enqueueRun.symm.trans enqueue)
  subst queued
  obtain ⟨nextLen, oldItems, queuedItem, itemStored, _, itemTos, itemHop, _, _, _, itemMss, _⟩ :=
    queuedMarks (by intro h; cases h)
  have itemEq := Option.some.inj (itemStored.symm.trans stored)
  subst queuedItem
  have itemPair : endsToPair item.ends = incoming.pair := by
    rw [itemEnds, incomingPair]
    cases src with
    | V4 a =>
      cases dst with
      | V4 b =>
        simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at network
        subst net; simp [endsToPair, endsNet, endsLocal, endsRemote, tcpToAddr]
      | V6 _ => simp [TcpEffect.network_of_eq] at network
    | V6 a =>
      cases dst with
      | V4 _ => simp [TcpEffect.network_of_eq] at network
      | V6 b =>
        simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at network
        subst net; simp [endsToPair, endsNet, endsLocal, endsRemote, tcpToAddr]
  obtain ⟨reply, wireReply, encoded, itemMatches, sp, dp, sq, ak, replyFlags, _, _⟩ :=
    build_owed_reset_seg incoming (netSwap (netOf net)) item
      (by rw [incomingPair]; exact pairNet _ _) itemPair itemTos itemHop
  have exactReset : RstFormOk seg reply :=
    rstFormOk_of_reset_for sg seg (.ResetAck answerAck) item reply sequenceWire ackWire flagsWire textWire
      textBound noRst resetRun ⟨itemSeq, itemAck, itemFlags⟩ sp dp sq ak replyFlags
  let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := form.clock log now
  let ev : CallsEv Msg := .listenOwe t (slotRecordId slot row) incoming reply wireReply
  let he : HostEv Msg := .listen t (slotRecordId slot row) incoming (some (reply, wireReply))
  let base : Tcp M Bf Rn Rw Ow := { next with rows := host.rows }
  have nextClock := (TcpLayerTopHandshakeArriveBase.owe_with_ts_clock enqueue).trans clock
  have reports : next.reports_owed = host.reports_owed := by
    rw [nextReports]
    change (listener.reports.pending || clocked.reports_owed) = host.reports_owed
    rw [sameReports]
    by_cases enabled : host.reports_owed = true
    · have pending : clocked.reports_owed = true := clockedReports.trans (startReports.trans enabled)
      simp [enabled, pending]
    · have disabled : host.reports_owed = false := Bool.eq_false_iff.mpr enabled
      have noReport : stepped.reports.pending = false :=
        rel.host_queue.reports_owed_sound disabled slot row selected
      have clockedDisabled : clocked.reports_owed = false := clockedReports.trans (startReports.trans disabled)
      simp [disabled, noReport, clockedDisabled]
  obtain ⟨baseRel, atTime, onTime, hreads', hrows_base, hnb_base, hdue_base⟩ := step_host_reply_owe_with
    (s' := base) (xs := [.below (.Upward (.Transport proto dg))])
    (hs'_gen := (TcpLayerGeneration.owe_with_ts_generation enqueue).trans (tick.generation.trans startGen))
    (hs'_ck := by
      obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem enqueue
      show next.cookies = host.cookies
      rw [h]
      exact tick.cookies.trans startCookies)
    (hs'_am := by
      obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem enqueue
      show next.cookie_ack_mtu = host.cookie_ack_mtu
      rw [h]
      exact tick.cookie_ack_mtu.trans startAckMtu) (hs'_dev := by
      obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem enqueue
      show next.device_mtu = host.device_mtu
      rw [h]
      exact tick.device_mtu.trans startDeviceMtu)
    now eff ev he incoming reply wireReply item rel effVal
    rfl (fun _ _ h => by simp [he] at h) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h => by simp [ev] at h)
    (fun cs0 reads0 rows0 => by
      obtain ⟨listener0, routes, holds⟩ := dispatch cs0 incoming reads0 rows0 incomingPair admitted notGroup
      refine ⟨inputLocal, acceptedWire, encoded, listener0, routes, holds, ?_⟩
      exact listen_zero_mss_reply_ok row decoded incoming.arrival reply _
        rejected options (offer cs0 reads0 rows0) admitted notGroup hasSyn noRst noFin exactReset
          (TcpLayerTopHandshakeArriveListenSyn.mmsSAtOpen_of_network _ _ _ network))
    (fun _ _ _ h => by simp [he] at h)
    (by simp [ev, incoming, CallsEv.below, tookBelow, below])
    (by simp [ev, CallsEv.above, tookAbove])
    (by simp [ev, CallsEv.up, ups])
    (by simp [ev, CallsEv.down, downs])
    rfl (nextKey.trans (tick.key_eq.trans startKey)) (nextTurn.trans (tick.turn.trans startTurn))
    reports (nextAdvice.trans (clockedAdvice.trans startAdvice))
    (nextMask.trans (tick.deferred_mask.trans startMask))
    (nextDeferred.trans (tick.deferred_at.trans startDeferred)) nextClock
    (nextHead.trans head) (nextCap.trans (congrArg (fun q => ((owedLaw laws).view q).length) owed))
    (by rw [show writes.owed_len = host.owed_len from len] at nextLen; exact nextLen) room
    (fun k hk => by
      have preserved := oldItems k (by rw [show writes.owed_len = host.owed_len from len]; exact hk)
      simpa only [show writes.owed = host.owed from owed, show writes.owed_start = host.owed_start from head] using preserved)
    (by simpa only [owed, head, len] using stored) itemMatches
    hreads hrows hnb hdue
  obtain ⟨count, rowReads⟩ := laws.rows.2.1 clocked.rows slot stepped back rowMut listener
  have replaced : TcpLayerTopTimersTickFrame.SlotUpdate mem base next slot listener := by
    refine { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl,
             deferred_mask := rfl, deferred_at := rfl, count := ?_, other := ?_,
             at_row := ?_ }
    · rw [nextRows]; exact count.trans (tick.count.trans startCount)
    · intro j different
      rw [nextRows, rowReads j, ite_eq_right different, tick.other j different]
      exact startRows j
    · rw [nextRows, rowReads slot, ite_eq_left rfl]
  obtain ⟨related, hrows_next, hnb_next, hdue_next⟩ := replace_listener_after_zero_mss_with baseRel
    hreads' hrows_base hnb_base hdue_base
    (show SlotSome mem base slot row from selected) listen (endsLocal.trans localPort) nextClock
    (by simpa only [stepped] using accepts) restore shape cold clear replaced rfl rfl
  refine ⟨next, [ev], finish (.Row slot) next (takeEq.trans taken),
    ⟨related, ⟨cs, hreads', hrows_next, hnb_next, hdue_next, fun hold => ?_⟩, ?_⟩, atTime, onTime⟩
  · exact recordsInv_gone hold replaced.count replaced.other selected replaced.at_row
      (by change ¬ HasFourTuple listener.incarnation.state; rw [hlis_next]; exact id)
      (fun _ _ => rfl) (fun _ => .of_listen hlis_next)
  · rw [List.drop_left]
    exact .of_listener_action selected replaced.other
      (.inl ⟨t, incoming, reply, wireReply, List.mem_singleton_self ev⟩)

theorem arrive_transport_listener_zero_mss_plus
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (input : SegmentIn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (slot : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu host log events)
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admit : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (listen : row.state = .Listen)
    (localPort : decoded.fields.destination_port = row.ends.local_port)
    (room : host.owed_len.val < ((owedLaw laws).view host.owed).length)
    (rejected : ¬ ListenSynMssUsable deviceMtu net row decoded)
    (synsRead : syns_of dg = ok sy)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (unicast : input.facts.broadcastDestination = false)
    (broadcast : input.facts.broadcastDestination =
      ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup))
    (sourceValid : input.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) && !(netSwap (netOf net)).remoteGroup))
    (dispatch : ∀ (cs : Nat → List (Inc Msg)) (incoming : HostForm.Arriving),
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu host cs log →
      incoming.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
                       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ →
      discardsSyn incoming.arrival = false → discardsBroadcast incoming.arrival = false →
      ∃ listener, Lookup.Dispatch (held cs (toHostLog log)) incoming.pair incoming.arrival (.listen listener) ∧
        Holds cs (toHostLog log) (slotRecordId slot row) (.listen listener))
    (offer : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu host cs log →
      row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (fin : (Flags.ofNat decoded.fields.flags.val).fin = false)
    (inputLocal : input.ip.localAddress = tcpToAddr dst)
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ = some (netSwap (netOf net)))
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (finish : ∀ r next,
      Tcp.take_with_mtu mem host net bytes sy ce now host.device_mtu = ok (r, next) →
      Tcp.arrive_ready mem host now (.Upward (.Transport proto dg)) = ok (.Done, next)) :
    ArriveOblOver mem config key cookieKey deviceMtu
      (fun after grown crossed => TcpTopInvPlus mem laws config key cookieKey deviceMtu after grown crossed ∧
        TcpLayerTopJoin.RetiresWaits mem host after (grown.drop log.length)) host log events now
      (.Upward (.Transport proto dg)) := by
  obtain ⟨_, reads, rows, notBefore, due, prior⟩ := H.witness_records
  exact (TakenOver.mono (fun _ _ _ related => ⟨TcpTopInvPlus.of_step related.1 related.2.1 prior, related.2.2⟩)
    (arrive_transport_listener_zero_mss_records now proto dg src dst net bytes sy ce input decoded
      slot row H.toRel network decode admit find selected listen localPort room rejected synsRead
      inputBytes unicast broadcast sourceValid dispatch offer rst ack syn fin inputLocal pairNet below
      finish reads rows notBefore due)).over

/-- A rejected zero-MSS SYN when the host's reset queue is full (`ArriveOblRecords`). -/
theorem arrive_listener_zero_mss_full_records
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded) (sy : Syns) (ce : Bool)
    (input : SegmentIn) (slot : Usize) (row : conn.Conn Bf Rn)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu host log events)
    (prepare : 0 < host.owed_len.val → OwesReply mem host now)
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (synsRead : syns_of dg = ok sy)
    (admission : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (full : host.owed_len.val = ((owedLaw laws).view host.owed).length)
    (rejected : ¬ ListenSynMssUsable deviceMtu net row decoded)
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (fin : (Flags.ofNat decoded.fields.flags.val).fin = false)
    (timestampOffer : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu host cs log →
      row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (inputLocal : input.ip.localAddress = tcpToAddr dst)
    (unicast : input.facts.broadcastDestination = false)
    (broadcast : input.facts.broadcastDestination =
      ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup))
    (sourceValid : input.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) && !(netSwap (netOf net)).remoteGroup))
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ = some (netSwap (netOf net)))
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      Tcp.take_with_mtu mem host net bytes sy ce now host.device_mtu = ok (r, next) →
      Tcp.arrive_ready mem host now (.Upward (.Transport proto dg)) = ok (.Done, next))
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu host cs log)
    (notBefore : NotBeforeInv deviceMtu mem laws host cs log) (due : DueInv deviceMtu mem laws host cs log)
    (v6ev : TcpLayerCookieListenSplit.SeatsAt mem host now proto dg net bytes decoded deviceMtu →
      TcpEffect.V6Device net deviceMtu) :
    ArriveOblOver mem config key cookieKey deviceMtu
      (TcpLayerTopJoin.WaitRecords mem laws config key cookieKey deviceMtu host cs log)
      host log events now (.Upward (.Transport proto dg)) := by
  obtain ⟨segment, received, header, options⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have receivedWire : Received (netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have flags : segment.header.flags = Flags.ofNat decoded.fields.flags.val := by rw [header]
  let incoming : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, segment⟩
  have incomingPair : incoming.pair =
      ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [incoming, Arriving.pair, header]
  have accepted : incoming.Accepted := ⟨netSwap (netOf net),
    by rw [incomingPair]; exact pairNet _ _,
    by change Received _ input.bytes (.accept segment)
       rw [inputBytes]
       exact received_swap (netOf net) _ _ receivedWire⟩
  obtain ⟨actualSy, actualSyns, guardWire⟩ :=
    TcpLayerHost.syn_ignored_rfc dg net decoded.fields.flags segment flags
  have synEq : actualSy = sy := ok_inj (actualSyns.symm.trans synsRead)
  subst actualSy
  rw [admission] at guardWire
  have admitted : discardsSyn incoming.arrival = false := by
    have actual : discardsSyn
        ({ segment := segment
           broadcastDestination := (match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup
           sourceValid := (match dg.source_class with | .Broadcast | .Anycast => false | _ => true) && !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : Arrival) = false := by
      cases net <;> exact (ok_inj guardWire).symm
    rw [netOf_source_of_network network] at actual
    simpa [discardsSyn, HostForm.Arriving.arrival, incoming, broadcast, sourceValid] using actual
  obtain ⟨listener, dispatch, named⟩ :=
    (selected_listener_dispatch_arrive src dst net _ _ slot row network find selected state reads rows).2
      incoming incomingPair admitted unicast
  have ⟨_, _, _, rowRead⟩ := selected
  have initial : segment.isInitialSyn = true := by simp [Segment.isInitialSyn, flags, ack, syn]
  refine (arrive_listen_reset_full_of_guard_with (v6ev := v6ev)
      now proto dg src dst net bytes sy ce input decoded slot row rel prepare network decode admission find
      selected state full inputBytes below (Or.inr ?_) finish reads rows notBefore due)
  intro sg readSegment
  have guard : Tcp.syn_would_owe_reset mem host slot sg decoded.options.mss net deviceMtu = ok true :=
    TcpLayerListenMtu.syn_would_owe_reset_listen_rejected_flags mem host rowRead state decode readSegment
      syn rst fin rejected
  -- RFC 9293 section 3.7.1: MMS_S at OPEN (device MSS + 20) leaves the SYN no send room, so
  -- the form lets the listener hold the SYN while its reset ring is full.
  refine ⟨guard, TcpProtoSpec.HostCalls.controlOnly_of_listenSynNeedsReset reads
    ⟨segment, slotRecordId slot row, listener, inputLocal, accepted, initial, by rw [flags]; exact rst,
      dispatch, named, ?_⟩⟩
  exact TcpLayerTopHandshakeArriveListenSyn.noSendRoom_of_rejected row decoded segment rejected options
    (timestampOffer cs reads rows) (TcpLayerTopHandshakeArriveListenSyn.mmsSAtOpen_of_network _ _ _ network)

theorem arrive_listener_zero_mss_full_plus
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded) (sy : Syns) (ce : Bool)
    (input : SegmentIn) (slot : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu host log events)
    (prepare : 0 < host.owed_len.val → OwesReply mem host now)
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (synsRead : syns_of dg = ok sy)
    (admission : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (full : host.owed_len.val = ((owedLaw laws).view host.owed).length)
    (rejected : ¬ ListenSynMssUsable deviceMtu net row decoded)
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (fin : (Flags.ofNat decoded.fields.flags.val).fin = false)
    (timestampOffer : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu host cs log →
      row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (inputLocal : input.ip.localAddress = tcpToAddr dst)
    (unicast : input.facts.broadcastDestination = false)
    (broadcast : input.facts.broadcastDestination =
      ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup))
    (sourceValid : input.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) && !(netSwap (netOf net)).remoteGroup))
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ = some (netSwap (netOf net)))
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      Tcp.take_with_mtu mem host net bytes sy ce now host.device_mtu = ok (r, next) →
      Tcp.arrive_ready mem host now (.Upward (.Transport proto dg)) = ok (.Done, next))
    (v6ev : TcpLayerCookieListenSplit.SeatsAt mem host now proto dg net bytes decoded deviceMtu →
      TcpEffect.V6Device net deviceMtu) :
    TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu host log events now (.Upward (.Transport proto dg)) :=
  TcpLayerTopJoin.arrive_with_waits_of_records H fun _ reads rows notBefore due =>
    arrive_listener_zero_mss_full_records (v6ev := v6ev) now proto dg src dst net bytes decoded sy ce input slot row
      H.toRel prepare network decode synsRead admission find selected state full rejected rst ack syn fin
      timestampOffer inputBytes inputLocal unicast broadcast sourceValid pairNet below finish
      reads rows notBefore due

end

#print axioms arrive_transport_listener_zero_mss_records
#print axioms arrive_transport_listener_zero_mss_plus
#print axioms arrive_listener_zero_mss_full_records
#print axioms arrive_listener_zero_mss_full_plus

end TcpLayerTopRowsInvPlusArrive
