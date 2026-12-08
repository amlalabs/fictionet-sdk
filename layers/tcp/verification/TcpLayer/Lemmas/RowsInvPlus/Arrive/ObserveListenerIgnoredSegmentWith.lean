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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ObserveListenerIgnoredSegment
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.StepHostNonConnWithRec
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.ZeroMss.ReplaceListenerAfterZeroMss
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFullSpec
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynProbeAt
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStamps
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.EndpointTraceUntimedAndNoPendingSnocListenSyn
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.Arrive.LastRecordsAcceptSyn
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Slot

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

namespace TcpLayerTopRowsInvPlusArrive

section
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## A segment that does not decode -/

theorem arrive_transport_discarded_same_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (segIn : TcpProtoSpec.SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, { s with clock := eff }))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val)
      (.drop (decodeErrorOf decErr)))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    ArriveOblRecords mem laws config key s cs l h now (.Upward (.Transport proto dg)) :=
  arriveOblRecords_of_rowsKept
    (TcpLayerTopHandshakeArriveBase.arrive_transport_discarded_same_with now eff proto dg srcA dstA
      net bytes segIn decErr hRel heff hhost_le harr hbytes_eq hloc_eq hnet_pair hbelow_eq hrec_raw
      hreads hrows hnb hdue)

theorem arrive_transport_discarded_same_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (segIn : TcpProtoSpec.SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError)
    (H : TcpTopInvPlus mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, { s with clock := eff }))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val)
      (.drop (decodeErrorOf decErr))) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    arrive_transport_discarded_same_records now eff proto dg srcA dstA net bytes segIn decErr H.toRel
      heff hhost_le harr hbytes_eq hloc_eq hnet_pair hbelow_eq hrec_raw reads rows notBefore due

/-! ## A decoded group arrival -/

theorem arrive_transport_group_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (input : TcpProtoSpec.SegmentIn) (seg : TcpProtoSpec.Segment)
    (rel : TcpTopRel mem laws config key s l h)
    (effVal : eff.val = max s.clock.val (callTime now))
    (hostTime : ∀ e ∈ toHostLog l, ∀ t, e.time = some t →
      t ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (arrived : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) =
      ok (.Done, { s with clock := eff }))
    (group : input.facts.broadcastDestination = true)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (localAddress : input.ip.localAddress = tcpToAddr dst)
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
        some (netSwap (netOf net)))
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (wire : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    ArriveOblRecords mem laws config key s cs l h now (.Upward (.Transport proto dg)) :=
  arriveOblRecords_of_rowsKept
    (TcpLayerTopHandshakeArriveBase.arrive_transport_group_with now eff proto dg src dst net bytes
      input seg rel effVal hostTime arrived group inputBytes localAddress pairNet below wire
      hreads hrows hnb hdue).1

theorem arrive_transport_group_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (input : TcpProtoSpec.SegmentIn) (seg : TcpProtoSpec.Segment)
    (H : TcpTopInvPlus mem laws config key s l h)
    (effVal : eff.val = max s.clock.val (callTime now))
    (hostTime : ∀ e ∈ toHostLog l, ∀ t, e.time = some t →
      t ≤ (tcpHostForm config.receive_bytes key).clock l now)
    (arrived : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) =
      ok (.Done, { s with clock := eff }))
    (group : input.facts.broadcastDestination = true)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (localAddress : input.ip.localAddress = tcpToAddr dst)
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
        some (netSwap (netOf net)))
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (wire : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg)) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  arriveOblPlus_of_records H fun _ reads rows notBefore due =>
    arrive_transport_group_records now eff proto dg src dst net bytes input seg H.toRel effVal
      hostTime arrived group inputBytes localAddress pairNet below wire reads rows notBefore due

/-- `step_host_reply_owe` at a named witness `cs`. -/
theorem step_host_reply_owe_with {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h xs : List LayerEv} (now eff : U64) (ev : CallsEv Msg) (he : HostEv Msg)
    (arr : HostForm.Arriving) (r_seg : TcpProtoSpec.Segment) (bs : TcpProtoSpec.Bytes)
    (item : Owed)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hthl_ev : toHostLog [ev] = [he])
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (htime_ev : ev.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (htime_he : he.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (howed_ev : ∀ st, HostCalls.owedStep st ev = some { st with replies := st.replies ++ [.reply arr r_seg bs] })
    (hrep_ev : ∀ prs, HostCalls.reportsStep prs ev = some prs)
    (hne_def : ∀ td nm, ev ≠ .deferred td nm)
    (hevok : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      EvOk cs (toHostLog l) he true)
    (hnot_ref : ∀ t0 aw la, he ≠ .refused t0 aw la .portInUse)
    (hbelow : ev.below = tookBelow tcpReading h xs)
    (habove : ev.above = tookAbove tcpReading h xs)
    (hup : List.Forall₂ tcpReading.up (ups xs) ev.up)
    (hdown : List.Forall₂ tcpReading.down (downs xs) ev.down)
    (hs'_rows : s'.rows = s.rows) (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed) (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dmask : s'.deferred_mask = s.deferred_mask) (hs'_dat : s'.deferred_at = s.deferred_at)
    (hs'_clk : s'.clock = eff)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_cap : ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length)
    (hs'_len : s'.owed_len.val = s.owed_len.val + 1)
    (hs'_lt : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hs'_old : ∀ k, k < s.owed_len.val →
      ((owedLaw laws).view s'.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]? =
        ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]?)
    (hs'_new : ((owedLaw laws).view s'.owed).val[(s.owed_start.val + s.owed_len.val) % ((owedLaw laws).view s.owed).length]? = some item)
    (hmatch : OwedItemMatches item (.reply arr r_seg bs))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption) :
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [ev] ∧
    OnTime (tcpHostForm config.receive_bytes key) l [ev]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs ∧
    RowsInv mem laws config key s' cs (l ++ [ev]) ∧
    NotBeforeInv mem laws s' cs (l ++ [ev]) ∧
    DueInv mem laws s' cs (l ++ [ev]) := by
  obtain ⟨hRel', hAt, hOT⟩ := step_host_reply_owe now eff ev he arr r_seg bs item hRel heff
    hthl_ev hnc htime_ev htime_he howed_ev hrep_ev hne_def hevok hnot_ref hbelow habove hup hdown
    hs'_rows hs'_key hs'_turn hs'_rep hs'_adv hs'_dmask hs'_dat hs'_clk hs'_start hs'_cap hs'_len
    hs'_lt hs'_old hs'_new hmatch
  obtain ⟨hreads', hrows1, hnb1, hdue1⟩ := witness_of_non_conn_ev now eff ev he hRel heff
    hthl_ev hnc htime_ev htime_he hnot_ref hreads hrows hnb hdue (hevok cs hreads hrows)
  obtain ⟨hrows', hnb', hdue'⟩ := witness_of_rows_clock_rep (s := { s with clock := eff }) hs'_rep hs'_clk
    (by rw [hs'_rows]) (fun _ => by rw [hs'_rows]) hrows1 hnb1 hdue1
  exact ⟨hRel', hAt, hOT, hreads', hrows', hnb', hdue'⟩

/-- `step_host_non_conn_with_rec` at a named witness `cs`. -/
theorem step_host_non_conn_with_rec_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h xs : List LayerEv} (now eff : U64) (he : HostEv Msg)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (hnorep : noDeferredReply he = true)
    (htime : he.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (hevok : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      EvOk cs (toHostLog l) he true)
    (hnot_ref : ∀ t0 aw la, he ≠ .refused t0 aw la .portInUse)
    (hbelow : (CallsEv.host he).below = tookBelow tcpReading h xs)
    (habove : (CallsEv.host he).above = tookAbove tcpReading h xs)
    (hup : List.Forall₂ tcpReading.up (ups xs) (CallsEv.host he).up)
    (hdown : List.Forall₂ tcpReading.down (downs xs) (CallsEv.host he).down)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpTopRel mem laws config key { s with clock := eff } (l ++ [.host he]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [.host he] ∧
    OnTime (tcpHostForm config.receive_bytes key) l [.host he]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.host he])) cs ∧
    RowsInv mem laws config key { s with clock := eff } cs (l ++ [.host he]) ∧
    NotBeforeInv mem laws { s with clock := eff } cs (l ++ [.host he]) ∧
    DueInv mem laws { s with clock := eff } cs (l ++ [.host he]) := by
  obtain ⟨hRel1, hAt, hOT⟩ := step_host_non_conn_with_rec now eff he hRel heff hnc hnorep htime
    hevok hnot_ref hbelow habove hup hdown
  obtain ⟨hreads', hrows1, hnb1, hdue1⟩ := witness_of_non_conn_ev now eff (.host he) he hRel heff
    rfl hnc (by simpa [CallsEv.time] using htime) htime hnot_ref hreads hrows hnb hdue
    (hevok cs hreads hrows)
  exact ⟨hRel1, hAt, hOT, hreads', hrows1, hnb1, hdue1⟩

/-- `observe_closed_port_reset` at a named witness `cs`: the reset recorded at the unmatched
port keeps the row table of `s` and the witness `cs` (`RowsSameAt`). It reads the event and
its check from `observe_closed_port_reset`'s last conjunct. -/
theorem observe_closed_port_reset_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {owed : Ow} (clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : TcpProtoSpec.Segment}
    {input : TcpProtoSpec.SegmentIn}
    (related : TcpTopRel mem laws config key s l h)
    (atClock : s.clock = clock) (view : (owedLaw laws).view owed = (owedLaw laws).view s.owed)
    (networkEq : network_of src dst = ok (some net))
    (selected : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (wire : Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (sourcePort : seg.header.srcPort = UInt16.ofNat decoded.fields.source_port.val)
    (destinationPort : seg.header.dstPort = UInt16.ofNat decoded.fields.destination_port.val)
    (reset : seg.header.flags.rst = true)
    (inputBytes : input.bytes = tcpOcts bytes.val) (inputLocal : input.ip.localAddress = tcpToAddr dst)
    (unicast : input.facts.broadcastDestination = false)
    (networkPair : ∀ sp dp : UInt16, HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
      some (netSwap (netOf net)))
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    let form := tcpHostForm config.receive_bytes key
    ∃ es, RowsSameAt mem laws config key s cs { s with owed := owed } (l ++ es)
        (h ++ [.below (.Upward (.Transport proto dg))]) ∧
      form.At clock.val es ∧ OnTime form l es clock.val clock.val := by
  obtain ⟨es, rel', atTime, onTime, events, evOk⟩ :=
    observe_closed_port_reset clock proto dg related atClock view networkEq selected wire
      sourcePort destinationPort reset inputBytes inputLocal unicast networkPair below
  let he : HostEv Msg := .closed ((tcpHostForm config.receive_bytes key).clock l clock)
    ⟨tcpToAddr src, tcpToAddr dst, input, seg⟩ none
  have effective : clock.val = max s.clock.val (callTime clock) := by
    rw [atClock]; exact (Nat.max_eq_left (TcpLayerStepClock.callTime_le clock)).symm
  obtain ⟨reads', rows1, nb1, due1⟩ := witness_of_non_conn_ev clock clock (.host he) he related
    effective rfl (fun _ _ bad => by unfold he at bad; cases bad) rfl rfl
    (fun _ _ _ bad => by unfold he at bad; cases bad) hreads hrows hnb hdue (evOk cs hreads hrows)
  obtain ⟨rows2, nb2, due2⟩ := witness_of_rows_clock_rep (s0 := { s with owed := owed })
    (s := { s with clock := clock }) rfl atClock rfl (fun _ => rfl) rows1 nb1 due1
  subst events
  exact ⟨[.host he], ⟨rel', rfl, fun _ => rfl, reads', rows2, nb2, due2⟩, atTime, onTime⟩

/-- `observe_listener_ignored_segment` at a named witness `cs`: the listener that ignores
the segment keeps the witness `cs`, and its row only moves its clock, so the records step
keeps every record (`recordsInv_gone` at the listener's slot, which has no four-tuple). It
reads the event, the relation before the row write and the event's check from
`observe_listener_ignored_segment`'s last conjunct. -/
theorem observe_listener_ignored_segment_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {index : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {arr : HostForm.Arriving}
    (related : TcpTopRel mem laws config key s l h)
    (atClock : s.clock = clock)
    (selected : SlotSome mem s index row) (listens : row.state = .Listen)
    (mutate : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows index = ok (some row, back))
    (networkEq : network_of src dst = ok (some net))
    (takes : TcpLayerTopHandshakeSpecs.ListenerTakes mem s row net decoded.fields.source_port
      decoded.fields.destination_port)
    (pair : arr.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩)
    (localAddress : arr.s.ip.localAddress = arr.destination)
    (accepted : arr.Accepted)
    (eligible : (discardsBroadcast arr.arrival || discardsSyn arr.arrival) = false)
    (ignored : ∀ offer, TcpProtoSpec.ListenOk offer arr.arrival .ignore true)
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment arr.source arr.destination arr.s))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    let form := tcpHostForm config.receive_bytes key
    let final := { s with
      rows := back (some { row with now := clock })
      reports_owed := row.reports.pending || s.reports_owed }
    ∃ es, TcpTopRel mem laws config key final (l ++ es) (h ++ [.below (.Upward (.Transport proto dg))]) ∧
      form.At clock.val es ∧ OnTime form l es clock.val clock.val ∧
      RecordsStep mem laws config key s cs final (l ++ es) := by
  obtain ⟨es, rel', atTime, onTime, events, mid, evOk⟩ :=
    observe_listener_ignored_segment clock proto dg related atClock selected listens mutate
      networkEq takes pair localAddress accepted eligible ignored below
  let he : HostEv Msg := .listen ((tcpHostForm config.receive_bytes key).clock l clock)
    (slotRecordId index row) arr none
  have effective : clock.val = max s.clock.val (callTime clock) := by
    rw [atClock]; exact (Nat.max_eq_left (TcpLayerStepClock.callTime_le clock)).symm
  obtain ⟨reads1, rows1, nb1, due1⟩ := witness_of_non_conn_ev clock clock (.host he) he related
    effective rfl (fun _ _ bad => by unfold he at bad; cases bad) rfl rfl
    (fun _ _ _ bad => by unfold he at bad; cases bad) hreads hrows hnb hdue (evOk cs hreads hrows)
  obtain ⟨rows2, nb2, due2⟩ := witness_of_rows_clock_rep (s0 := s) (s := { s with clock := clock })
    rfl atClock rfl (fun _ => rfl) rows1 nb1 due1
  subst events
  have reports : (row.reports.pending || s.reports_owed) = s.reports_owed := by
    cases hostReports : s.reports_owed
    · rw [related.host_queue.reports_owed_sound hostReports index row selected]
      rfl
    · exact Bool.or_true _
  obtain ⟨sameCount, rowsRead⟩ := laws.rows.2.1 s.rows index row back mutate { row with now := clock }
  have other : ∀ j, j ≠ index → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      (back (some { row with now := clock })) j = mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j :=
    fun j ne => by rw [rowsRead j, ite_eq_right ne]
  have atRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some { row with now := clock })) index =
      ok (some { row with now := clock }) := by
    rw [rowsRead index, ite_eq_left rfl]
  obtain ⟨-, rows3, nb3, due3⟩ := replace_listen_row_now_with (s := s) (s_b := s)
    (s_a := { s with
      rows := back (some { row with now := clock })
      reports_owed := row.reports.pending || s.reports_owed })
    index clock row listens rfl rfl rfl rfl rfl reports rfl rfl rfl atClock atClock sameCount rfl
    other atRow selected mid reads1 rows2 nb2 due2
  refine ⟨[.host he], rel', atTime, onTime, cs, reads1, rows3, nb3, due3, fun hold => ?_⟩
  exact recordsInv_gone hold sameCount other selected atRow
    (by change ¬ HasFourTuple row.state; rw [listens]; exact id) (fun _ _ => rfl)

/-- `replace_listener_after_zero_mss` at a named witness `cs`. -/
theorem replace_listener_after_zero_mss_with
    {host next : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    {slot : Usize} {row accepted restored listener : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ends : conn.Ends}
    {eff : U64} {offset : U32} {mask : U8} {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key host log events)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog log) cs)
    (rows : RowsInv mem laws config key host cs log)
    (notBefore : NotBeforeInv mem laws host cs log) (due : DueInv mem laws host cs log)
    (selected : SlotSome mem host slot row) (listening : row.state = .Listen)
    (port : ends.local_port = row.ends.local_port) (clock : host.clock = eff)
    (accepts : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      sg ends eff = ok accepted)
    (restore : arrive.Conn.listen_again
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } } = ok restored)
    (shape : listener = { restored with incarnation.cold_mask := mask, changed := true })
    (cold : ColdMaskSound listener) (clear : (mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (update : TcpLayerTopTimersTickFrame.SlotUpdate mem host next slot listener)
    (reports : next.reports_owed = host.reports_owed) (advice : next.advice_owed = host.advice_owed) :
    TcpTopRel mem laws config key next log events ∧ RowsInv mem laws config key next cs log ∧
      NotBeforeInv mem laws next cs log ∧ DueInv mem laws next cs log := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  have slotFacts := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
    rows notBefore due selected
  have newFacts := listener_slot_inv_after_zero_mss rows notBefore selected listening port clock
    accepts restore shape cold slotFacts
  obtain ⟨actual, actualRun, _, generation, endpoints, bound, _, _, _, _, _, _, reset, report, _⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_spec bR bM eR eM (bufLaw laws) { row with now := eff }
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff
  rw [accepts] at actualRun; obtain rfl := ok_inj actualRun
  obtain ⟨initial, _, settings, _⟩ := TcpLayerTopHandshakeListenSynTrace.accept_syn_with_estimator_spec
    bR bM eR eM (bufLaw laws) { row with now := eff } accepted decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening accepts
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, opened, _⟩ := initial
  obtain ⟨_, actual, _, actualRestore, layout, _, _, _, _⟩ :=
    TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM
      { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } }
  rw [restore] at actualRestore; obtain rfl := ok_inj actualRestore
  have state : listener.state = .Listen := by rw [shape, layout]
  have newGen : listener.generation = row.generation := by rw [shape, layout]; exact generation
  have newBound : listener.bound = row.bound := by rw [shape, layout]; exact bound
  have newPort : listener.ends.local_port = row.ends.local_port := by
    rw [shape, layout]; exact (congrArg conn.Ends.local_port endpoints).trans port
  have newReset : listener.reset = row.reset := by rw [shape, layout]; exact reset
  have newReports : listener.reports = row.reports := by rw [shape, layout]; exact report
  have newPending : rowPendingReports listener = rowPendingReports row := by
    unfold rowPendingReports; rw [newReports]
  have noTuple : ¬ HasFourTuple listener.state := by rw [state]; exact id
  refine TcpLayerTopTimersTickFrame.rel_of_slot_update_observed_with_records
    (hdtw := fun _ _ _ _ => TcpLayerTopInv.DeferredTwLive.of_ne (by rw [state]; intro h0; cases h0))
    rel reads rows notBefore due selected update (fun h => reports.trans h) (fun h => advice.trans h)
    newGen (fun h => (noTuple h).elim) (fun _ => newPort) newBound
    (state.trans listening.symm) newReset (congrArg conn.Reports.pending newReports)
    newPending (fun h => ?_) (fun inc matched => ?_) (fun _ => ?_)
  · change (listener.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 at h
    rw [shape] at h; exact (h clear).elim
  · exact rowMatchesInc_listener_replacement matched listening state newBound newPort
      (by rw [shape, layout]; exact settings) (by rw [shape, layout]; exact opened)
      (by rw [shape, layout]; exact TcpLayerTopHandshakeListenSynTrace.accept_syn_probe_at _ _ _ _ (bufLaw laws) { row with now := eff } accepted decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg ends eff listening accepts (TcpLayerTopFrame.probeAt_listen_far matched.probe_at_sync listening))
  · simpa only [update.clock, reports, advice] using newFacts

/-- `RecordsInv` preserved across passive-SYN accept (`LISTEN + SYN -> SYN-RECEIVED`). -/
theorem recordsInv_accept_syn {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {sg : arrive.Seg} {ends : conn.Ends} {eff : U64} {ts_off : U32}
    {init : List (Inc Msg)} {inc inc' : Inc Msg} {rx : Rx} {more : RecvMore}
    (hold : RecordsInv laws s cs)
    (hrows : RowsInv mem laws config key s cs l)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (hlis : row.state = .Listen)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } }))
    (hcs'_nm : cs' (slotRecordId at_ row) = init ++ [inc'])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → n ∈ names (toHostLog l) → cs' n = cs n)
    (hacc : user.Conn.accept_syn
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := eff } mss ws sack_perm sg ends eff = ok row')
    (hmss0 : row'.agreed.send_mss ≠ 0#u64)
    (hhandoff : row'.retrans.first_handoff = conn.FirstHandoff.None)
    (hprobe_seen : row'.retrans.probe_seen = false)
    (hprobe_at : row'.retrans.probe_at = seq.FAR)
    (hent_ok : ∀ e ∈ entries inc.log, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk row.bound e)
    (hproto0 : inc.proto = [])
    (hlog' : entries inc'.log = entries inc.log ++ [.received rx more])
    (hproto' : inc'.proto = [.received rx])
    (hece_off : row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false)
    (hchal_win : row'.challenge.window_ms.val ≤ row'.now.val)
    (hchal_cnt : row'.challenge.count = 0#u32) :
    RecordsInv laws s' cs' := by
  obtain ⟨actual, ⟨hrun, _, hgen, -⟩, -, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) { row with now := eff } mss ws sack_perm sg ends eff
  rw [hacc] at hrun; obtain rfl := ok_inj hrun
  have hftw : row.reopen.from_tw = false := by
    cases read : row.reopen.from_tw
    · rfl
    · have hwf := hrows.slot_wf at_ row hslot
      obtain ⟨-, inc0, hlast0, hrm0, -⟩ := hwf.listener hlis
      have h0 := hrows.reopen_saved_sync at_ row inc0
        ⟨hslot, (by rw [hlis]; exact conn.State.noConfusion), hlast0, hrm0⟩ read
      rw [hlis] at h0; cases h0.1
  have hid : slotRecordId at_
      ({ row' with incarnation.send_cold := { row'.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset row' ts_off } } : conn.Conn Bf Rn) =
      slotRecordId at_ row := by
    unfold slotRecordId; dsimp only; rw [hgen]
  refine recordsInv_step_named hold hrows count other hcs'_other hslot at_row (fun _ => ?_)
  rw [hid, hcs'_nm]
  have hopened : ({ row with now := eff } : conn.Conn Bf Rn).opened = conn.Opened.Passive := by
    obtain ⟨-, inc0, -, hrm0, -⟩ := (hrows.slot_wf at_ row hslot).listener hlis
    show row.opened = conn.Opened.Passive
    exact TcpLayerTopRowReads.opened_passive_of_listen hrm0 hlis
  exact lastRecords_accept_syn hlis hftw hacc hmss0 hhandoff hprobe_seen hprobe_at hent_ok hproto0 hlog' hproto'
    hece_off hchal_win hchal_cnt hopened

end

#print axioms arrive_transport_discarded_same_records
#print axioms arrive_transport_discarded_same_plus
#print axioms arrive_transport_group_records
#print axioms arrive_transport_group_plus
#print axioms step_host_reply_owe_with
#print axioms step_host_non_conn_with_rec_with
#print axioms replace_listener_after_zero_mss_with
#print axioms recordsInv_accept_syn
end TcpLayerTopRowsInvPlusArrive
