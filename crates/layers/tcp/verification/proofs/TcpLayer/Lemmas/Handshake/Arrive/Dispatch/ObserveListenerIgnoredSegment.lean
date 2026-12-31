import TcpProtoSpec.WireRoundTrip
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.StepHostNonConnWithRec
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Handshake.Specs.ListenerTakes
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveDispatch

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerScoreboard (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type}

/-- A reset delivered to an unmatched port records a closed-port input and
cannot owe another reset. This also covers an expiry that leaves the host's
reset ring full, since the native queue view is unchanged. The last conjunct
names the one recorded event and its check at every witness of `s`, from which
`TcpLayerTopRowsInvPlusArrive.observe_closed_port_reset_with` carries the witness. -/
theorem observe_closed_port_reset {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {owed : Ow} (clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : TcpProtoSpec.Segment}
    {input : TcpProtoSpec.SegmentIn}
    (related : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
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
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input)) :
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu { s with owed := owed } (l ++ es)
        (h ++ [.below (.Upward (.Transport proto dg))]) ∧
      form.At clock.val es ∧ OnTime form l es clock.val clock.val ∧
      (es = [.host (.closed (form.clock l clock) ⟨tcpToAddr src, tcpToAddr dst, input, seg⟩ none)] ∧
        ∀ cs, HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
          RowsInv mem laws config key cookieKey deviceMtu s cs l →
          EvOk (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsSAtOpen cs (toHostLog l) (.closed (form.clock l clock) ⟨tcpToAddr src, tcpToAddr dst, input, seg⟩ none)) := by
  let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let arr : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, seg⟩
  let he : HostEv Msg := .closed (form.clock l clock) arr none
  have valid : arr.Accepted := by
    refine ⟨netSwap (netOf net), networkPair _ _, ?_⟩
    change Received (netSwap (netOf net)) input.bytes (.accept seg)
    rw [inputBytes]
    exact received_swap (netOf net) (tcpOcts bytes.val) (.accept seg) wire
  have pair : arr.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arr, sourcePort, destinationPort]
  have closed : TcpProtoSpec.ClosedOk arr.arrival none := by
    have noGroup : discardsBroadcast arr.arrival = false := unicast
    unfold TcpProtoSpec.ClosedOk
    simp [noGroup, HostForm.Arriving.arrival, arr, reset]
  have effective : clock.val = max s.clock.val (callTime clock) := by
    rw [atClock]; exact (Nat.max_eq_left (TcpLayerStepClock.callTime_le clock)).symm
  have formClock : form.clock l clock = clock.val := by
    unfold form Rfc.clock
    rw [← related.clock_inv.clock_eq, atClock]; exact Nat.max_eq_right (TcpLayerStepClock.callTime_le clock)
  have evOk : ∀ cs,
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l → EvOk (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsSAtOpen cs (toHostLog l) he :=
    fun cs reads rows => by
      obtain ⟨count, counted, _⟩ := rows.count_ok
      obtain ⟨found, read, _, absent⟩ := find_for_spec laws.rows s count counted net
        decoded.fields.source_port decoded.fields.destination_port
      rw [selected] at read
      obtain rfl := (Result.ok_injective read).symm
      refine ⟨inputLocal, valid, trivial, ?_, ?_, closed⟩
      · intro live
        obtain ⟨i, row, slot, four, ends⟩ := (mem_held_tcbs_iff reads rows arr.pair).mp live
        rw [pair] at ends
        exact (absent rfl i row slot).1
          ((matchesPeerConn_iff_endsToPair row src dst net _ _ networkEq).mpr ⟨four, ends⟩)
      · intro w hw takes
        obtain ⟨i, row, slot, listener, bound⟩ := (mem_held_listening_iff reads rows w).mp hw
        rw [← bound, pair] at takes
        exact (absent rfl i row slot).2
          ((matchesPeerListen_iff_takes row src dst net _ _ networkEq).mpr ⟨listener, takes⟩)
  obtain ⟨after, instant, timing⟩ := step_host_non_conn_with_rec
    (xs := [.below (.Upward (.Transport proto dg))])
    clock clock he related effective (fun _ _ bad => by unfold he at bad; cases bad) rfl rfl
    evOk
    (fun _ _ _ bad => by unfold he at bad; cases bad)
    (by simp [he, arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, below])
    (by simp [he, CallsEv.above, HostEv.above, tookAbove])
    (by simp [he, CallsEv.up, HostEv.up, ups])
    (by simp [he, CallsEv.down, HostEv.down, downs])
  have stable : ({ s with clock := clock } : Tcp M Bf Rn Rw Ow) = s := by
    rw [← atClock]
  rw [stable] at after
  have packed := tcpTopRel_of_owed_view_eq (s0 := { s with owed := owed }) (s := s)
    view rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) after
  rw [formClock] at instant timing
  exact ⟨[.host he], packed, instant, timing, rfl, evOk⟩

#print axioms observe_closed_port_reset

/-- A listener that takes the segment (`ListenerTakes`) can take it without a reply. The only row
change in this case is the clock read by the actual arrival. -/
theorem observe_listener_ignored_segment {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {index : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {arr : HostForm.Arriving}
    (related : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (atClock : s.clock = clock)
    (selected : SlotSome mem s index row) (listens : row.state = .Listen)
    (mutate : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows index = ok (some row, back))
    (networkEq : network_of src dst = ok (some net))
    (takes : ListenerTakes mem s row net decoded.fields.source_port decoded.fields.destination_port)
    (pair : arr.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩)
    (localAddress : arr.s.ip.localAddress = arr.destination)
    (accepted : arr.Accepted)
    (eligible : (discardsBroadcast arr.arrival || discardsSyn arr.arrival) = false)
    (ignored : ∀ mmsS offer, TcpProtoSpec.ListenOk mmsS offer arr.arrival .ignore true)
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment arr.source arr.destination arr.s)) :
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let final := { s with
      rows := back (some { row with now := clock })
      reports_owed := row.reports.pending || s.reports_owed }
    ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ es) (h ++ [.below (.Upward (.Transport proto dg))]) ∧
      form.At clock.val es ∧ OnTime form l es clock.val clock.val ∧
      (es = [.host (.listen (form.clock l clock) (slotRecordId index row) arr none)] ∧
        TcpTopRel mem laws config key cookieKey deviceMtu s (l ++ es) (h ++ [.below (.Upward (.Transport proto dg))]) ∧
        ∀ cs, HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
          RowsInv mem laws config key cookieKey deviceMtu s cs l →
          EvOk (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsSAtOpen cs (toHostLog l) (.listen (form.clock l clock) (slotRecordId index row) arr none) true) := by
  let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let recordName := slotRecordId index row
  let awaits : Lookup.Awaits AddressesRoutes.Address :=
    ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
  let he : HostEv Msg := .listen (form.clock l clock) recordName arr none
  have effective : clock.val = max s.clock.val (callTime clock) := by
    rw [atClock]; exact (Nat.max_eq_left (TcpLayerStepClock.callTime_le clock)).symm
  have formClock : form.clock l clock = clock.val := by
    unfold form Rfc.clock
    rw [← related.clock_inv.clock_eq, atClock]; exact Nat.max_eq_right (TcpLayerStepClock.callTime_le clock)
  have oldRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows index = ok (some row) := by
    obtain ⟨_, _, _, read⟩ := selected
    exact read
  have evOk : ∀ cs,
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l → EvOk (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsSAtOpen cs (toHostLog l) he true :=
    fun cs reads rows => by
      have taken : awaits.takes arr.pair := by
        rw [pair]
        exact ((matchesPeerListen_iff_takes row src dst net _ _ networkEq).mp takes.1).2
      have free : arr.pair ∉ (held cs (toHostLog l)).tcbs := by
        intro heldTuple
        obtain ⟨j, other, slot, four, paired⟩ :=
          (mem_held_tcbs_iff reads rows arr.pair).mp heldTuple
        rw [pair] at paired
        exact takes.2 j other slot
          ((matchesPeerConn_iff_endsToPair other src dst net _ _ networkEq).mpr ⟨four, paired⟩)
      have listed : awaits ∈ (held cs (toHostLog l)).listening :=
        (mem_held_listening_iff reads rows awaits).mpr ⟨index, row, selected, listens, rfl⟩
      exact ⟨localAddress, accepted, trivial, awaits, ⟨eligible, free, listed, taken⟩,
        congrArg Lookup.Records.listening (recordAt_listen reads rows selected listens), ignored _ _⟩
  obtain ⟨after, instant, timing⟩ := step_host_non_conn_with_rec
    (xs := [.below (.Upward (.Transport proto dg))])
    clock clock he related effective (fun _ _ bad => by unfold he at bad; cases bad)
    rfl rfl
    evOk
    (fun _ _ _ bad => by unfold he at bad; cases bad)
    (by simp [he, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, below])
    (by simp [he, CallsEv.above, HostEv.above, tookAbove])
    (by simp [he, CallsEv.up, HostEv.up, ups])
    (by simp [he, CallsEv.down, HostEv.down, downs])
  have sameClock : ({ s with clock := clock } : Tcp M Bf Rn Rw Ow) = s := by rw [← atClock]
  rw [sameClock] at after
  have reports : (row.reports.pending || s.reports_owed) = s.reports_owed := by
    cases hostReports : s.reports_owed
    · rw [related.host_queue.reports_owed_sound hostReports index row selected]
      rfl
    · exact Bool.or_true _
  obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s.rows index row back mutate { row with now := clock }
  have kept := replace_listen_row_now_rel (s := s) (s_b := s)
    (s_a := { s with
      rows := back (some { row with now := clock })
      reports_owed := row.reports.pending || s.reports_owed })
    index clock row listens rfl rfl rfl rfl rfl reports rfl rfl rfl atClock atClock sameCount rfl
    (fun j other => by rw [reads j, ite_eq_right other]) (by rw [reads index, ite_eq_left rfl]) oldRead after
  rw [formClock] at instant timing
  exact ⟨[.host he], kept, instant, timing, rfl, after, evOk⟩

#print axioms observe_listener_ignored_segment

end TcpLayerTopHandshakeArriveDispatch
