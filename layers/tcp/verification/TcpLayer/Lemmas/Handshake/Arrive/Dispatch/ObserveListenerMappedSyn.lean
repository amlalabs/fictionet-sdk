import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ObserveListenerIgnoredSegment
import TcpLayer.Effect.Tcp.MappedSource

/-! # A listener drops a SYN from an IPv4-mapped IPv6 source

A lone SYN from `::ffff:0:0/96` (`TcpEffect.mappedOf net = true`) is dropped
by a selected listener with no reply (`lib.rs` `listen_with_mtu`, as Linux's
`tcp_v6_conn_request`): the host clocks to `eff`, writes the listener back with
`now := eff`, and nothing else changes. In the host form this is
`HostEv.dropped t a .mappedSyn`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

namespace TcpLayerTopHandshakeArriveDispatch

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The native mapped check reads the IP source as the host form's `mappedSource`. -/
theorem mappedSource_of_network {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} (network : network_of src dst = ok (some net))
    (mapped : TcpEffect.mappedOf net = true) : mappedSource (tcpToAddr src) = true := by
  rw [← netOf_source_of_network network]
  cases net with
  | V4 _ _ => simp [TcpEffect.mappedOf] at mapped
  | V6 source destination =>
    simp only [TcpEffect.mappedOf, decide_eq_true_eq] at mapped
    simp only [netOf, Network.localAddress, mappedSource, decide_eq_true_eq]
    rw [← mapped, Nat.shiftRight_eq_div_pow]
    rfl

/-- A listener that takes the pair drops a lone SYN from a mapped peer
(`HostEv.dropped t a .mappedSyn`). The only changes are the host clock `eff`
and the listener's `now := eff`. -/
theorem observe_listener_mapped_syn {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {index : Usize} {row : conn.Conn Bf Rn} {finalRows : Rw}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {arr : HostForm.Arriving}
    (related : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (selected : SlotSome mem s index row) (listens : row.state = .Listen)
    (sameCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count finalRows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (rowsRead : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row finalRows j =
      if j = index then ok (some { row with now := eff })
      else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (networkEq : network_of src dst = ok (some net))
    (takes : ListenerTakes mem s row net decoded.fields.source_port decoded.fields.destination_port)
    (pair : arr.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩)
    (source : arr.source = tcpToAddr src)
    (localAddress : arr.s.ip.localAddress = arr.destination)
    (accepted : arr.Accepted)
    (eligible : (discardsBroadcast arr.arrival || discardsSyn arr.arrival) = false)
    (lone : arr.seg.header.flags.syn = true ∧ arr.seg.header.flags.ack = false ∧
      arr.seg.header.flags.rst = false ∧ arr.seg.header.flags.fin = false)
    (mapped : TcpEffect.mappedOf net = true)
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment arr.source arr.destination arr.s)) :
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let final := { s with
      clock := eff
      rows := finalRows
      reports_owed := row.reports.pending || s.reports_owed }
    ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ es) (h ++ [.below (.Upward (.Transport proto dg))]) ∧
      form.At eff.val es ∧ OnTime form l es eff.val eff.val ∧
      (es = [.host (.dropped (form.clock l now) arr .mappedSyn)] ∧
        TcpTopRel mem laws config key cookieKey deviceMtu { s with clock := eff } (l ++ es) (h ++ [.below (.Upward (.Transport proto dg))]) ∧
        ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
          RowsInv mem laws config key cookieKey deviceMtu s cs l →
          EvOk (tcpLocalConfigOf config.receive_bytes deviceMtu key).mmsSAtOpen cs (toHostLog l)
            (.dropped (form.clock l now) arr .mappedSyn) true
            ((tcpCookieTags cookieKey).map fun tag => ⟨tag, (tcpLocalConfigOf config.receive_bytes deviceMtu key).mmsR⟩)) := by
  let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let awaits : Lookup.Awaits AddressesRoutes.Address :=
    ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
  let he : HostEv Msg := .dropped (form.clock l now) arr .mappedSyn
  have formClock : form.clock l now = eff.val := by
    unfold form Rfc.clock
    rw [← related.clock_inv.clock_eq, heff, Nat.max_comm]
  have oldRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows index = ok (some row) := by
    obtain ⟨_, _, _, read⟩ := selected
    exact read
  have evOk : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l →
      EvOk (tcpLocalConfigOf config.receive_bytes deviceMtu key).mmsSAtOpen cs (toHostLog l) he true
        ((tcpCookieTags cookieKey).map fun tag => ⟨tag, (tcpLocalConfigOf config.receive_bytes deviceMtu key).mmsR⟩) :=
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
      exact ⟨localAddress, accepted, lone.1, lone.2.1, lone.2.2.1, lone.2.2.2,
        by rw [source]; exact mappedSource_of_network networkEq mapped,
        .inl ⟨awaits, eligible, free, listed, taken⟩⟩
  obtain ⟨after, instant, timing⟩ := step_host_non_conn_with_rec
    (xs := [.below (.Upward (.Transport proto dg))])
    now eff he related heff (fun _ _ bad => by unfold he at bad; cases bad)
    rfl rfl
    evOk
    (fun _ _ _ bad => by unfold he at bad; cases bad)
    (by simp [he, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, below])
    (by simp [he, CallsEv.above, HostEv.above, tookAbove])
    (by simp [he, CallsEv.up, HostEv.up, ups])
    (by simp [he, CallsEv.down, HostEv.down, downs])
  have reports : (row.reports.pending || s.reports_owed) = s.reports_owed := by
    cases hostReports : s.reports_owed
    · rw [related.host_queue.reports_owed_sound hostReports index row selected]
      rfl
    · exact Bool.or_true _
  have kept := replace_listen_row_now_rel (s := s) (s_b := { s with clock := eff })
    (s_a := { s with
      clock := eff
      rows := finalRows
      reports_owed := row.reports.pending || s.reports_owed })
    index eff row listens rfl rfl rfl rfl rfl reports rfl rfl rfl rfl rfl sameCount rfl
    (fun j other => by rw [rowsRead j, ite_eq_right other]) (by rw [rowsRead index, ite_eq_left rfl]) oldRead after
  rw [formClock] at instant timing
  exact ⟨[.host he], kept, instant, timing, rfl, after, evOk⟩

end TcpLayerTopHandshakeArriveDispatch
