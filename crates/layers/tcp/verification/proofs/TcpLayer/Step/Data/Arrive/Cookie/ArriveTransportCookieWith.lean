import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Step.Data.Arrive.Cookie.ArriveTransportCookie
import TcpLayer.Step.Data.Arrive.Cookie.HeldRel
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Step.Data.Arrive.Cookie.QueuedStepWith
import TcpLayer.Step.Data.Arrive.Cookie.HeldRelWith
import TcpLayer.Lemmas.Handshake.Specs.FreeOfSyn

/-! # The first no-row exit answered with a cookie or held, at a named witness

`arrive_transport_cookie_with` (a queued cookie <SYN,ACK>) and
`arrive_transport_cookie_held_with` (a held confirmation) keep the witness
`cs` of `s`: neither changes a row, so the take's host has the row table
of `s` and the witness holds of it with the log extended (`RowsSameAt`), at
any cookie key.

Both read the arrival at the device MTU: `cookie_overflow` is asked at the
device MTU, and the arrival (`Tcp.take` at `s.device_mtu`) is the general
path at that MTU on a host whose rows read as the clocked host's. `arrive_transport_cookie_general` and
`arrive_transport_cookie_held_general` state the general path from such a host
`s0`, so a take on a host reached by an earlier step (the second no-row exit,
after a tick) uses them too.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveDispatch

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type}

/-- `arrive_transport_cookie_with` on the general path at the device MTU, from a host `s0`
whose rows read as the clocked host's: the take there and the relation. -/
theorem arrive_transport_cookie_general {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s0 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (traffic : U8)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hclk : Tcp.step_clock mem s now = ok (eff, { s with clock := eff }))
    (heq0 : TcpRowsEquiv mem s0 { s with clock := eff })
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hrep : TcpSegmentRfc.Rep decoded.options seg.options)
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hcookie : ∀ (eff : U64) (s0 : Tcp M Bf Rn Rw Ow) (sg : arrive.Seg),
      Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) →
      TcpRowsEquiv mem s0 { s with clock := eff } →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      ∃ s2, cookie.Tcp.cookie_overflow mem s0 net decoded sg eff deviceMtu = ok (some .Cookie, s2))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (free : FreeToAnswer mem s (.Upward (.Transport proto dg)) := by assumption) :

    let b : Bl := .Upward (.Transport proto dg)
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ next events,
      TcpEffect.takeGeneral mem s0 net bytes syns traffic eff deviceMtu = ok (.Cookie, next) ∧
      TcpLayerTopArriveOver.RowsSameAt mem laws config key cookieKey deviceMtu s cs next (l ++ events)
        (h ++ [.below b]) ∧
      form.At (form.clock l now) events ∧
      OnTime form l events (form.clock l now) (form.clock l now) := by
  obtain ⟨eff', hclk', heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hclk')
  have heq0_full := heq0
  obtain ⟨ho0, hos0, hol0, hk0, ht0, hp0, hb0, hrep0, hadv0, hdm0, hda0, hclk0_eq, hcnt0, hrow0_eq, hgen0, hck0, hcsa0⟩ := heq0
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hclk0_eq
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, gseq, gack, gfl, -, -, gat, gtxt, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port = ok none := by
    rw [find_for_congr laws.rows (by
      obtain ⟨_, -, rows, -, -⟩ := hRel.witness
      obtain ⟨n, hn, -⟩ := rows.count_ok
      exact ⟨n, hn⟩) hcnt0 hrow0_eq]
    exact TcpLayerFindFor.find_for_same hfind rfl
  obtain ⟨s2, hov⟩ := hcookie eff s0 sg hclk heq0_full hsg
  have hign_sg : syn_ignored sg.flags syns net = ok false := by rw [gfl]; exact hign
  have htake_ok : TcpEffect.takeGeneral mem s0 net bytes syns traffic eff deviceMtu = ok (.Cookie, s2) := by
    exact TcpLayerTakeGeneral.of_run mem (.kept hclk0 hdec hsg hign_sg (.cookie hfind0 hov))
  let arr : HostForm.Arriving :=
    { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }
  have hrec_sw := received_swap (netOf net) (tcpOcts bytes.val) (.accept seg) hrec_raw
  have hacc : arr.Accepted := ⟨netSwap (netOf net), hnet_pair _ _, by rwa [hbytes_eq]⟩
  obtain ⟨syns', hsyns', hign_rfc⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg (by rw [hseg_hdr, gfl])
  rw [hsyns] at hsyns'; obtain rfl := ok_inj hsyns'
  rw [gfl, hign] at hign_rfc
  have hdisc_false : TcpProtoSpec.discardsSyn arr.arrival = false := by
    have h1 : TcpProtoSpec.discardsSyn
        ({ segment := seg
           broadcastDestination :=
             (match dg.delivery with | .Unicast => false | _ => true) ||
               (netSwap (netOf net)).localGroup
           sourceValid :=
             (match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
               !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : TcpProtoSpec.Arrival) = false := by
      cases net <;> exact (ok_inj hign_rfc).symm
    rw [netOf_source_of_network hnet_of] at h1
    simpa [discardsSyn, HostForm.Arriving.arrival, arr, hbcast_eq, hsrcv_eq] using h1
  have notGroup : discardsBroadcast arr.arrival = false := hnot_broadcast
  have hdisc : TcpProtoSpec.Lookup.discardsIngress arr.arrival = false := by
    simp [TcpProtoSpec.Lookup.discardsIngress, hdisc_false, notGroup]
  have hpair_eq : arr.pair =
      ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arr, hseg_hdr]
  have hno_match : ∀ cs,
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l →
      arr.pair ∉ (held cs (toHostLog l)).tcbs ∧
      ∀ w ∈ (held cs (toHostLog l)).listening, ¬ w.takes arr.pair := by
    intro cs hreads hrows
    obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
    obtain ⟨res, hres, -, hnone⟩ := find_for_spec laws.rows s n_cnt hcnt net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres; obtain rfl := ok_inj hres
    constructor
    · intro hmem
      obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads hrows arr.pair).mp hmem
      rw [hpair_eq] at hpeq
      exact (hnone rfl j rj hsj).1
        ((matchesPeerConn_iff_endsToPair rj srcA dstA net _ _ hnet_of).mpr ⟨hft, hpeq⟩)
    · intro w hw htk
      obtain ⟨j, rj, hsj, hlis, hweq⟩ := (mem_held_listening_iff hreads hrows w).mp hw
      rw [← hweq, hpair_eq] at htk
      exact (hnone rfl j rj hsj).2
        ((matchesPeerListen_iff_takes rj srcA dstA net _ _ hnet_of).mpr ⟨hlis, htk⟩)
  obtain ⟨_, r, bs, hRel', hAt, hOT⟩ := TcpLayerStepCookieQueued.cookie_queued_step_with (s := s) (after := s0)
    (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    now eff net decoded sg arr hRel heff heq0_full hov
    (by simp [arr, hseg_hdr]) (by simp [arr, hseg_hdr]) (by simp [arr, hseg_hdr, gseq])
    (by simp [arr, hseg_hdr, gfl]) hrep
    (fun ends hends => arrival_ends_facts srcA dstA net _ _ ends hnet_of hends arr rfl rfl hpair_eq
      hnet_pair)
    hloc_eq hacc hdisc hno_match
    (fun _ _ _ _ => by simp [arr, CallsEv.below, tookBelow, answer, hbelow_eq])
    (fun _ _ _ _ => by simp [CallsEv.above, tookAbove, answer])
    (fun _ _ _ _ => by simp [CallsEv.up, ups, answer])
    (fun _ _ _ _ => by simp [CallsEv.down, downs, answer]) hreads hrows hnb hdue free.shut
    fun syn ends named => free.none_owed addresses hnet_of data hdec gfl syn named
  exact ⟨s2, _, htake_ok, hRel', hAt, hOT⟩


/-- A segment answered with a cookie <SYN,ACK>: the take's host keeps the
row table of `s` and the witness (`RowsSameAt`). -/
theorem arrive_transport_cookie_with {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (traffic : U8)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hrep : TcpSegmentRfc.Rep decoded.options seg.options)
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take mem s net bytes syns traffic now s.device_mtu = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (hcookie : ∀ (eff : U64) (s0 : Tcp M Bf Rn Rw Ow) (sg : arrive.Seg),
      Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) →
      TcpRowsEquiv mem s0 { s with clock := eff } →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      ∃ s2, cookie.Tcp.cookie_overflow mem s0 net decoded sg eff deviceMtu = ok (some .Cookie, s2))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (free : FreeToAnswer mem s (.Upward (.Transport proto dg)) := by assumption) :
    let b : Bl := .Upward (.Transport proto dg)
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ next events,
      Tcp.arrive_ready mem s now b = ok (.Done, next) ∧
      Tcp.take mem s net bytes syns traffic now s.device_mtu = ok (.Cookie, next) ∧
      TcpLayerTopArriveOver.RowsSameAt mem laws config key cookieKey deviceMtu s cs next (l ++ events)
        (h ++ [.below b]) ∧
      form.At (form.clock l now) events ∧
      OnTime form l events (form.clock l now) (form.clock l now) := by
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_none now net bytes syns traffic
    decoded seg hRel hfind hrec_raw hseg_hdr
  obtain ⟨next, events, taken, rest⟩ := arrive_transport_cookie_general now eff proto dg srcA dstA
    net bytes syns traffic segIn decoded seg hRel hclk heq0 addresses data hnet_of hdec hsyns hign hfind hrec_raw
    hseg_hdr hrep hbytes_eq hloc_eq hnot_broadcast hbcast_eq hsrcv_eq hnet_pair hbelow_eq hcookie
    hreads hrows hnb hdue
  have took := htk_eq.trans taken
  rw [← hRel.clock_inv.device_mtu_eq] at took
  exact ⟨next, events, htake_arr _ _ took, took, rest⟩

end TcpLayerTopHandshakeArriveDispatch

namespace TcpLayerStepCookieHeld

open TcpLayerTopHandshakeArriveDispatch

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- `arrive_transport_cookie_held_with` on the general path at the device MTU, from a host `s0`
whose rows read as the clocked host's: the take there and the relation. -/
theorem arrive_transport_cookie_held_general {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s0 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (traffic : U8)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hclk : Tcp.step_clock mem s now = ok (eff, { s with clock := eff }))
    (heq0 : TcpRowsEquiv mem s0 { s with clock := eff })
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hheld : ∀ (eff : U64) (s0 : Tcp M Bf Rn Rw Ow) (sg : arrive.Seg),
      Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) →
      TcpRowsEquiv mem s0 { s with clock := eff } →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      ∃ s2, cookie.Tcp.cookie_overflow mem s0 net decoded sg eff deviceMtu = ok (some .Dropped, s2))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :

    let b : Bl := .Upward (.Transport proto dg)
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ next events,
      TcpEffect.takeGeneral mem s0 net bytes syns traffic eff deviceMtu = ok (.Dropped, next) ∧
      TcpLayerTopArriveOver.RowsSameAt mem laws config key cookieKey deviceMtu s cs next (l ++ events)
        (h ++ [.below b]) ∧
      form.At (form.clock l now) events ∧
      OnTime form l events (form.clock l now) (form.clock l now) := by
  intro b form
  obtain ⟨eff', hclk', heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj hclk')
  have heq0_full := heq0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hclk0_eq, hcnt0, hrow0_eq, -, -, -⟩ := heq0
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hclk0_eq
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, -, -, gfl, -, -, -, -, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok none := by
    rw [find_for_congr laws.rows (by
      obtain ⟨_, -, rows, -, -⟩ := hRel.witness
      obtain ⟨n, hn, -⟩ := rows.count_ok
      exact ⟨n, hn⟩) hcnt0 hrow0_eq]
    exact TcpLayerFindFor.find_for_same hfind rfl
  -- `take`'s host: held, unchanged.
  obtain ⟨s2, hov⟩ := hheld eff s0 sg hclk heq0_full hsg
  obtain ⟨hs2, -⟩ := overflow_dropped hov
  rw [hs2] at hov
  have hign_sg : syn_ignored sg.flags syns net = ok false := by rw [gfl]; exact hign
  have htake_ok : TcpEffect.takeGeneral mem s0 net bytes syns traffic eff deviceMtu = ok (.Dropped, s0) := by
    exact TcpLayerTakeGeneral.of_run mem (.kept hclk0 hdec hsg hign_sg (.cookie hfind0 hov))
  -- The relation on the clocked host, then on `take`'s host.
  obtain ⟨sA, hovA⟩ := hheld eff { s with clock := eff } sg hclk
    (tcpRowsEquiv_refl mem _) hsg
  have hfindA : Tcp.find_for mem { s with clock := eff } net decoded.fields.source_port
      decoded.fields.destination_port = ok none :=
    TcpLayerFindFor.find_for_same hfind rfl
  obtain ⟨-, ⟨rel, -, -, reads', rows', nb', due'⟩, atTime, onTime⟩ :=
    arrive_cookie_held_rel_with now eff proto dg srcA dstA net bytes syns segIn decoded seg sg hRel heff
      hnet_of hsg hsyns hign hrec_raw hseg_hdr hbytes_eq hloc_eq hnot_broadcast hbcast_eq hsrcv_eq
      hnet_pair hbelow_eq hfindA hovA hreads hrows hnb hdue
  obtain ⟨rel0, rows0, nb0, due0⟩ := tcpTopRel_of_rowsEquiv_with heq0_full rel rows' nb' due'
  exact ⟨s0, _, htake_ok, ⟨rel0, hcnt0, hrow0_eq, reads', rows0, nb0, due0⟩, atTime, onTime⟩


/-- A held cookie confirmation: the take's host keeps
the row table of `s` and the witness (`RowsSameAt`). -/
theorem arrive_transport_cookie_held_with {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (traffic : U8)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take mem s net bytes syns traffic now s.device_mtu = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (hheld : ∀ (eff : U64) (s0 : Tcp M Bf Rn Rw Ow) (sg : arrive.Seg),
      Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) →
      TcpRowsEquiv mem s0 { s with clock := eff } →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      ∃ s2, cookie.Tcp.cookie_overflow mem s0 net decoded sg eff deviceMtu = ok (some .Dropped, s2))
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    let b : Bl := .Upward (.Transport proto dg)
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ next events,
      Tcp.arrive_ready mem s now b = ok (.Done, next) ∧
      Tcp.take mem s net bytes syns traffic now s.device_mtu = ok (.Dropped, next) ∧
      TcpLayerTopArriveOver.RowsSameAt mem laws config key cookieKey deviceMtu s cs next (l ++ events)
        (h ++ [.below b]) ∧
      form.At (form.clock l now) events ∧
      OnTime form l events (form.clock l now) (form.clock l now) := by
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_none now net bytes syns traffic
    decoded seg hRel hfind hrec_raw hseg_hdr
  obtain ⟨next, events, taken, rest⟩ := arrive_transport_cookie_held_general now eff proto dg srcA
    dstA net bytes syns traffic segIn decoded seg hRel hclk heq0 hnet_of hdec hsyns hign hfind hrec_raw
    hseg_hdr hbytes_eq hloc_eq hnot_broadcast hbcast_eq hsrcv_eq hnet_pair hbelow_eq hheld hreads
    hrows hnb hdue
  have took := htk_eq.trans taken
  rw [← hRel.clock_inv.device_mtu_eq] at took
  exact ⟨next, events, htake_arr _ _ took, took, rest⟩

end TcpLayerStepCookieHeld

#print axioms TcpLayerTopHandshakeArriveDispatch.arrive_transport_cookie_with
#print axioms TcpLayerStepCookieHeld.arrive_transport_cookie_held_with
