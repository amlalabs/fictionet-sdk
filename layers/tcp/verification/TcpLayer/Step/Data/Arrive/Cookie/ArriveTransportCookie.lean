import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Step.Data.Arrive.Cookie.QueuedStep

/-! # The first no-row exit, answered with a cookie

A segment from IP for which the first lookup (`find_for` on the host) finds
no row, on a host whose `cookie_overflow` queues a cookie <SYN,ACK> on the
clocked host: `take` answers `Cookie`, `arrive` answers `Done`, and the
relation holds with the log extended by the `cookieOwe` event
(`arrive_transport_cookie`). The relation-level work is `cookie_queued_step`;
this lemma reads the arrival (`Arriving`, its pair, its addresses) as
`arrive_transport_closed` does.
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

/-- The pair, IP layer and addresses of an arrival read off the native
ends of the segment. -/
theorem arrival_ends_facts (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (hnet_of : network_of srcA dstA = ok (some net)) (hends : ends_of net sp dp = ok ends)
    (arr : Arriving) (hsrc : arr.source = tcpToAddr srcA) (hdst : arr.destination = tcpToAddr dstA)
    (hpair_eq : arr.pair = ⟨⟨tcpToAddr dstA, UInt16.ofNat dp.val⟩, ⟨tcpToAddr srcA, UInt16.ofNat sp.val⟩⟩)
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net))) :
    arr.pair = endsToPair ends ∧
      network arr.pair = some (TcpSegmentRfc.netOf ends.network) ∧
      arr.destination = (match ends.network with
        | .V4 l _ => AddressesRoutes.Address.v4 l.bv
        | .V6 l _ => AddressesRoutes.Address.v6 l.bv) ∧
      arr.source = (match ends.network with
        | .V4 _ r => AddressesRoutes.Address.v4 r.bv
        | .V6 _ r => AddressesRoutes.Address.v6 r.bv) := by
  rw [TcpEffect.ends_of_eq] at hends
  have hnetp := hnet_pair (UInt16.ofNat sp.val) (UInt16.ofNat dp.val)
  rw [← hpair_eq] at hnetp
  cases srcA with
  | V4 a =>
    cases dstA with
    | V4 b =>
      simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
      subst hnet_of
      cases Library.ok_inj hends
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpair_eq]; simp only [endsToPair, tcpToAddr]
      · rw [hnetp]; rfl
      · rw [hdst]; rfl
      · rw [hsrc]; rfl
    | V6 _ => simp [TcpEffect.network_of_eq] at hnet_of
  | V6 a =>
    cases dstA with
    | V4 _ => simp [TcpEffect.network_of_eq] at hnet_of
    | V6 b =>
      simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
      subst hnet_of
      cases Library.ok_inj hends
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpair_eq]; simp only [endsToPair, tcpToAddr]
      · rw [hnetp]; rfl
      · rw [hdst]; rfl
      · rw [hsrc]; rfl

theorem arrive_transport_cookie {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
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
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (hcookie : ∀ (eff : U64) (s0 : Tcp M Bf Rn Rw Ow) (sg : arrive.Seg),
      Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) →
      TcpRowsEquiv mem s0 { s with clock := eff } →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      ∃ s2, cookie.Tcp.cookie_overflow mem s0 net decoded sg eff 0#u32 = ok (some .Cookie, s2)) :
    let b : Bl := .Upward (.Transport proto dg)
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ next events,
      (tcpTakes mem).arrive s now b = ok (.Done, next) ∧
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (.Cookie, next) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu next (l ++ events) (h ++ [.below b]) ∧
      form.At (form.clock l now) events ∧
      OnTime form l events (form.clock l now) (form.clock l now) := by
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := take_eq_take_general_of_phase1 now net bytes syns ce
    decoded seg hRel (fun _ _ hf _ => by rw [hfind] at hf; cases ok_inj hf) (TcpLayerTopHandshakeArriveDispatch.dueAck_of_none hfind) hrec_raw hseg_hdr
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
      exact ⟨n, hn⟩) hcnt0 hrow0_eq]; exact hfind
  obtain ⟨s2, hov⟩ := hcookie eff s0 sg hclk heq0_full hsg
  have hign_sg : syn_ignored sg.flags syns net = ok false := by rw [gfl]; exact hign
  have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
      else Tcp.take mem s net bytes syns now) = ok (.Cookie, s2) := by
    rw [htk_eq]
    exact TcpLayerTakeGeneral.of_run mem (.kept hclk0 hdec hsg hign_sg (.cookie hfind0 hov))
  have harr := htake_arr .Cookie s2 htake_ok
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
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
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
  obtain ⟨r, bs, hRel', hAt, hOT⟩ := TcpLayerStepCookieQueued.cookie_queued_step (s := s) (after := s0)
    (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    now eff net decoded sg arr hRel heff heq0_full hov
    (by simp [arr, hseg_hdr]) (by simp [arr, hseg_hdr]) (by simp [arr, hseg_hdr, gseq])
    (by simp [arr, hseg_hdr, gfl]) hrep
    (fun ends hends => arrival_ends_facts srcA dstA net _ _ ends hnet_of hends arr rfl rfl hpair_eq
      hnet_pair)
    hloc_eq hacc hdisc hno_match
    (fun _ _ _ => by simp [arr, CallsEv.below, tookBelow, answer, hbelow_eq])
    (fun _ _ _ => by simp [CallsEv.above, tookAbove, answer])
    (fun _ _ _ => by simp [CallsEv.up, ups, answer])
    (fun _ _ _ => by simp [CallsEv.down, downs, answer])
  exact ⟨s2, _, harr, htake_ok, hRel', hAt, hOT⟩

end TcpLayerTopHandshakeArriveDispatch
