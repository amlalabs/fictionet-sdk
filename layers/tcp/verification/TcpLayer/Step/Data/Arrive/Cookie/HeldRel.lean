import TcpLayer.Step.Data.Arrive.Cookie.Held
import TcpLayer.Lemmas.Cookie.SlotCongr
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.StepHostNonConnWithRec
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.ListenRules
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Host.SendOfOwedOk

/-! # A held cookie confirmation, over the relation (RFC 4987 §3.6)

The step starts where `take_general`'s second lookup found nothing: on the
host `B` the relation holds of, clocked to `eff`, `find_for` answers none and
`cookie_overflow` answers `Dropped` (`held`). Both no-row exits of
`take_general` reach it: the plain one (`B` the host before the call) and the
one after the tick closed the row the first lookup found (`B` the host the
tick left, already at `eff`). Nothing is sent and the host is only clocked;
the log gains `HostEv.cookieHeld t a` at the call's time.

The host form's rule for the event is read at the relation's own reading
(`step_host_non_conn_with_rec`): no TCB and no record in LISTEN takes the pair
(the second lookup), a live passive connection keeps the port
(`persistent_slot_kept`), and the segment confirms a cookie of the key's tag
(`cookieHeld_evOk`). The key is the relation's (`cookie_key_sync`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeArriveBase TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerStepCookieHeld

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The cookie key of a relation whose host has a codec is that codec's key. -/
theorem cookieKey_of_codec {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {codec : cookie.CookieCodec}
    (clock : ClockInv mem laws config key cookieKey deviceMtu s l) (keyed : s.cookies = some codec) :
    cookieKey = some codec.key := by
  have sync := clock.cookie_key_sync
  rw [keyed] at sync
  cases cookieKey with
  | none => cases sync
  | some k =>
    simp only [tcpCodecs, Option.some.injEq] at sync
    subst sync
    rfl

/-- **A held confirmation, over the relation**, from the second lookup that
found nothing on the host `B` clocked to `eff`. -/
theorem arrive_cookie_held_rel {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {B : Tcp M Bf Rn Rw Ow} {L : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment) (sg : arrive.Seg)
    {s2 : Tcp M Bf Rn Rw Ow}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu B L h)
    (heff : eff.val = max B.clock.val (callTime now))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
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
    (hfind : Tcp.find_for mem { B with clock := eff } net decoded.fields.source_port
      decoded.fields.destination_port = ok none)
    (hover : cookie.Tcp.cookie_overflow mem { B with clock := eff } net decoded sg eff deviceMtu =
      ok (some .Dropped, s2)) :
    let arr : HostForm.Arriving :=
      { source := tcpToAddr srcA, destination := tcpToAddr dstA, s := segIn, seg := seg }
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := form.clock L now
    let ev : HostForm.HostEv Msg :=
      if TcpEffect.Cookie.synOnly sg = arrive.SYN then .dropped t arr .mappedSyn else .cookieHeld t arr
    s2 = { B with clock := eff } ∧
    TcpTopRel mem laws config key cookieKey deviceMtu { B with clock := eff } (L ++ [.host ev])
      (h ++ (.below (.Upward (.Transport proto dg)) :: answer .Done)) ∧
    form.At t [.host ev] ∧
    OnTime form L [.host ev] t t := by
  intro arr form t ev
  obtain ⟨same, hdrop⟩ := overflow_dropped hover
  have hcommon : ∃ (codec : cookie.CookieCodec) (at_ : Usize) (ends : conn.Ends),
      B.cookies = some codec ∧
      Tcp.persistent_listener_slot mem B net decoded.fields.destination_port = ok (some at_) ∧
      ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      ((TcpEffect.Cookie.synOnly sg ≠ arrive.SYN ∧
          ∃ mss isn, cookie.Tcp.cookie_of mem B ends sg eff = ok (some (mss, isn))) ∨
        (TcpEffect.Cookie.synOnly sg = arrive.SYN ∧ mapped_source net = ok true)) := by
    rcases hdrop with ⟨codec, at_, ends, mss, isn, keyed, slot, hends, notSyn, cookieRun⟩ |
      ⟨codec, at_, ends, keyed, slot, hends, syn, isMapped⟩
    · exact ⟨codec, at_, ends, keyed,
        TcpLayerCookieCongr.persistent_listener_slot_congr (s1 := { B with clock := eff }) (s2 := B)
          rfl (fun _ => rfl) slot, hends,
        Or.inl ⟨notSyn, mss, isn, TcpLayerCookieCongr.cookie_of_congr (s1 := { B with clock := eff }) (s2 := B)
          rfl rfl cookieRun⟩⟩
    · exact ⟨codec, at_, ends, keyed,
        TcpLayerCookieCongr.persistent_listener_slot_congr (s1 := { B with clock := eff }) (s2 := B)
          rfl (fun _ => rfl) slot, hends, Or.inr ⟨syn, isMapped⟩⟩
  obtain ⟨codec, at_, ends, keyedB, slotB, hends, hbranch⟩ := hcommon
  have keyIs : cookieKey = some codec.key := cookieKey_of_codec hRel.clock_inv keyedB
  -- The call's time is `eff`.
  have hteff : t = eff.val := by
    show max (callTime now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest L) = eff.val
    rw [heff, ← hRel.clock_inv.clock_eq, Nat.max_comm]
  -- The segment and its pair.
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg', hsg', gseq, gack, gfl, -, -, -, -, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  rw [hsg] at hsg'
  obtain rfl := TcpLayerScoreboard.ok_inj hsg'
  obtain ⟨ends', hends', hel, her, hen⟩ :=
    ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  rw [hends] at hends'
  obtain rfl := TcpLayerScoreboard.ok_inj hends'
  have hpair_eq : arr.pair =
      ⟨⟨tcpToAddr dstA, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr srcA, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arr, hseg_hdr]
  have hpair : arr.pair = endsToPair ends := by
    rw [hpair_eq]
    cases srcA with
    | V4 a =>
      cases dstA with
      | V4 b =>
        simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
        subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
      | V6 _ => simp [TcpEffect.network_of_eq] at hnet_of
    | V6 a =>
      cases dstA with
      | V4 _ => simp [TcpEffect.network_of_eq] at hnet_of
      | V6 b =>
        simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
        subst hnet_of; simp only [endsToPair, hen, hel, her, tcpToAddr]
  have hnetEnds : TcpSegmentRfc.netOf ends.network = netSwap (netOf net) := by
    rw [hen]; cases net <;> rfl
  have hnet : HostForm.network arr.pair = some (TcpSegmentRfc.netOf ends.network) := by
    rw [hnetEnds, hpair_eq]; exact hnet_pair _ _
  have hrec_sw := received_swap (netOf net) (tcpOcts bytes.val) (.accept seg) hrec_raw
  have hacc : arr.Accepted := ⟨netSwap (netOf net), hnet_pair _ _, by rwa [hbytes_eq]⟩
  obtain ⟨syns', hsyns', hign_rfc⟩ :=
    TcpLayerHost.syn_ignored_rfc dg net sg.flags seg (by rw [hseg_hdr, gfl])
  rw [hsyns] at hsyns'; obtain rfl := TcpLayerScoreboard.ok_inj hsyns'
  rw [gfl, hign] at hign_rfc
  have hdisc_syn : TcpProtoSpec.discardsSyn arr.arrival = false := by
    have h1 : TcpProtoSpec.discardsSyn
        ({ segment := seg
           broadcastDestination :=
             (match dg.delivery with | .Unicast => false | _ => true) ||
               (netSwap (netOf net)).localGroup
           sourceValid :=
             (match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
               !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : TcpProtoSpec.Arrival) = false := by
      cases net <;> exact (TcpLayerScoreboard.ok_inj hign_rfc).symm
    rw [netOf_source_of_network hnet_of] at h1
    simpa [discardsSyn, HostForm.Arriving.arrival, arr, hbcast_eq, hsrcv_eq] using h1
  have hdisc : TcpProtoSpec.Lookup.discardsIngress arr.arrival = false := by
    have group : TcpProtoSpec.discardsBroadcast arr.arrival = false := hnot_broadcast
    simp [TcpProtoSpec.Lookup.discardsIngress, group, hdisc_syn]
  -- No TCB and no record in LISTEN takes the pair, at the relation's reading.
  have hno_match : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog L) cs
        (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu B cs L →
      arr.pair ∉ (held cs (toHostLog L)).tcbs ∧
      ∀ w ∈ (held cs (toHostLog L)).listening, ¬ w.takes arr.pair := by
    intro cs hreads hrows
    obtain ⟨n_cnt, hcnt, -⟩ := hrows.count_ok
    obtain ⟨res, hres, -, hnone⟩ := find_for_spec laws.rows { B with clock := eff } n_cnt hcnt net
      decoded.fields.source_port decoded.fields.destination_port
    rw [hfind] at hres; obtain rfl := TcpLayerScoreboard.ok_inj hres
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
  refine ⟨same, ?_⟩
  have step := step_host_non_conn_with_rec
    (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    now eff ev hRel heff
    (fun _ _ hc => by dsimp only [ev] at hc; split at hc <;> cases hc)
    (by dsimp only [ev]; split <;> rfl)
    (by dsimp only [ev]; split <;> rfl)
    (fun cs hreads hrows => by
      obtain ⟨hnt, hnl⟩ := hno_match cs hreads hrows
      rcases hbranch with ⟨notSyn, mss, isn, cookieB⟩ | ⟨syn, isMapped⟩
      · have hev : ev = .cookieHeld t arr := by dsimp only [ev]; rw [ite_eq_right notSyn]
        rw [hev]
        have okEv := cookieHeld_evOk hreads hrows net decoded.fields.source_port
          decoded.fields.destination_port ends sg eff codec hends slotB keyedB cookieB arr t hteff hpair
          hnet (by dsimp only [arr]; rw [hseg_hdr, her]) (by dsimp only [arr]; rw [hseg_hdr, hel])
          (by dsimp only [arr]; rw [hseg_hdr, gseq]) (by dsimp only [arr]; rw [hseg_hdr, gack])
          (by dsimp only [arr]; rw [hseg_hdr, gfl]) hloc_eq hacc hdisc hnt hnl true
          (tcpLocalConfigOf config.receive_bytes deviceMtu key).mmsR
        subst keyIs
        exact okEv
      · have hev : ev = .dropped t arr .mappedSyn := by dsimp only [ev]; rw [ite_eq_left syn]
        rw [hev]
        have hmapped : mappedSource arr.source = true := by
          rw [TcpEffect.mapped_source_eq] at isMapped
          have hm := TcpLayerScoreboard.ok_inj isMapped
          dsimp only [arr]
          rw [← netOf_source_of_network hnet_of]
          cases net with
          | V4 _ _ => simp [TcpEffect.mappedOf] at hm
          | V6 source destination =>
            simp only [TcpEffect.mappedOf, decide_eq_true_eq] at hm
            simp only [netOf, Network.localAddress, mappedSource, decide_eq_true_eq]
            rw [← hm, Nat.shiftRight_eq_div_pow]
            rfl
        have okEv := cookieMapped_evOk hreads hrows net decoded.fields.source_port
          decoded.fields.destination_port ends sg codec hends slotB syn arr t hpair
          (by dsimp only [arr]; rw [hseg_hdr, gfl]) hmapped hloc_eq hacc hdisc hnt hnl true
          (tcpLocalConfigOf config.receive_bytes deviceMtu key).mmsR
        subst keyIs
        exact okEv)
    (fun _ _ _ hc => by dsimp only [ev] at hc; split at hc <;> cases hc)
    (by dsimp only [ev]; split <;> simp [arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, hbelow_eq])
    (by dsimp only [ev]; split <;> simp [CallsEv.above, HostEv.above, tookAbove, answer])
    (by dsimp only [ev]; split <;> simp [CallsEv.up, HostEv.up, ups, answer])
    (by dsimp only [ev]; split <;> simp [CallsEv.down, HostEv.down, downs, answer])
  exact step

end TcpLayerStepCookieHeld
