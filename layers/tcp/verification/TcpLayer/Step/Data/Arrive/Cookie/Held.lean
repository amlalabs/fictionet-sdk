import TcpLayer.Effect.Cookie.CookieOverflow
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Dispatch.PersistentSlot

/-! # A held cookie confirmation (RFC 4987 §3.6)

A segment that no row takes, on a host with a cookie key, for a port a live
connection keeps from its passive OPEN, that is not a bare <SYN> and that
confirms a cookie the host sent (`cookie_of` answers an MSS), is dropped:
nothing is sent, and the host is left as it was but for its clock
(`Tcp::cookie_overflow`, outcome `held`). The host form logs it as
`HostEv.cookieHeld t a` (deviation 6 of `rfc/tcp/DEVIATIONS.md`: "A valid
confirmation with no record in LISTEN is dropped silently").

* `overflow_dropped`: `cookie_overflow` answers `Dropped` only as `held`,
  and then the host is unchanged.
* `take_general_cookie_held`, `take_general_cookie_held_gone`: `take_general`
  then answers `Dropped` with the host the second lookup ran on (the clocked
  host, or the host the tick left after closing the found row).
* `cookieHeld_evOk`: the host form's rule for the event
  (`HostForm.EvOk (.cookieHeld t a)`) holds at the time of the call, for any
  connection logs the host's records read as (`HostReads`) and the rows match
  (`RowsInv`), with the form's tag `tcpCookieTag` of the host's key.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerCookieTag (tcpCookieTag)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerStepCookieHeld

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- `cookie_overflow` answers `Dropped` only for a valid confirmation, not a
bare <SYN>, for a kept port on a host with a key; the host is unchanged. -/
theorem overflow_dropped {mem : memory.Memory M Bf Rn Rw Ow} {s s2 : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {now : U64} {mtu : U32}
    (h : cookie.Tcp.cookie_overflow mem s network decoded seg now mtu = ok (some .Dropped, s2)) :
    s2 = s ∧ ∃ (codec : cookie.CookieCodec) (at_ : Usize) (ends : conn.Ends) (mss : U16),
      s.cookies = some codec ∧
      Tcp.persistent_listener_slot mem s network decoded.fields.destination_port = ok (some at_) ∧
      ends_of network decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      TcpEffect.Cookie.synOnly seg ≠ arrive.SYN ∧
      cookie.Tcp.cookie_of mem s ends seg now = ok (some mss) := by
  cases (TcpEffect.Cookie.cookie_overflow_effect mem s network decoded seg now mtu _).mp h with
  | held keyed slot endsOf notSyn cookie => exact ⟨rfl, _, _, _, _, keyed, slot, endsOf, notSyn, cookie⟩

/-- A held confirmation: `take_general` answers `Dropped`, and the host is
what the clock step made it. -/
theorem take_general_cookie_held {mem : memory.Memory M Bf Rn Rw Ow}
    {s s1 s2 : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {ce : Bool} {now eff : U64} {mtu : U32}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (clock : Tcp.step_clock mem s now = ok (eff, s1))
    (decode : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (keep : syn_ignored sg.flags syns network = ok false)
    (find : Tcp.find_for mem s1 network decoded.fields.source_port
      decoded.fields.destination_port = ok none)
    (overflow : cookie.Tcp.cookie_overflow mem s1 network decoded sg eff mtu =
      ok (some .Dropped, s2)) :
    Tcp.take_general_with_mtu mem s network bytes syns ce now mtu = ok (.Dropped, s1) := by
  obtain ⟨rfl, -⟩ := overflow_dropped overflow
  exact TcpLayerTakeGeneral.of_run_with_mtu mem (.kept clock decode seg keep (.cookie find overflow))

/-- A held confirmation at the other no-row exit: the tick closed the row the
first lookup found, the second lookup on the host `after` found nothing, and
`take_general` answers `Dropped` with `after`. -/
theorem take_general_cookie_held_gone {mem : memory.Memory M Bf Rn Rw Ow}
    {s s1 after s2 : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {ce : Bool} {now eff : U64} {mtu : U32} {at_ : Usize}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (clock : Tcp.step_clock mem s now = ok (eff, s1))
    (decode : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (keep : syn_ignored sg.flags syns network = ok false)
    (find : Tcp.find_for mem s1 network decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (true, after))
    (findAgain : Tcp.find_for mem after network decoded.fields.source_port
      decoded.fields.destination_port = ok none)
    (overflow : cookie.Tcp.cookie_overflow mem after network decoded sg eff mtu =
      ok (some .Dropped, s2)) :
    Tcp.take_general_with_mtu mem s network bytes syns ce now mtu = ok (.Dropped, after) := by
  obtain ⟨rfl, -⟩ := overflow_dropped overflow
  exact TcpLayerTakeGeneral.of_run_with_mtu mem
    (.kept clock decode seg keep (.goneCookie find tick findAgain overflow))

/-- The host form's rule for a held confirmation (`HostForm.EvOk (.cookieHeld
t a)`): the segment arrived for this host's address and decodes, is not
discarded at ingress, no TCB and no record in LISTEN takes its pair (what
`find_for` answering none reads as, `hnt` and `hnl`), a live connection's
passive OPEN keeps its port (`persistent_slot_kept`), and it confirms a
cookie of the form's tag at `t`, the host's clock after the call
(`confirms_of_validate`). -/
theorem cookieHeld_evOk {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {cookies : Option Cookie.Tag}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      cookies)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (sg : arrive.Seg) (eff : U64) (codec : cookie.CookieCodec) {at_ : Usize} {mss : U16}
    (hends : ends_of net sp dp = ok ends)
    (hslot : Tcp.persistent_listener_slot mem s net dp = ok (some at_))
    (hkeyed : s.cookies = some codec)
    (hcookie : cookie.Tcp.cookie_of mem s ends sg eff = ok (some mss))
    (arr : Arriving) (t : Nat) (ht : t = eff.val)
    (hpair : arr.pair = endsToPair ends)
    (hnet : network arr.pair = some (TcpSegmentRfc.netOf ends.network))
    (hsrc : arr.seg.header.srcPort = UInt16.ofNat ends.remote_port.val)
    (hdst : arr.seg.header.dstPort = UInt16.ofNat ends.local_port.val)
    (hseq : arr.seg.header.seq = UInt32.ofNat sg.seq.val)
    (hack : arr.seg.header.ack = UInt32.ofNat sg.ack.val)
    (hfl : arr.seg.header.flags = Flags.ofNat sg.flags.val)
    (hloc : arr.s.ip.localAddress = arr.destination) (hacc : arr.Accepted)
    (hdisc : discardsIngress arr.arrival = false)
    (hnt : arr.pair ∉ (held cs (toHostLog l)).tcbs)
    (hnl : ∀ w ∈ (held cs (toHostLog l)).listening, ¬ w.takes arr.pair)
    (dropSynFin : Bool) (mmsR : Nat) :
    EvOk (tcpLocalConfigOf config.receive_bytes deviceMtu key).mmsSAtOpen cs (toHostLog l) (.cookieHeld t arr) dropSynFin
      (some ⟨tcpCookieTag codec.key, mmsR⟩) := by
  have kept : ∃ k ∈ kept cs (toHostLog l), k.takes arr.pair := by
    rcases TcpLayerDispatch.persistent_slot_kept hR hRows net sp dp ends hends hslot with
      k | ⟨lw, mem_lw, takes⟩
    · rw [hpair]; exact k
    · exact absurd (hpair ▸ takes) (hnl lw mem_lw)
  have confirms : Cookie.confirms (tcpCookieTag codec.key) (TcpSegmentRfc.netOf ends.network) t
      arr.seg = some mss.val := by
    cases (TcpEffect.Cookie.cookie_of_effect mem s ends sg eff _).mp hcookie with
    | validated sent flags fresh keyed validate =>
      rw [hkeyed] at keyed
      cases Option.some.inj keyed
      rw [ht]
      exact TcpLayerCookieTag.confirms_of_validate codec ends arr.seg sg.seq sg.ack sg.flags eff mss
        hsrc hdst hseq hack hfl flags validate
  exact ⟨hloc, hacc, hdisc, hnt, hnl, kept, ⟨tcpCookieTag codec.key, mmsR⟩,
    TcpSegmentRfc.netOf ends.network, rfl, hnet, by rw [confirms]; rfl⟩

end TcpLayerStepCookieHeld
