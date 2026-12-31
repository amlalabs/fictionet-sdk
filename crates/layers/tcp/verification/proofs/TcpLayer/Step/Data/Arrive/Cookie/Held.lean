import TcpLayer.Effect.Cookie.CookieOverflow
import TcpLayer.Effect.Tcp.MappedSource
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
* `take_general_cookie_held`, `take_general_cookie_held_gone`: `takeGeneral`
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
    s2 = s ∧
      ((∃ (codec : cookie.CookieCodec) (at_ : Usize) (ends : conn.Ends) (mss : U16) (isn : U32),
        s.cookies = some codec ∧
        Tcp.persistent_listener_slot mem s network decoded.fields.destination_port = ok (some at_) ∧
        ends_of network decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
        TcpEffect.Cookie.synOnly seg ≠ arrive.SYN ∧
        cookie.Tcp.cookie_of mem s ends seg now = ok (some (mss, isn))) ∨
      (∃ (codec : cookie.CookieCodec) (at_ : Usize) (ends : conn.Ends),
        s.cookies = some codec ∧
        Tcp.persistent_listener_slot mem s network decoded.fields.destination_port = ok (some at_) ∧
        ends_of network decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
        TcpEffect.Cookie.synOnly seg = arrive.SYN ∧
        mapped_source network = ok true)) := by
  cases (TcpEffect.Cookie.cookie_overflow_effect mem s network decoded seg now mtu _).mp h with
  | held keyed slot endsOf notSyn cookie =>
    exact ⟨rfl, .inl ⟨_, _, _, _, _, keyed, slot, endsOf, notSyn, cookie⟩⟩
  | mapped keyed slot endsOf syn isMapped =>
    exact ⟨rfl, .inr ⟨_, _, _, keyed, slot, endsOf, syn, isMapped⟩⟩

/-- A held confirmation: `takeGeneral` answers `Dropped`, and the host is
what the clock step made it. -/
theorem take_general_cookie_held {mem : memory.Memory M Bf Rn Rw Ow}
    {s s1 s2 : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {traffic : U8} {now eff : U64} {mtu : U32}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    (clock : Tcp.step_clock mem s now = ok (eff, s1))
    (decode : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (keep : syn_ignored sg.flags syns network = ok false)
    (find : Tcp.find_for mem s1 network decoded.fields.source_port
      decoded.fields.destination_port = ok none)
    (overflow : cookie.Tcp.cookie_overflow mem s1 network decoded sg eff mtu =
      ok (some .Dropped, s2)) :
    TcpEffect.takeGeneral mem s network bytes syns traffic now mtu = ok (.Dropped, s1) := by
  obtain ⟨rfl, -⟩ := overflow_dropped overflow
  exact TcpLayerTakeGeneral.of_run mem (.kept clock decode seg keep (.cookie find overflow))

/-- A held confirmation at the other no-row exit: the tick closed the row the
first lookup found, the second lookup on the host `after` found nothing, and
`takeGeneral` answers `Dropped` with `after`. -/
theorem take_general_cookie_held_gone {mem : memory.Memory M Bf Rn Rw Ow}
    {s s1 after s2 : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {traffic : U8} {now eff : U64} {mtu : U32} {at_ : Usize}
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
    TcpEffect.takeGeneral mem s network bytes syns traffic now mtu = ok (.Dropped, after) := by
  obtain ⟨rfl, -⟩ := overflow_dropped overflow
  exact TcpLayerTakeGeneral.of_run mem
    (.kept clock decode seg keep (.goneCookie find tick findAgain overflow))

/-- The host form's rule for a held confirmation (`HostForm.EvOk (.cookieHeld
t a)`): the segment arrived for this host's address and decodes, is not
discarded at ingress, no TCB and no record in LISTEN takes its pair (what
`find_for` answering none reads as, `hnt` and `hnl`), a live connection's
passive OPEN keeps its port (`persistent_slot_kept`), and it confirms a
cookie of the form's tag at `t`, the host's clock after the call
(`confirms_of_validate`). -/
theorem cookieHeld_evOk {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookies : Option Cookie.Tag}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      cookies)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (sg : arrive.Seg) (eff : U64) (codec : cookie.CookieCodec) {at_ : Usize} {mss : U16} {isn : U32}
    (hends : ends_of net sp dp = ok ends)
    (hslot : Tcp.persistent_listener_slot mem s net dp = ok (some at_))
    (hkeyed : s.cookies = some codec)
    (hcookie : cookie.Tcp.cookie_of mem s ends sg eff = ok (some (mss, isn)))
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
    (dropSynFin : Bool) (mmsR unset : Nat) :
    EvOk (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsSAtOpen cs (toHostLog l) (.cookieHeld t arr) dropSynFin
      (some ⟨tcpCookieTag codec.key, mmsR, unset⟩) := by
  have kept : ∃ k ∈ kept cs (toHostLog l), k.takes arr.pair := by
    rcases TcpLayerDispatch.persistent_slot_kept hR hRows net sp dp ends hends hslot with
      k | ⟨lw, mem_lw, takes⟩
    · rw [hpair]; exact k
    · exact absurd (hpair ▸ takes) (hnl lw mem_lw)
  have confirms : ∃ irs, Cookie.confirms (tcpCookieTag codec.key) (TcpSegmentRfc.netOf ends.network) t
      arr.seg = some (mss.val, irs) := by
    cases (TcpEffect.Cookie.cookie_of_effect mem s ends sg eff _).mp hcookie with
    | validated sent flags fresh keyed validate =>
      rw [hkeyed] at keyed
      cases Option.some.inj keyed
      rw [ht]
      exact ⟨arr.seg.header.seq - 1,
        TcpLayerCookieTag.confirms_of_validate codec ends arr.seg sg.seq sg.ack sg.flags eff mss
          hsrc hdst hseq hack hfl flags validate⟩
    | probed sent flags fresh keyed miss hit =>
      rw [hkeyed] at keyed
      cases Option.some.inj keyed
      rw [ht]
      exact ⟨arr.seg.header.seq,
        TcpLayerCookieTag.confirms_of_validate_probe codec ends arr.seg sg.seq sg.ack sg.flags eff mss
          hsrc hdst hseq hack hfl flags miss hit⟩
  obtain ⟨_, hconf⟩ := confirms
  exact ⟨hloc, hacc, hdisc, hnt, hnl, kept, ⟨tcpCookieTag codec.key, mmsR, unset⟩,
    TcpSegmentRfc.netOf ends.network, rfl, hnet, by rw [hconf]; rfl⟩

/-- The host form's rule for a bare `<SYN>` from an IPv4-mapped IPv6 source
dropped on the cookie-overflow path (`HostForm.EvOk (.dropped t arr .mappedSyn)`). -/
theorem cookieMapped_evOk {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookies : Option Cookie.Tag}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      cookies)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (sg : arrive.Seg) (codec : cookie.CookieCodec) {at_ : Usize}
    (hends : ends_of net sp dp = ok ends)
    (hslot : Tcp.persistent_listener_slot mem s net dp = ok (some at_))
    (hsyn : TcpEffect.Cookie.synOnly sg = arrive.SYN)
    (arr : Arriving) (t : Nat)
    (hpair : arr.pair = endsToPair ends)
    (hfl : arr.seg.header.flags = Flags.ofNat sg.flags.val)
    (hmapped : mappedSource arr.source = true)
    (hloc : arr.s.ip.localAddress = arr.destination) (hacc : arr.Accepted)
    (hdisc : discardsIngress arr.arrival = false)
    (hnt : arr.pair ∉ (held cs (toHostLog l)).tcbs)
    (hnl : ∀ w ∈ (held cs (toHostLog l)).listening, ¬ w.takes arr.pair)
    (dropSynFin : Bool) (mmsR unset : Nat) :
    EvOk (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsSAtOpen cs (toHostLog l)
      (.dropped t arr .mappedSyn) dropSynFin (some ⟨tcpCookieTag codec.key, mmsR, unset⟩) := by
  have kept : ∃ k ∈ kept cs (toHostLog l), k.takes arr.pair := by
    rcases TcpLayerDispatch.persistent_slot_kept hR hRows net sp dp ends hends hslot with
      k | ⟨lw, mem_lw, takes⟩
    · rw [hpair]; exact k
    · exact absurd (hpair ▸ takes) (hnl lw mem_lw)
  have hval : sg.flags.val &&& 23 = 2 := by
    have h := congrArg UScalar.val hsyn
    simp only [TcpEffect.Cookie.synOnly, arrive.SYN_eq, arrive.ACK_eq, arrive.RST_eq, arrive.FIN_eq] at h
    simpa using h
  have hflags : arr.seg.header.flags.syn = true ∧ arr.seg.header.flags.ack = false ∧
      arr.seg.header.flags.rst = false ∧ arr.seg.header.flags.fin = false := by
    rw [hfl]
    simp only [Flags.ofNat]
    have h1 := congrArg (·.testBit 1) hval
    have h4 := congrArg (·.testBit 4) hval
    have h2 := congrArg (·.testBit 2) hval
    have h0 := congrArg (·.testBit 0) hval
    simp only [Nat.testBit_and] at h1 h4 h2 h0
    exact ⟨by simpa [show Nat.testBit 23 1 = true by decide, show Nat.testBit 2 1 = true by decide] using h1,
      by simpa [show Nat.testBit 23 4 = true by decide, show Nat.testBit 2 4 = false by decide] using h4,
      by simpa [show Nat.testBit 23 2 = true by decide, show Nat.testBit 2 2 = false by decide] using h2,
      by simpa [show Nat.testBit 23 0 = true by decide, show Nat.testBit 2 0 = false by decide] using h0⟩
  exact ⟨hloc, hacc, hflags.1, hflags.2.1, hflags.2.2.1, hflags.2.2.2, hmapped,
    Or.inr ⟨rfl, hdisc, hnt, hnl, kept⟩⟩

end TcpLayerStepCookieHeld
