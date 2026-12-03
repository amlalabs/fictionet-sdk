import FictionetLayerUdp
import CodecMeaning.Copy
import UdpDatagram
import Udp.Facts.HostSpec
import UdpLayerSend
import UdpRing

/-! # The UDP layer against `rfc/udp`

The top theorems of `layers/udp` (`fictionet-layer-udp`), each stated as the
translated Rust (`FictionetLayerUdp`) meeting `rfc/udp` (`UdpProtoSpec`,
`UdpHostSpec`) directly. The maps between translated values and the spec's
are written inside each statement through the scoped notations below, which
leave no constant behind. Both pass the RFC acceptance test
(`Acceptance.lean`).

The layer is generic in its storage: `M` and `P` hold a queue's entries and
octets, `R` the sockets. The statements hold for every instance that reads
back what it was given (`lawful`: `as_ref` and `as_mut` see one slice, and a
slice of that length written back through `as_mut` is what `as_ref` then
gives) and every `Rows` whose `row` and `row_mut` see the same socket.

* `take_rfc` (receive; `arrive` hands `take` the datagram of an
  `Upward::Transport`, `arrive_eq`). The layer's host is `rfc/udp`'s host
  with no receive settings (`{}`: no application asked to discard datagrams
  without a checksum, no zero-checksum tunnel port), whose receive ports are
  the bound sockets (port not zero, the socket's local address or every one,
  and the remote it filters on, if any), and in which a socket with a queued datagram has
  one waiting (`State.Waiting`). For every datagram IP hands up
  (`Datagram<&[u8]>` of `interfaces/datagrams`, its addresses and octets read
  in its packet by `addresses` and `datagram`, IP's verdicts and specific
  destination in its fields), `take` does what `ArrivalAllowed` allows:
  - it drops (`Done`, layer unchanged) exactly the datagrams the wire rules
    discard and never accept: a short header, a Length below eight or past
    the octets, a nonzero checksum that does not match, a zero checksum over
    IPv6, and a source RFC 1122 3.2.1.3 and 4.1.3.6 make invalid
    (`InvalidSource`: broadcast, multicast, a directed broadcast, loopback
    from outside);
  - when the datagram is acceptable and no receive port takes it, matching
    sockets against IP's specific destination (RFC 1122 3.2.1.3, 4.1.3.5) and
    the remote a socket filters on (RFC 8085 5), it
    refuses (`Refused`, handing the datagram back for IP to answer with Port
    Unreachable) exactly when RFC 1122 3.2.2 and RFC 4443 2.4 (e) allow an
    ICMP error (`ArrivalRecommended ... (.unclaimed true)`), and otherwise
    drops it silently (`ArrivalRecommended ... (.unclaimed false)`);
  - otherwise it gives the datagram to the first socket that takes it:
    `deliver` with the IP options IP handed up (RFC 1122 4.1.3.2), the
    queue then holding exactly those options then the datagram's data, its
    destination as `local`, its source as `remote`, its source port (zero
    for none, `replyPort`), its specific destination and whether it carried a
    checksum, appended at the back, or, when that
    socket's queue has no room, `lost`, which `rfc/udp` allows only for a
    receive buffer that still holds data the application has not received
    (RFC 8085 5).
* `send_rfc` (send). `prepare` drops, from the fronts of the send queues
  it reaches, exactly the datagrams it may not send, each one whose source
  `source_ok` refuses or for which `rfc/udp`'s `SendFits` fails (RFC 768,
  RFC 791 3.1, RFC 8200 3, RFC 1122 3.3.3, with the layer's `MMS_S`); then it
  gives none exactly when every send queue is empty, or the first datagram
  of the next socket with one (round robin from `turn`). Its SEND asks IP for
  protocol 17 with the TOS and TTL the entry carries, to the entry's
  `remote`, from the interface's address of that
  family (not zero, not a group address, so `SourceOk`, RFC 1122 4.1.3.6,
  holds for a host that has it), and its length is that of the datagram
  `rfc/udp`'s `layout` makes of the queued data, the entry's Source Port and
  its destination port, which
  fits (`SendFits`). `emit` on an output of that length writes exactly that
  datagram with the Checksum field `transmittedChecksum (computedChecksum A
  ...)` over the addresses `A` it gave IP: never zero, never omitted, and an
  allowed encoding (`Udp.Encodes`).

What the statements assume, beyond the storage reading back:
* What IP hands up (`hends`, `hbin`, `hbytes`, `haddr`, `hfacts`): the
  arrival `rfc/udp` reads is the record: its addresses and octets those
  `addresses` and `datagram` read, its verdicts on the source and the
  destination, the link frame's addressing and the specific destination
  those of the record's fields. IP's own consistency of the specific
  destination with the arrival interface (`Udp.IpDelivery`, RFC 1122
  3.2.1.3: an IP-layer rule).
* The IP options are the record's (`hopt`, `optionsOf`): the octets of its
  packet after the fixed IPv4 or IPv6 header up to the datagram.
* Each receive queue has at least one entry and room for this datagram's
  options and the largest data (65527 octets): `rfc/udp` allows a loss only
  when the receive buffer still holds data, so an empty queue must take any
  datagram. With a smaller arena `take` drops a datagram into an empty
  queue, which `rfc/udp` does not allow.
* Each queued datagram to send lies inside its queue's octets and is a send
  (`Entry::Outbound`, `txInv`).
* The receive queue positions stay within `usize`.

Not covered here: IP options on a send (the shared `IpSend<(), ()>` carries
none), the SHOULD to log a zero IPv6 checksum discard, ICMP errors, and the
API calls (`Udp::call`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

set_option quotPrecheck false in
/-- The spec's octets for translated octets: the same bits. -/
scoped notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-! ## Octets and addresses -/

theorem octs_inj {l l' : List U8} (h : octs l = octs l') : l = l' := by
  have hf : Function.Injective (fun b : U8 => (⟨b.bv⟩ : UInt8)) := by
    intro x y hxy
    have h := congrArg UInt8.toBitVec hxy
    cases x; cases y
    simp_all
  exact List.map_injective_iff.mpr hf h

theorem octs_length (l : List U8) : (octs l).length = l.length := List.length_map ..

theorem ok_of_spec' {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- Core's address, as octets. -/
def addrOcts : fictionet_core.addresses.Address → List UInt8
  | .V4 x => octs x.val
  | .V6 x => octs x.val

theorem array_ext {n : Usize} {x y : Std.Array U8 n} (h : octs x.val = octs y.val) : x = y :=
  Std.Array.ext _ _ (octs_inj h)

theorem addrOcts_inj {x y : fictionet_core.addresses.Address} (h : addrOcts x = addrOcts y) :
    x = y := by
  cases x <;> cases y <;> simp only [addrOcts] at h
  · rw [array_ext h]
  · have := congrArg List.length h; simp at this
  · have := congrArg List.length h; simp at this
  · rw [array_ext h]

/-- Two translated addresses are the spec's IP addresses: one family, the
same octets. -/
def SameIp : fictionet_core.addresses.Address → fictionet_core.addresses.Address → Udp.IpAddrs →
    Prop
  | .V4 s, .V4 d, .v4 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
  | .V6 s, .V6 d, .v6 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
  | _, _, _ => False

/-- A socket's local address's octets. -/
def localOcts (o : Option fictionet_core.addresses.Address) : Option (List UInt8) :=
  o.map addrOcts

theorem sameIp_dst {s d : fictionet_core.addresses.Address} {A : Udp.IpAddrs}
    (h : SameIp s d A) : A.dst = addrOcts d := by
  match s, d, A, h with
  | .V4 _, .V4 _, .v4 _ _ _ _, ⟨_, hd⟩ => exact hd.symm
  | .V6 _, .V6 _, .v6 _ _ _ _, ⟨_, hd⟩ => exact hd.symm

theorem v4_index (a : Std.Array U8 4#usize) :
    ∃ x0 x1 x2 x3, a.val = [x0, x1, x2, x3] ∧ Array.index_usize a 0#usize = ok x0 ∧
      Array.index_usize a 1#usize = ok x1 ∧ Array.index_usize a 2#usize = ok x2 ∧
      Array.index_usize a 3#usize = ok x3 := by
  have hl : a.val.length = 4 := by simp
  obtain ⟨x0, x1, x2, x3, he⟩ : ∃ x0 x1 x2 x3, a.val = [x0, x1, x2, x3] := by
    match a.val, hl with
    | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
  have ix : ∀ (k : Usize) (h : k.val < 4), Array.index_usize a k = ok (a.val[k.val]'(by omega)) :=
    fun k h => by
      obtain ⟨v, hv, hvv⟩ := ok_of_spec' (Array.index_usize_spec a k (by simp; omega))
      rw [hv, hvv]
  refine ⟨x0, x1, x2, x3, he, ?_, ?_, ?_, ?_⟩ <;>
  · rw [ix _ (by decide)]
    simp [he]

theorem u128_from_inj {x y : Std.Array U8 16#usize}
    (h : core.num.U128.from_be_bytes x = core.num.U128.from_be_bytes y) : x = y := by
  have hv := congrArg UScalar.val h
  rw [CodecMeaning.u128_from_be_bytes, CodecMeaning.u128_from_be_bytes] at hv
  have hx := Wire.beBytes_beNat x.val
  have hy := Wire.beBytes_beNat y.val
  have lx : x.val.length = 16 := by simp
  have ly : y.val.length = 16 := by simp
  rw [lx] at hx
  rw [ly] at hy
  apply Std.Array.ext
  rw [← hx, ← hy, hv]

theorem bound_to_spec (a : Option fictionet_core.addresses.Address)
    (d : fictionet_core.addresses.Address) :
    ∃ b, bound_to a d = ok b ∧ (b = true ↔ (a = none ∨ localOcts a = some (addrOcts d))) := by
  unfold bound_to
  rcases a with _ | ⟨x⟩ | ⟨x⟩ <;> rcases d with ⟨y⟩ | ⟨y⟩
  · exact ⟨true, rfl, by simp⟩
  · exact ⟨true, rfl, by simp⟩
  · obtain ⟨x0, x1, x2, x3, hx, h0, h1, h2, h3⟩ := v4_index x
    obtain ⟨y0, y1, y2, y3, hy, g0, g1, g2, g3⟩ := v4_index y
    refine ⟨_, by simp only [h0, h1, h2, h3, g0, g1, g2, g3, bind_ok]; rfl, ?_⟩
    simp only [localOcts, addrOcts, Option.map_some, Option.some.injEq, reduceCtorEq, false_or,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨e0, e1⟩, e2⟩, e3⟩
      rw [hx, hy, e0, e1, e2, e3]
    · intro e
      have := octs_inj e
      rw [hx, hy] at this
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨e0, e1, e2, e3⟩ := this
      exact ⟨⟨⟨e0, e1⟩, e2⟩, e3⟩
  · refine ⟨false, rfl, ?_⟩
    simp only [localOcts, addrOcts, Option.map_some, Option.some.injEq, reduceCtorEq, false_or,
      Bool.false_eq_true, false_iff]
    intro h; have := congrArg List.length h; simp at this
  · refine ⟨false, rfl, ?_⟩
    simp only [localOcts, addrOcts, Option.map_some, Option.some.injEq, reduceCtorEq, false_or,
      Bool.false_eq_true, false_iff]
    intro h; have := congrArg List.length h; simp at this
  · refine ⟨_, by simp only [lift, bind_ok]; rfl, ?_⟩
    simp only [localOcts, addrOcts, Option.map_some, Option.some.injEq, reduceCtorEq, false_or,
      decide_eq_true_eq]
    exact ⟨fun h => by rw [u128_from_inj h], fun h => by rw [array_ext h]⟩

set_option quotPrecheck false in
/-- The translated addresses are the spec's (as in `UdpDatagram`). -/
scoped notation:max "same " a:max addrs:max =>
  match (generalizing := false) a, addrs with
  | fictionet_proto_udp.datagram.Addresses.V4 s d, Udp.IpAddrs.v4 s' d' _ _ =>
      octs s.val = s' ∧ octs d.val = d'
  | fictionet_proto_udp.datagram.Addresses.V6 s d, Udp.IpAddrs.v6 s' d' _ _ =>
      octs s.val = s' ∧ octs d.val = d'
  | _, _ => False

theorem udp_addresses_spec (src dst : fictionet_core.addresses.Address) (A : Udp.IpAddrs)
    (h : SameIp src dst A) : ∃ x, udp_addresses src dst = ok (some x) ∧ same x A := by
  unfold udp_addresses
  match src, dst, A, h with
  | .V4 s, .V4 d, .v4 _ _ _ _, ⟨hs, hd⟩ => exact ⟨.V4 s d, rfl, hs, hd⟩
  | .V6 s, .V6 d, .v6 _ _ _ _, ⟨hs, hd⟩ => exact ⟨.V6 s d, rfl, hs, hd⟩

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-! ## The checksum check -/

/-- An octet moved up eight bits. -/
theorem shift8 (x : U16) (hx : x.val < 256) :
    ∃ z : U16, x <<< 8#i32 = ok z ∧ z.val = x.val * 256 := by
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec (U16.ShiftLeft_IScalar_spec x 8#i32 (by decide) (by decide))
  refine ⟨z, hz, ?_⟩
  rw [hzv]
  simp only [show (8#i32).toNat = 8 from rfl, Nat.shiftLeft_eq, U16.size]
  have : x.val * 2 ^ 8 < 2 ^ U16.numBits := by simp [U16.numBits]; omega
  rw [Nat.mod_eq_of_lt this]
  rfl

/-- The low octet joined under a shifted high one. -/
theorem or_low (z : U16) (lo : U8) (n : Nat) (hz : z.val = n * 256) :
    (z ||| core.convert.num.FromU16U8.from lo).val = n * 256 + lo.val := by
  have hlo : lo.val < 256 := by scalar_tac
  rw [UScalar.val_or, hz, core.convert.num.FromU16U8.from_val_eq]
  have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (by simpa using hlo) n
  rw [Nat.shiftLeft_eq] at this
  simp only [show (2 : Nat) ^ 8 = 256 from rfl] at this
  omega

theorem be16_val (b6 b7 : U8) : Udp.be16 ⟨b6.bv⟩ ⟨b7.bv⟩ = b6.val * 256 + b7.val := by
  show Wire.beNat (Udp.toWire (octs [b6, b7])) = _
  rw [UdpDatagram.toWire_octs]
  simp [Wire.beNat]

/-- `checksum_ok` on a datagram's octets: a nonzero Checksum field is the
one a sender places for these addresses, or the field is zero and the
addresses are IPv4. -/
theorem checksum_ok_spec (src dst : fictionet_core.addresses.Address) (A : Udp.IpAddrs)
    (hA : SameIp src dst A) (o : Slice U8) (h8 : Udp.headerLen ≤ o.length) (H : Udp.Header)
    (hp : Udp.parseHeader (octs o.val) = some H) :
    ∃ c, checksum_ok src dst o = ok c ∧
      (c = true ↔ ((H.checksum ≠ Udp.noChecksum ∧
          H.checksum = Udp.transmittedChecksum (Udp.computedChecksum A (octs o.val))) ∨
        (H.checksum = Udp.noChecksum ∧ A.isV6 = false))) := by
  have h8' : 8 ≤ o.val.length := h8
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, hl⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 rest, o.val = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest := by
    match o.val, h8' with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ =>
      exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩
  have hH : H.checksum = b6.val * 256 + b7.val := by
    rw [hl] at hp
    simp only [List.map_cons, Udp.parseHeader, Option.some.injEq] at hp
    rw [← hp]
    exact be16_val b6 b7
  have i6 : Slice.index_usize o 6#usize = ok b6 := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hl]
    rfl
  have i7 : Slice.index_usize o 7#usize = ok b7 := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hl]
    rfl
  have hb6 : (core.convert.num.FromU16U8.from b6).val < 256 := by
    rw [core.convert.num.FromU16U8.from_val_eq]; scalar_tac
  obtain ⟨z, hz, hzv⟩ := shift8 _ hb6
  rw [core.convert.num.FromU16U8.from_val_eq] at hzv
  have hf := or_low z b7 b6.val hzv
  unfold checksum_ok
  simp only [i6, i7, lift, bind_ok, hz]
  by_cases h0 : (z ||| core.convert.num.FromU16U8.from b7) = 0#u16
  · have hv : H.checksum = 0 := by
      have := congrArg UScalar.val h0
      rw [hf] at this
      simp at this
      omega
    simp only [h0, ↓reduceIte]
    match src, dst, A, hA with
    | .V4 _, .V4 _, .v4 _ _ _ _, _ =>
      refine ⟨true, rfl, ?_⟩
      simp [hv, Udp.noChecksum, Udp.IpAddrs.isV6]
    | .V6 _, .V6 _, .v6 _ _ _ _, _ =>
      refine ⟨false, rfl, ?_⟩
      simp [hv, Udp.noChecksum, Udp.IpAddrs.isV6]
  · have hv : H.checksum ≠ 0 := by
      intro e
      apply h0
      apply UScalar.eq_of_val_eq
      rw [hf]
      simp
      omega
    simp only [h0, ↓reduceIte]
    obtain ⟨x, hx, hsame⟩ := udp_addresses_spec src dst A hA
    simp only [hx, bind_ok]
    obtain ⟨c, hc, hiff⟩ := ok_of_spec (UdpDatagram.verify_spec x A hsame o h8)
    refine ⟨c, hc, ?_⟩
    rw [hiff]
    constructor
    · intro hall
      exact Or.inl ⟨hv, hall H hp⟩
    · rintro (⟨-, e⟩ | ⟨e, -⟩)
      · intro H' hH'
        rw [hp] at hH'
        cases hH'
        exact e
      · exact absurd e hv

/-! ## What IP hands up, in `rfc/udp`'s terms -/

/-- The arrival's IP header addresses are the translated ones. -/
def FromIp (src dst : fictionet_core.addresses.Address) (a : Udp.Host.Arrival) : Prop :=
  match src, dst with
  | .V4 s, .V4 d => a.source = octs s.val ∧ a.destination = octs d.val
  | .V6 s, .V6 d => a.source = octs s.val ∧ a.destination = octs d.val
  | _, _ => False

theorem arrival_ctx (src dst : fictionet_core.addresses.Address) (a : Udp.Host.Arrival)
    (h : FromIp src dst a) :
    ∃ A, SameIp src dst A ∧ a.ctx {} = some (a.ctxAt {} A) := by
  unfold Udp.Host.Arrival.ctx Udp.Host.Arrival.addrs Udp.Host.ipAddrsOf
  match src, dst, h with
  | .V4 s, .V4 d, ⟨hs, hd⟩ =>
    have l1 : a.source.length = 4 := by rw [hs]; simp
    have l2 : a.destination.length = 4 := by rw [hd]; simp
    refine ⟨.v4 a.source a.destination l1 l2, ⟨hs.symm, hd.symm⟩, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true ⟨l1, l2⟩)]
    rfl
  | .V6 s, .V6 d, ⟨hs, hd⟩ =>
    have l1 : a.source.length = 16 := by rw [hs]; simp
    have l2 : a.destination.length = 16 := by rw [hd]; simp
    refine ⟨.v6 a.source a.destination l1 l2, ⟨hs.symm, hd.symm⟩, ?_⟩
    rw [dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true ⟨l1, l2⟩)]
    rfl

set_option quotPrecheck false in
/-- The spec's header for a translated header: its four fields read big-endian. -/
scoped notation:max "spec " h:max =>
  Udp.Header.mk (core.num.U16.from_be_bytes (fictionet_proto_udp.udp.Header.source h)).val
    (core.num.U16.from_be_bytes (fictionet_proto_udp.udp.Header.destination h)).val
    (core.num.U16.from_be_bytes (fictionet_proto_udp.udp.Header.length h)).val
    (core.num.U16.from_be_bytes (fictionet_proto_udp.udp.Header.checksum h)).val

theorem no_tunnel (port : Nat) : ¬ Udp.TunnelEnabled Udp.noTunnelPorts port := by
  simp [Udp.TunnelEnabled, Udp.TunnelPorts.modeAt, Udp.noTunnelPorts]

/-- A datagram whose header the receive rules find, with no acceptable
reading, is one the rules discard for some reason. -/
theorem verdict (ctx : Udp.RecvCtx) (src dst : fictionet_core.addresses.Address)
    (hA : SameIp src dst ctx.addrs)
    (hr : ctx.refuseNoChecksum = false) (ht : ctx.tunnelPorts = Udp.noTunnelPorts) (octets : Slice U8) :
    ∃ r, fictionet_proto_udp.datagram.read octets = ok r ∧
      match r with
      | .Err _ => (∀ D, ¬ Udp.Receive ctx (octs octets.val) (.accept D)) ∧
          ∃ e, Udp.RejectAllowed ctx (octs octets.val) e
      | .Ok d => d.octets.length ≤ octets.length ∧
          Udp.parseHeader (octs octets.val) = some (spec d.header) ∧
          Udp.LengthOk (octs octets.val) (spec d.header) ∧
          octs d.octets.val = Udp.datagramBytes (octs octets.val) (spec d.header) ∧
          ∀ o : Slice U8, o.val = d.octets.val → ∃ c, checksum_ok src dst o = ok c ∧
            (c = false → (∀ D, ¬ Udp.Receive ctx (octs octets.val) (.accept D)) ∧
              ∃ e, Udp.RejectAllowed ctx (octs octets.val) e) ∧
            (c = true → ctx.sourceInvalid = false →
              (∀ e, ¬ Udp.RejectAllowed ctx (octs octets.val) e) ∧
              ∀ D : Udp.Delivered, D.srcPort = Udp.replyPort (spec d.header).srcPort →
                D.dstPort = (spec d.header).dstPort →
                D.data = Udp.datagramData (octs octets.val) (spec d.header) →
                D.addrs = ctx.addrs →
                D.checksummed = (if (spec d.header).checksum = 0 then false else true) →
                D.specificDestination = ctx.specificDestination →
                Udp.SpecificDestinationValid ctx →
                Udp.Receive ctx (octs octets.val) (.accept D)) := by
  obtain ⟨r, hr', hm⟩ := UdpDatagram.read_rfc octets
  refine ⟨r, hr', ?_⟩
  rcases r with d | e
  · obtain ⟨hp, hlo, hoc, hdc⟩ := hm
    set H := spec d.header with hHdef
    have hlen : (octs d.octets.val).length = H.length := by
      rw [hoc, Udp.datagramBytes, List.length_take]
      exact Nat.min_eq_left hlo.2
    have hdlen : d.octets.length ≤ octets.length := by
      have := hlo.2
      rw [octs_length] at hlen this
      show d.octets.val.length ≤ octets.val.length
      omega
    refine ⟨hdlen, hp, hlo, hoc, fun o ho => ?_⟩
    have h8 : Udp.headerLen ≤ o.length := by
      have := hlo.1
      rw [octs_length] at hlen
      show Udp.headerLen ≤ o.val.length
      rw [ho]
      omega
    have hph : Udp.parseHeader (octs o.val) = some H := by
      rw [ho, hoc, Udp.datagramBytes, UdpDatagram.parseHeader_take _ _ hlo.1, hp]
    obtain ⟨c, hc, hiff⟩ := checksum_ok_spec src dst ctx.addrs hA o h8 H hph
    have hbytes : octs o.val = Udp.datagramBytes (octs octets.val) H := by rw [ho, hoc]
    have perm : ∀ port, Udp.ZeroChecksumPermitted ctx port ↔ ctx.addrs.isV6 = false := by
      intro port
      unfold Udp.ZeroChecksumPermitted
      rw [ht]
      simp only [no_tunnel, or_false]
    refine ⟨c, hc, fun hcf => ?_, fun hct hs => ?_⟩
    · have hnot : ¬ ((H.checksum ≠ Udp.noChecksum ∧
          H.checksum = Udp.transmittedChecksum (Udp.computedChecksum ctx.addrs (octs o.val))) ∨
          (H.checksum = Udp.noChecksum ∧ ctx.addrs.isV6 = false)) := by
        rw [← hiff, hcf]; simp
      refine ⟨?_, ?_⟩
      · rintro D ⟨h', hp', hl', -, hck, -⟩
        rw [hp] at hp'
        cases hp'
        apply hnot
        rcases hck with ⟨hz, hm', -⟩ | ⟨hz, hpm, -, -, -⟩
        · exact Or.inl ⟨hz, by rw [hbytes]; exact hm'⟩
        · exact Or.inr ⟨hz, (perm _).1 hpm⟩
      · by_cases hz : H.checksum = Udp.noChecksum
        · refine ⟨.zeroChecksumIPv6, H, hp, hz, fun hpm => hnot (Or.inr ⟨hz, (perm _).1 hpm⟩)⟩
        · refine ⟨.checksumMismatch, H, hp, hlo, hz, fun hm' => hnot (Or.inl ⟨hz, ?_⟩)⟩
          rw [hbytes]; exact hm'
    · have hyes := hiff.1 hct
      rw [hbytes] at hyes
      refine ⟨?_, ?_⟩
      · intro e he
        cases e with
        | truncatedHeader =>
          have : Udp.parseHeader (octs octets.val) = none := he
          rw [hp] at this; cases this
        | lengthBelowMinimum =>
          obtain ⟨h', hp', hl'⟩ := he
          rw [hp] at hp'; cases hp'; have := hlo.1; omega
        | lengthExceedsPayload =>
          obtain ⟨h', hp', hl'⟩ := he
          rw [hp] at hp'; cases hp'; have := hlo.2; omega
        | checksumMismatch =>
          obtain ⟨h', hp', -, hz, hm'⟩ := he
          rw [hp] at hp'; cases hp'
          rcases hyes with ⟨-, e⟩ | ⟨e, -⟩
          · exact hm' e
          · exact hz e
        | zeroChecksumIPv6 =>
          obtain ⟨h', hp', hz, hpm⟩ := he
          rw [hp] at hp'; cases hp'
          rcases hyes with ⟨hz', -⟩ | ⟨-, h6⟩
          · exact hz' hz
          · exact hpm ((perm _).2 h6)
        | zeroChecksumAddresses =>
          obtain ⟨h', hp', hz, -, hav⟩ := he
          rw [hp] at hp'; cases hp'
          rcases hyes with ⟨hz', -⟩ | ⟨-, h6⟩
          · exact hz' hz
          · exact hav (Or.inl h6)
        | noChecksumRefused =>
          obtain ⟨-, -, -, -, hrf⟩ := he
          simp [Udp.RefusesNoChecksum, hr] at hrf
        | invalidSource =>
          have : ctx.sourceInvalid = true := he
          rw [hs] at this; cases this
      · intro D h1 h2 h3 h4 h5 h6 h7
        refine ⟨H, hp, hlo, hs, ?_, h1, h2, h3, h4, h6, h7⟩
        rcases hyes with ⟨hz, hm'⟩ | ⟨hz, h6'⟩
        · refine Or.inl ⟨hz, hm', ?_⟩
          rw [h5]
          exact ite_eq_right_iff.mpr (fun h => absurd h hz)
        · refine Or.inr ⟨hz, (perm _).2 h6', Or.inl h6', ?_, ?_⟩
          · simp [Udp.RefusesNoChecksum, hr]
          · rw [h5]
            exact ite_eq_left_iff.mpr (fun h => absurd hz h)
  · obtain ⟨hno, hrej⟩ := hm
    refine ⟨?_, _, hrej ctx⟩
    rintro D ⟨h', hp', hl', -⟩
    exact hno ⟨h', hp', hl'⟩

/-! ## Finding the socket -/

/-- The host address of a socket's local address. -/
def toAddress : fictionet_core.addresses.Address → Udp.Host.Address
  | .V4 x => .v4 (octs x.val) (by simp)
  | .V6 x => .v6 (octs x.val) (by simp)

theorem toAddress_octets (o : Option fictionet_core.addresses.Address) :
    (o.map toAddress).map Udp.Host.Address.octets = localOcts o := by
  rcases o with _ | ⟨_⟩ | ⟨_⟩ <;> rfl

/-- The socket at row `j` takes a datagram to `port` at `dest` from `src`,
port `sport`. -/
def Takes {M P : Type} (s : Socket M P) (port : U16)
    (dest : Option fictionet_core.addresses.Address) (src : fictionet_core.addresses.Address)
    (sport : U16) : Prop :=
  s.port = port ∧ port ≠ 0#u16 ∧ takes s.address dest = ok true ∧
    from_remote s.remote src sport = ok true

/-- The remote a socket filters on, as the spec's receive port names it. -/
def remoteOf (r : Option (fictionet_core.addresses.Address × U16)) :
    Option (Udp.Host.Address × Nat) :=
  r.map (fun x => (toAddress x.1, x.2.val))

theorem from_remote_spec (r : Option (fictionet_core.addresses.Address × U16))
    (src : fictionet_core.addresses.Address) (sport : U16) :
    ∃ b, from_remote r src sport = ok b ∧
      (b = true ↔ (r = none ∨ ∃ a pt, r = some (a, pt) ∧ pt = sport ∧ sport ≠ 0#u16 ∧
        addrOcts a = addrOcts src)) := by
  unfold from_remote
  rcases r with _ | ⟨a, pt⟩
  · exact ⟨true, rfl, by simp⟩
  · obtain ⟨b, hb, hbv⟩ := bound_to_spec (some a) src
    refine ⟨decide (pt = sport) && sport != 0#u16 && b, by simp [hb], ?_⟩
    simp only [localOcts, Option.map_some, Option.some.injEq, reduceCtorEq, false_or] at hbv
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, hbv, reduceCtorEq,
      false_or, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨a, pt, ⟨rfl, rfl⟩, h1, h2, h3⟩
    · rintro ⟨a', pt', ⟨rfl, rfl⟩, h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩

theorem takes_spec (a o : Option fictionet_core.addresses.Address) :
    ∃ b, takes a o = ok b ∧ (b = true ↔ (a = none ∨ localOcts a = o.map addrOcts)) := by
  unfold takes
  rcases a with _ | x
  · exact ⟨true, rfl, by simp⟩
  · rcases o with _ | d
    · exact ⟨false, rfl, by simp [localOcts]⟩
    · obtain ⟨b, hb, hbv⟩ := bound_to_spec (some x) d
      exact ⟨b, hb, by rw [hbv]; simp⟩

theorem find_loop_spec {X M P R A : Type} (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList A) (BOOT : Result Bootstrap)
    (t : R) (port : U16) (dest : Option fictionet_core.addresses.Address)
    (src : fictionet_core.addresses.Address) (sport : U16) (count : Usize)
    (hrow : ∀ i, ∃ o, rowsI.row t i = ok o) :
    ∀ (k : Nat) (at' : Usize), count.val - at'.val = k →
      ∃ r, Udp.find_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R A) t port dest src sport count at' = ok r ∧
        match r with
        | some j => at'.val ≤ j.val ∧ j.val < count.val ∧
            ∃ s, rowsI.row t j = ok (some s) ∧ Takes s port dest src sport
        | none => ∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ∀ s,
            rowsI.row t j = ok (some s) → ¬ Takes s port dest src sport := by
  intro k
  induction k with
  | zero =>
    intro at' hk
    refine ⟨none, ?_, ?_⟩
    · rw [Udp.find_loop]
      have : ¬ at' < count := by scalar_tac
      simp only [this, ↓reduceIte]
    · intro j hj hj' s _ _
      omega
  | succ k ih =>
    intro at' hk
    have hlt : at' < count := by scalar_tac
    obtain ⟨o, ho⟩ := hrow at'
    obtain ⟨at1, hat1, hat1v⟩ : ∃ at1 : Usize, at' + 1#usize = ok at1 ∧ at1.val = at'.val + 1 := by
      have := Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac)
      obtain ⟨v, hv, hvv⟩ := ok_of_spec this
      exact ⟨v, hv, by simpa using hvv⟩
    obtain ⟨r, hr, hm⟩ := ih at1 (by omega)
    have tail : ∀ s, rowsI.row t at' = ok (some s) → ¬ Takes s port dest src sport →
        ∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ∀ s',
          rowsI.row t j = ok (some s') → (∀ j : Usize, at1.val ≤ j.val → j.val < count.val → ∀ s,
            rowsI.row t j = ok (some s) → ¬ Takes s port dest src sport) →
            ¬ Takes s' port dest src sport := by
      intro s hs hn j hj hj' s' hs' hall
      by_cases e : j.val = at'.val
      · have : j = at' := UScalar.eq_of_val_eq e
        subst this
        rw [hs] at hs'
        simp only [Result.ok.injEq, Option.some.injEq] at hs'
        subst hs'
        exact hn
      · exact hall j (by omega) hj' s' hs'
    rcases o with _ | s
    · refine ⟨r, ?_, ?_⟩
      · rw [Udp.find_loop]
        simp only [hlt, ↓reduceIte, ho, bind_ok, hat1, hr]
      · rcases r with _ | j
        · intro j hj hj' s' hs'
          by_cases e : j.val = at'.val
          · have : j = at' := UScalar.eq_of_val_eq e
            subst this
            rw [ho] at hs'
            simp at hs'
          · exact hm j (by omega) hj' s' hs'
        · obtain ⟨h1, h2, h3⟩ := hm
          exact ⟨by omega, h2, h3⟩
    · obtain ⟨b, hb, -⟩ := takes_spec s.address dest
      obtain ⟨b1, hb1, -⟩ := from_remote_spec s.remote src sport
      by_cases hT : Takes s port dest src sport
      · refine ⟨some at', ?_, le_refl _, hlt, s, ho, hT⟩
        rw [Udp.find_loop]
        obtain ⟨h1, h2, h3, h4⟩ := hT
        simp [hlt, ho, h1, h2, h3, h4]
      · have hcond : ¬ ((((s.port = port) && (port != 0#u16)) && b) && b1) = true := by
          intro hc
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
          exact hT ⟨h1, h2, h3 ▸ hb, h4 ▸ hb1⟩
        refine ⟨r, ?_, ?_⟩
        · rw [Udp.find_loop]
          simp only [hlt, ↓reduceIte, ho, bind_ok, hb, hb1, hcond, hat1, hr]
          simp
        · rcases r with _ | j
          · intro j hj hj' s' hs'
            exact tail s ho hT j hj hj' s' hs' hm
          · obtain ⟨h1, h2, h3⟩ := hm
            exact ⟨by omega, h2, h3⟩

/-! ## The receive queue -/

/-- `as_ref` and `as_mut` give the same slice, and what is written back
through `as_mut` with that length is what `as_ref` then gives. -/
def Lawful {X T : Type} (r : core.convert.AsRef X (Slice T)) (m : core.convert.AsMut X (Slice T)) :
    Prop :=
  ∀ x, ∃ s back, r.as_ref x = ok s ∧ m.as_mut x = ok (s, back) ∧
    ∀ s' : Slice T, s'.length = s.length → r.as_ref (back s') = ok s'

theorem slice_len_val {T : Type} (s : Slice T) : (Slice.len s).val = s.length := by
  simp [Slice.len, Slice.length]

theorem place_spec {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (q : Queue M P) (len : Usize)
    (met : Slice Meta) (pay : Slice U8)
    (hm : refM.as_ref q.meta = ok met) (hp : refP.as_ref q.payload = ok pay)
    (hl : q.len.val ≤ met.length)
    (hs : q.len.val ≠ 0 → q.start.val < met.length ∧
      ∀ m ∈ met.val[q.start.val]?, m.offset.val ≤ pay.length)
    (ht : q.tail.val ≤ pay.length) (hover : pay.length + len.val ≤ Usize.max) :
    ∃ o, Queue.place refM mutM refP mutP q len = ok o ∧
      match o with
      | none => q.len.val ≠ 0 ∨ met.length = 0 ∨ pay.length < len.val
      | some at' => at'.val + len.val ≤ pay.length ∧ q.len.val < met.length ∧
          (q.len.val = 0 → UdpRing.Placed pay.length q.tail.val len.val 0 false at'.val) ∧
          ∀ m, q.len.val ≠ 0 → met.val[q.start.val]? = some m →
            UdpRing.Placed pay.length q.tail.val len.val m.offset.val true at'.val := by
  unfold Queue.place
  simp only [hp, hm, bind_ok]
  have hpl := slice_len_val pay
  have hml := slice_len_val met
  have z0 : (0#usize).val = 0 := rfl
  by_cases h1 : q.len = Slice.len met
  · refine ⟨none, by simp [h1], ?_⟩
    have := congrArg UScalar.val h1
    rw [hml] at this
    by_cases h0 : q.len.val = 0
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inl h0
  · have hlt : q.len.val < met.length := by
      have : q.len.val ≠ (Slice.len met).val := fun e => h1 (UScalar.eq_of_val_eq e)
      omega
    simp only [h1, ↓reduceIte]
    by_cases h0 : q.len = 0#usize
    · simp only [h0, ↓reduceIte]
      by_cases h2 : len ≤ Slice.len pay
      · have hle : len.val ≤ (Slice.len pay).val := h2
        refine ⟨some 0#usize, by simp [h2], ?_, ?_, fun _ => Or.inl ⟨rfl, rfl, by omega⟩,
          fun _ hm => (hm (by simp)).elim⟩
        · rw [z0]; omega
        · rw [h0] at hlt; exact hlt
      · refine ⟨none, by simp [h2], Or.inr (Or.inr ?_)⟩
        have : ¬ len.val ≤ (Slice.len pay).val := h2
        omega
    · have h0' : q.len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
      obtain ⟨hst, hoff⟩ := hs h0'
      obtain ⟨m, hmv, hmeq⟩ := ok_of_spec (Slice.index_usize_spec met q.start hst)
      have hmoff : m.offset.val ≤ pay.length := hoff m (by
        rw [hmeq]; simp [List.getElem?_eq_getElem hst])
      have hhead : ∀ m', met.val[q.start.val]? = some m' → m' = m := by
        intro m' hm'
        rw [List.getElem?_eq_getElem hst, Option.some.injEq] at hm'
        rw [hmeq]; exact hm'.symm
      simp only [h0, ↓reduceIte, hmv, bind_ok]
      have hlen : len.val ≤ Usize.max := by scalar_tac
      by_cases h3 : q.tail ≥ m.offset
      · simp only [h3, ↓reduceIte]
        obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := q.tail) (y := len) (by scalar_tac))
        rw [hi, bind_ok]
        have h3' : m.offset.val ≤ q.tail.val := h3
        by_cases h4 : i ≤ Slice.len pay
        · have : i.val ≤ (Slice.len pay).val := h4
          refine ⟨some q.tail, by simp [h4], by omega, hlt, fun h => absurd h h0',
            fun m' _ hm' => ?_⟩
          rw [hhead m' hm']
          exact Or.inr (Or.inl ⟨rfl, h3', by omega, rfl⟩)
        · simp only [h4, ↓reduceIte]
          have h4' : ¬ i.val ≤ (Slice.len pay).val := h4
          by_cases h5 : len < m.offset
          · have : len.val < m.offset.val := h5
            refine ⟨some 0#usize, by simp [h5], by rw [z0]; omega, hlt, fun h => absurd h h0',
              fun m' _ hm' => ?_⟩
            rw [hhead m' hm']
            exact Or.inr (Or.inr (Or.inl ⟨rfl, h3', by omega, this, rfl⟩))
          · exact ⟨none, by simp [h5], Or.inl h0'⟩
      · simp only [h3, ↓reduceIte]
        obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := q.tail) (y := len) (by scalar_tac))
        rw [hi, bind_ok]
        have h3' : ¬ m.offset.val ≤ q.tail.val := h3
        by_cases h4 : i < m.offset
        · have : i.val < m.offset.val := h4
          refine ⟨some q.tail, by simp [h4], by omega, hlt, fun h => absurd h h0',
            fun m' _ hm' => ?_⟩
          rw [hhead m' hm']
          exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega, rfl⟩))
        · exact ⟨none, by simp [h4], Or.inl h0'⟩

theorem lawful_of {X T : Type} {r : core.convert.AsRef X (Slice T)}
    {m : core.convert.AsMut X (Slice T)} (h : Lawful r m) {x : X} {s : Slice T}
    (hr : r.as_ref x = ok s) :
    ∃ back, m.as_mut x = ok (s, back) ∧
      ∀ s' : Slice T, s'.length = s.length → r.as_ref (back s') = ok s' := by
  obtain ⟨s0, back, hr0, hm0, hb⟩ := h x
  rw [hr, Result.ok.injEq] at hr0
  subst hr0
  exact ⟨back, hm0, hb⟩

theorem setSlice_eq {α : Type} (s a : List α) (i : Nat) (h : i + a.length ≤ s.length) :
    s.setSlice! i a = s.take i ++ a ++ s.drop (i + a.length) := by
  unfold List.setSlice!
  have : min a.length (s.length - i) = a.length := by omega
  simp only [this, List.take_of_length_le (le_refl _)]

theorem setSlice_nil {α : Type} (s : List α) (i : Nat) : s.setSlice! i [] = s := by
  unfold List.setSlice!
  simp only [List.length_nil, Nat.zero_le, Nat.min_eq_left, List.take_nil, List.append_nil,
    Nat.add_zero]
  exact List.take_append_drop i s

theorem setSlice_append {α : Type} (s a b : List α) (i : Nat)
    (h : i + a.length + b.length ≤ s.length) :
    (s.setSlice! i a).setSlice! (i + a.length) b = s.setSlice! i (a ++ b) := by
  have h1 : i + a.length ≤ s.length := by omega
  have hl : (s.setSlice! i a).length = s.length := List.length_setSlice! _ _ _
  rw [setSlice_eq s a i h1, setSlice_eq _ b _ (by rw [← setSlice_eq s a i h1, hl]; omega),
    setSlice_eq s (a ++ b) i (by simp; omega)]
  have ht : (s.take i ++ a).length = i + a.length := by simp; omega
  have hdl : (s.take i ++ a ++ s.drop (i + a.length)).drop (i + a.length) = s.drop (i + a.length) :=
    List.drop_left' ht
  rw [List.take_left' ht]
  have hd2 : (s.take i ++ a ++ s.drop (i + a.length)).drop (i + a.length + b.length) =
      s.drop (i + a.length + b.length) := by
    rw [show i + a.length + b.length = (i + a.length) + b.length from rfl, ← List.drop_drop, hdl,
      List.drop_drop]
  rw [hd2]
  simp only [List.append_assoc, List.length_append, Nat.add_assoc]

theorem put_spec {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (hP : Lawful refP mutP)
    (q : Queue M P) (at' : Usize) (part : Slice U8) (pay : Slice U8)
    (hp : refP.as_ref q.payload = ok pay) (hfit : at'.val + part.length ≤ pay.length) :
    ∃ next q', Queue.put refM mutM refP mutP q at' part = ok (next, q') ∧
      next.val = at'.val + part.length ∧ q'.meta = q.meta ∧ q'.start = q.start ∧
      q'.len = q.len ∧ q'.tail = q.tail ∧
      ∃ pay', refP.as_ref q'.payload = ok pay' ∧ pay'.val = pay.val.setSlice! at'.val part.val := by
  unfold Queue.put
  by_cases h0 : part.length = 0
  · refine ⟨at', q, ?_, by omega, rfl, rfl, rfl, rfl, pay, hp, ?_⟩
    · simp [core.slice.Slice.is_empty, h0]
    · have : part.val = [] := List.eq_nil_of_length_eq_zero h0
      rw [this, setSlice_nil]
  · obtain ⟨backP, hmutP, hbP⟩ := lawful_of hP hp
    obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := at') (y := Slice.len part)
      (by rw [slice_len_val]; have := pay.property; scalar_tac))
    rw [slice_len_val] at hev
    obtain ⟨⟨s1, imb⟩, hs1, hs1v, hs1l, himb⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        ({ start := at', «end» := e } : core.ops.range.Range Usize) pay
        (by show at'.val ≤ e.val; omega) (by show e.val ≤ pay.length; omega))
    obtain ⟨s2, hs2, hs2e⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
      core.marker.CopyU8 s1 part (by rw [hs1l]; simp only; omega))
    rw [hs2e] at hs2
    refine ⟨e, { q with payload := backP (imb part) }, ?_, hev, rfl, rfl, rfl, rfl, imb part, ?_, ?_⟩
    · simp [core.slice.Slice.is_empty, h0, he, hmutP, hs1, hs2]
    · exact hbP _ (by
        show (imb part).val.length = pay.val.length
        rw [himb]; simp)
    · rw [himb, Slice.setSlice!_val]

/-- `wrap_slot` wraps any index into `0..entries`. -/
theorem wrap_slot_spec (at' entries : Usize) (hne : 0 < entries.val) :
    ∃ slot, wrap_slot at' entries = ok slot ∧ slot.val = at'.val % entries.val := by
  unfold wrap_slot
  by_cases h : at' < entries
  · refine ⟨at', by simp [h], ?_⟩
    have hv : at'.val < entries.val := h
    exact (Nat.mod_eq_of_lt hv).symm
  · have hge : entries.val ≤ at'.val := by
      have : ¬ at'.val < entries.val := h
      omega
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (Usize.sub_spec (x := at') (y := entries) (by omega))
    by_cases h2 : w < entries
    · refine ⟨w, by simp only [h, ↓reduceIte, hw, bind_ok, h2], ?_⟩
      have hwlt : w.val < entries.val := h2
      have hsub : at'.val = entries.val + w.val := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hwlt]
    · obtain ⟨r, hr, hrv⟩ := ok_of_spec (Usize.rem_spec (x := at') (y := entries) (by omega))
      exact ⟨r, by simp only [h, ↓reduceIte, hw, bind_ok, h2, hr], hrv⟩

/-- `push_parts` appends the entry `m` whose run is `first` then `second`
where `place` finds room for both, or changes nothing. -/
theorem push_parts_spec {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    (q : Queue M P) (m : Meta) (first second : Slice U8) (met : Slice Meta) (pay : Slice U8)
    (hm : refM.as_ref q.meta = ok met) (hp : refP.as_ref q.payload = ok pay)
    (hl : q.len.val ≤ met.length)
    (hs : q.len.val ≠ 0 → q.start.val < met.length ∧
      ∀ m ∈ met.val[q.start.val]?, m.offset.val ≤ pay.length)
    (ht : q.tail.val ≤ pay.length) (hover : pay.length + pay.length ≤ Usize.max)
    (hdouble : met.length + met.length ≤ Usize.max) :
    ∃ b q', Queue.push_parts refM mutM refP mutP q m first second = ok (b, q') ∧
      (b = false → q' = q ∧ (q.len.val ≠ 0 ∨ met.length = 0 ∨
        pay.length < first.length + second.length)) ∧
      (b = true → ∃ at' len : Usize, len.val = first.length + second.length ∧
        at'.val + len.val ≤ pay.length ∧ q.len.val < met.length ∧
        (q.len.val = 0 → UdpRing.Placed pay.length q.tail.val len.val 0 false at'.val) ∧
        (∀ m, q.len.val ≠ 0 → met.val[q.start.val]? = some m →
          UdpRing.Placed pay.length q.tail.val len.val m.offset.val true at'.val) ∧
        refM.as_ref q'.meta = ok (met.set
          ⟨BitVec.ofNat _ ((q.start.val + q.len.val) % met.length)⟩
          { m with offset := at', len := len }) ∧
        (∃ pay', refP.as_ref q'.payload = ok pay' ∧
          pay'.val = pay.val.setSlice! at'.val (first.val ++ second.val)) ∧
        q'.start = q.start ∧ q'.len.val = q.len.val + 1 ∧ q'.tail.val = at'.val + len.val) := by
  have hpl := slice_len_val pay
  have hfl := slice_len_val first
  have hsl := slice_len_val second
  by_cases ha : Slice.len first > Slice.len pay
  · refine ⟨false, q, by unfold Queue.push_parts total; simp only [hp, bind_ok, ha, ↓reduceIte],
      fun _ => ⟨rfl, Or.inr (Or.inr ?_)⟩, fun h => by simp at h⟩
    have : (Slice.len first).val > (Slice.len pay).val := ha
    omega
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len pay) (y := Slice.len first)
    (by have : ¬ (Slice.len first).val > (Slice.len pay).val := ha; omega))
  by_cases hb : Slice.len second > c
  · refine ⟨false, q, by unfold Queue.push_parts total; simp only [hp, bind_ok, ha, ↓reduceIte,
        hc, hb], fun _ => ⟨rfl, Or.inr (Or.inr ?_)⟩, fun h => by simp at h⟩
    have : (Slice.len second).val > c.val := hb
    have : ¬ (Slice.len first).val > (Slice.len pay).val := ha
    omega
  have hbn : ¬ (Slice.len second).val > c.val := hb
  have han : ¬ (Slice.len first).val > (Slice.len pay).val := ha
  obtain ⟨len, hlen, hlenv⟩ := ok_of_spec (Usize.add_spec (x := Slice.len first)
    (y := Slice.len second) (by scalar_tac))
  have htot : total (Slice.len pay) (Slice.len first) (Slice.len second) = ok (some len) := by
    unfold total; simp only [ha, ↓reduceIte, hc, bind_ok, hb, hlen]
  have hlenf : len.val = first.length + second.length := by rw [hlenv, hfl, hsl]
  obtain ⟨o, ho, hom⟩ := place_spec refM mutM refP mutP q len met pay hm hp hl hs ht
    (by have := hcv; have := hlenv; omega)
  rcases o with _ | at'
  · refine ⟨false, q, by unfold Queue.push_parts; simp only [hp, bind_ok, htot, ho],
      fun _ => ⟨rfl, by rw [← hlenf]; exact hom⟩, fun h => by simp at h⟩
  obtain ⟨hat, hqlt, hpl0, hpl1⟩ := hom
  obtain ⟨n1, q1, hput1, hn1, hq1m, hq1s, hq1l, hq1t, pay1, hp1, hp1v⟩ :=
    put_spec refM mutM refP mutP hP q at' first pay hp (by omega)
  have hp1l : pay1.length = pay.length := by
    simp only [Slice.length]; rw [hp1v]; simp
  obtain ⟨n2, q2, hput2, hn2, hq2m, hq2s, hq2l, hq2t, pay2, hp2, hp2v⟩ :=
    put_spec refM mutM refP mutP hP q1 n1 second pay1 hp1 (by omega)
  have hm2 : refM.as_ref q2.meta = ok met := by rw [hq2m, hq1m]; exact hm
  obtain ⟨backM, hmutM, hbM⟩ := lawful_of hM hm2
  have hmlen : met.length ≠ 0 := by omega
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.add_spec (x := q2.start) (y := q2.len) (by
    rw [hq2s, hq1s, hq2l, hq1l]
    by_cases h0 : q.len.val = 0
    · rw [h0]; scalar_tac
    · have := (hs h0).1; scalar_tac))
  obtain ⟨slot, hslot, hslotv⟩ := wrap_slot_spec i3 (Slice.len met)
    (by rw [slice_len_val]; omega)
  have hslotlt : slot.val < met.length := by
    rw [hslotv, slice_len_val]; exact Nat.mod_lt _ (by omega)
  obtain ⟨s5, hs5, hs5v⟩ := ok_of_spec (Slice.update_spec met slot
    { m with offset := at', len := len } hslotlt)
  obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := q2.len) (y := 1#usize)
    (by rw [hq2l, hq1l]; scalar_tac))
  have heq : Queue.push_parts refM mutM refP mutP q m first second =
      ok (true, { q2 with «meta» := backM s5, len := i5, tail := n2 }) := by
    unfold Queue.push_parts
    simp [hp, htot, ho, hput1, hput2, hm2, hi3, hslot, hmutM, hs5, hi5]
  refine ⟨true, _, heq, fun h => by simp at h, fun _ => ⟨at', len, hlenf, by omega, hqlt, hpl0, hpl1,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · show refM.as_ref (backM s5) = _
    rw [hbM s5 (by rw [hs5v]; simp [Slice.length])]
    rw [hs5v]
    congr 2
    apply UScalar.eq_of_val_eq
    rw [hslotv, hi3v, slice_len_val, hq2s, hq1s, hq2l, hq1l]
    simp only [UScalar.val, BitVec.toNat_ofNat]
    have hlt : (q.start.val + q.len.val) % met.length < 2 ^ UScalarTy.Usize.numBits := by
      have := met.property
      have := Nat.mod_lt (q.start.val + q.len.val) (show 0 < met.length by omega)
      have hmx : Usize.max < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
      simp only [Slice.length] at *
      omega
    exact (Nat.mod_eq_of_lt hlt).symm
  · refine ⟨pay2, hp2, ?_⟩
    rw [hp2v, hp1v, hn1]
    exact setSlice_append _ _ _ _ (by simp only [Slice.length] at hat hlenf ⊢; omega)
  · show q2.start = q.start; rw [hq2s, hq1s]
  · show i5.val = _; rw [hi5v, hq2l, hq1l]; rfl
  · show n2.val = _; rw [hn2, hn1, hlenf]; simp only [Slice.length]; omega

/-! ## Receive ports -/

theorem localOcts_none {o : Option fictionet_core.addresses.Address} (h : localOcts o = none) :
    o = none := by
  rcases o with _ | _ <;> simp_all [localOcts]

/-! ## Sources and destinations IP hands up

`source_invalid`, `not_single_host` and `unanswerable` against `rfc/udp`'s
`InvalidSource`, `NotSingleHost` and `IcmpErrorForbidden`, on the octets of
core's addresses. -/

theorem tn (b : U8) : (⟨b.bv⟩ : UInt8).toNat = b.val := rfl

theorem ueq (b : U8) (k : UInt8) : ((⟨b.bv⟩ : UInt8) = k) ↔ b.val = k.toNat := by
  rw [← UInt8.toNat_inj, tn]

theorem v4_num (x : Std.Array U8 4#usize) (b0 b1 b2 b3 : U8) (h : x.val = [b0, b1, b2, b3]) :
    (core.num.U32.from_be_bytes x).val = b0.val * 16777216 + b1.val * 65536 + b2.val * 256 + b3.val := by
  rw [CodecMeaning.u32_from_be_bytes, h]
  simp [Wire.beNat_cons]
  ring


theorem group4_spec (n : U32) : ∃ b, group4 n = ok b ∧
    (b = true ↔ (n.val / 268435456 = 14 ∨ n.val = 4294967295)) := by
  unfold group4
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec' (U32.ShiftRight_IScalar_spec n 28#i32 (by decide) (by decide))
  rw [show (28#i32).toNat = 28 from rfl, Nat.shiftRight_eq_div_pow] at hzv
  refine ⟨_, by rw [hz, bind_ok], ?_⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  have e1 : z = 14#u32 ↔ z.val = 14 := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  have e2 : n = core.num.U32.MAX ↔ n.val = 4294967295 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  rw [e1, e2, hzv]

theorem v4_list (x : Std.Array U8 4#usize) : ∃ b0 b1 b2 b3, x.val = [b0, b1, b2, b3] := by
  have hl : x.val.length = 4 := by simp
  match x.val, hl with
  | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩

theorem shr24 (n : U32) : ∃ z : U32, n >>> 24#i32 = ok z ∧ z.val = n.val / 16777216 := by
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec' (U32.ShiftRight_IScalar_spec n 24#i32 (by decide) (by decide))
  rw [show (24#i32).toNat = 24 from rfl, Nat.shiftRight_eq_div_pow] at hzv
  exact ⟨z, hz, hzv⟩

theorem source_invalid_v4 (x : Std.Array U8 4#usize) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (f : Udp.Host.SourceFacts) (h1 : f.directedBroadcast = dg.source_directed_broadcast)
    (h2 : f.fromOutside = dg.from_outside) :
    ∃ b, source_invalid (.V4 x) dg = ok b ∧ b = Udp.Host.InvalidSource f (toAddress (.V4 x)) := by
  obtain ⟨b0, b1, b2, b3, hx⟩ := v4_list x
  have hn := v4_num x b0 b1 b2 b3 hx
  obtain ⟨g, hg, hgv⟩ := group4_spec (core.num.U32.from_be_bytes x)
  obtain ⟨z, hz, hzv⟩ := shr24 (core.num.U32.from_be_bytes x)
  refine ⟨g || dg.source_directed_broadcast || dg.from_outside && decide (z = 127#u32),
    by unfold source_invalid; simp only [lift, bind_ok, hg, hz], ?_⟩
  have l0 : b0.val < 256 := by scalar_tac
  have l1 : b1.val < 256 := by scalar_tac
  have l2 : b2.val < 256 := by scalar_tac
  have l3 : b3.val < 256 := by scalar_tac
  simp only [Udp.Host.InvalidSource, toAddress, Udp.Host.addressInvalidAsSource,
    Udp.Host.Address.groupAddress, Udp.Host.Address.multicast, Udp.Host.Address.limitedBroadcast,
    Udp.Host.Address.loopback, Udp.Host.Address.isV4, hx, List.map_cons, List.map_nil, List.head?_cons,
    List.all_cons, List.all_nil, tn, h1, h2, Bool.true_and]
  rw [Bool.eq_iff_iff]
  have e127 : z = 127#u32 ↔ z.val = 127 := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, e127, hzv, hn, hgv]
  simp only [Option.some.injEq, ueq, UInt8.reduceToNat]
  cases dg.source_directed_broadcast <;> cases dg.from_outside <;> simp <;> omega

theorem beNat_zero_iff : ∀ l : List U8, Wire.beNat l = 0 ↔ ∀ b ∈ l, b.val = 0
  | [] => by simp
  | b :: l => by
    rw [Wire.beNat_cons, List.forall_mem_cons, ← beNat_zero_iff l]
    have : 0 < 256 ^ l.length := by positivity
    constructor
    · intro h
      refine ⟨?_, by omega⟩
      by_contra hb
      have : 1 ≤ b.val := by omega
      have := Nat.mul_le_mul_right (256 ^ l.length) this
      omega
    · rintro ⟨h1, h2⟩; rw [h1, h2]; simp

theorem v6_one (x : Std.Array U8 16#usize) :
    (core.num.U128.from_be_bytes x).val = 1 ↔ x.val = List.replicate 15 0#u8 ++ [1#u8] := by
  rw [CodecMeaning.u128_from_be_bytes]
  have hl : x.val.length = 16 := by simp
  constructor
  · intro h
    have := Wire.beBytes_beNat x.val
    rw [hl, h] at this
    rw [← this]
    rfl
  · intro h; rw [h]; rfl

theorem v6_head (x : Std.Array U8 16#usize) : ∃ b0 rest, x.val = b0 :: rest ∧
    (core.num.U128.from_be_bytes x).val / 2 ^ 120 = b0.val := by
  have hl : x.val.length = 16 := by simp
  obtain ⟨b0, rest, he⟩ : ∃ b0 rest, x.val = b0 :: rest := by
    match x.val, hl with
    | b0 :: rest, _ => exact ⟨b0, rest, rfl⟩
  refine ⟨b0, rest, he, ?_⟩
  have hr : rest.length = 15 := by rw [he] at hl; simpa using hl
  rw [CodecMeaning.u128_from_be_bytes, he, Wire.beNat_cons, hr]
  have := Wire.beNat_lt rest
  rw [hr] at this
  rw [show (2:Nat) ^ 120 = 256 ^ 15 by norm_num]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt this]
  simp

theorem group6_spec (n : U128) : ∃ b, group6 n = ok b ∧ (b = true ↔ n.val / 2 ^ 120 = 255) := by
  unfold group6
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec' (U128.ShiftRight_IScalar_spec n 120#i32 (by decide) (by decide))
  rw [show (120#i32).toNat = 120 from rfl, Nat.shiftRight_eq_div_pow] at hzv
  refine ⟨_, by rw [hz, bind_ok], ?_⟩
  simp only [decide_eq_true_eq]
  rw [← hzv]
  exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩

theorem shr28 (n : U32) : ∃ z : U32, n >>> 28#i32 = ok z ∧ z.val = n.val / 268435456 := by
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec' (U32.ShiftRight_IScalar_spec n 28#i32 (by decide) (by decide))
  rw [show (28#i32).toNat = 28 from rfl, Nat.shiftRight_eq_div_pow] at hzv
  exact ⟨z, hz, hzv⟩

theorem octs_rep (k : Nat) : octs (List.replicate k 0#u8 ++ [1#u8]) =
    List.replicate k (0 : UInt8) ++ [1] := by
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil]
  rfl

theorem source_invalid_v6 (x : Std.Array U8 16#usize) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (f : Udp.Host.SourceFacts) (h2 : f.fromOutside = dg.from_outside) :
    ∃ b, source_invalid (.V6 x) dg = ok b ∧ b = Udp.Host.InvalidSource f (toAddress (.V6 x)) := by
  obtain ⟨g, hg, hgv⟩ := group6_spec (core.num.U128.from_be_bytes x)
  obtain ⟨b0, rest, hx, hh⟩ := v6_head x
  refine ⟨g || dg.from_outside && decide (core.num.U128.from_be_bytes x = 1#u128),
    by unfold source_invalid; simp only [lift, bind_ok, hg], ?_⟩
  have e1 : core.num.U128.from_be_bytes x = 1#u128 ↔ (core.num.U128.from_be_bytes x).val = 1 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  have hloop : (octs x.val == List.replicate 15 (0 : UInt8) ++ [1]) =
      decide ((core.num.U128.from_be_bytes x).val = 1) := by
    by_cases h : (core.num.U128.from_be_bytes x).val = 1
    · rw [(v6_one x).1 h, octs_rep, decide_eq_true h]
      exact beq_self_eq_true _
    · rw [decide_eq_false h]
      apply beq_eq_false_iff_ne.mpr
      intro e
      apply h
      apply (v6_one x).2
      rw [← octs_rep] at e
      exact List.map_injective_iff.mpr (by
        intro p q hpq; have := congrArg UInt8.toBitVec hpq; cases p; cases q; simp_all) e
  simp only [Udp.Host.InvalidSource, toAddress, Udp.Host.addressInvalidAsSource,
    Udp.Host.Address.groupAddress, Udp.Host.Address.multicast, Udp.Host.Address.limitedBroadcast,
    Udp.Host.Address.loopback, Udp.Host.Address.isV4, Bool.false_and, Bool.or_false, h2, hloop]
  rw [hx]
  simp only [List.map_cons, List.head?_cons, tn]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, e1, hgv, hh]

theorem nsh_v4 (x : Std.Array U8 4#usize) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (f : Udp.Host.SourceFacts) (h1 : f.directedBroadcast = dg.source_directed_broadcast) :
    ∃ b, not_single_host (.V4 x) dg = ok b ∧
      (b = true ↔ Udp.Host.NotSingleHost f (toAddress (.V4 x))) := by
  obtain ⟨b0, b1, b2, b3, hx⟩ := v4_list x
  have hn := v4_num x b0 b1 b2 b3 hx
  obtain ⟨g, hg, hgv⟩ := group4_spec (core.num.U32.from_be_bytes x)
  obtain ⟨z, hz, hzv⟩ := shr24 (core.num.U32.from_be_bytes x)
  obtain ⟨w, hw, hwv⟩ := shr28 (core.num.U32.from_be_bytes x)
  refine ⟨decide (z = 0#u32) || decide (z = 127#u32) || g ||
      dg.source_directed_broadcast || decide (w = 15#u32),
    by unfold not_single_host; simp only [lift, bind_ok, hg, hz, hw], ?_⟩
  have l0 : b0.val < 256 := by scalar_tac
  have l1 : b1.val < 256 := by scalar_tac
  have l2 : b2.val < 256 := by scalar_tac
  have l3 : b3.val < 256 := by scalar_tac
  have e0 : z = 0#u32 ↔ z.val = 0 := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  have e127 : z = 127#u32 ↔ z.val = 127 := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  have e15 : w = 15#u32 ↔ w.val = 15 := ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  simp only [Udp.Host.NotSingleHost, toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets,
    Udp.Host.Address.multicast, Udp.Host.Address.limitedBroadcast, Udp.Host.Address.loopback,
    Udp.Host.Address.classE, hx, List.map_cons, List.map_nil, List.head?_cons, List.all_cons,
    List.all_nil, tn, h1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    e0, e127, e15, hzv, hwv, hn, hgv, Option.some.injEq, ueq, UInt8.reduceToNat, Bool.and_true]
  cases dg.source_directed_broadcast <;> simp
  omega

theorem nsh_v6 (x : Std.Array U8 16#usize) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (f : Udp.Host.SourceFacts) (h1 : f.anycast = dg.source_anycast) :
    ∃ b, not_single_host (.V6 x) dg = ok b ∧
      (b = true ↔ Udp.Host.NotSingleHost f (toAddress (.V6 x))) := by
  obtain ⟨g, hg, hgv⟩ := group6_spec (core.num.U128.from_be_bytes x)
  obtain ⟨b0, rest, hx, hh⟩ := v6_head x
  refine ⟨decide (core.num.U128.from_be_bytes x = 0#u128) || g || dg.source_anycast,
    by unfold not_single_host; simp only [lift, bind_ok, hg], ?_⟩
  have e0 : core.num.U128.from_be_bytes x = 0#u128 ↔ (core.num.U128.from_be_bytes x).val = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  have hz : (Udp.Host.Address.zero (toAddress (.V6 x))) = true ↔ (core.num.U128.from_be_bytes x).val = 0 := by
    rw [CodecMeaning.u128_from_be_bytes, beNat_zero_iff]
    simp [Udp.Host.Address.zero, toAddress, Udp.Host.Address.octets]
  have hm : (Udp.Host.Address.multicast (toAddress (.V6 x))) = true ↔
      (core.num.U128.from_be_bytes x).val / 2 ^ 120 = 255 := by
    rw [hh]
    simp [Udp.Host.Address.multicast, toAddress, hx]
  simp only [Udp.Host.NotSingleHost, Bool.or_eq_true, decide_eq_true_eq, e0, hgv, hz, hm, h1]
  simp only [toAddress]
  exact or_assoc

theorem sameIp_src {s d : fictionet_core.addresses.Address} {A : Udp.IpAddrs}
    (h : SameIp s d A) : A.src = addrOcts s := by
  match s, d, A, h with
  | .V4 _, .V4 _, .v4 _ _ _ _, ⟨hs, _⟩ => exact hs.symm
  | .V6 _, .V6 _, .v6 _ _ _ _, ⟨hs, _⟩ => exact hs.symm

theorem toAddress_addrOcts (a : fictionet_core.addresses.Address) :
    (toAddress a).octets = addrOcts a := by
  rcases a with _ | _ <;> rfl

/-- A receive port that stands for a socket takes a datagram exactly when
`find` takes it for that socket: the port, the socket's address against
the specific destination IP hands up, and the remote it filters on against
the datagram's source and Source Port. -/
theorem receives_iff {M P : Type} (ctx : Udp.RecvCtx) (s : Socket M P)
    (sp : Option fictionet_core.addresses.Address)
    (hsd : ctx.specificDestination = sp.map addrOcts)
    (src : fictionet_core.addresses.Address) (sport : U16)
    (p : Udp.Host.ReceivePort) (port : U16) (D : Udp.Delivered) (hDport : D.dstPort = port.val)
    (hDsd : D.specificDestination = ctx.specificDestination)
    (hDsrc : D.addrs.src = addrOcts src) (hDsp : D.srcPort = Udp.replyPort sport.val)
    (hpp : p.port = s.port.val)
    (hpr : p.remote = remoteOf s.remote) (hpa : p.address.map Udp.Host.Address.octets = localOcts s.address)
    (hs0 : s.port ≠ 0#u16) :
    p.Receives D ↔ Takes s port sp src sport := by
  obtain ⟨b, hb, hbv⟩ := takes_spec s.address sp
  obtain ⟨b1, hb1, hb1v⟩ := from_remote_spec s.remote src sport
  have hfrom : p.FromRemote D ↔ b1 = true := by
    rw [hb1v]
    unfold Udp.Host.ReceivePort.FromRemote
    rw [hpr]
    rcases hr : s.remote with _ | ⟨a, pt⟩
    · simp [remoteOf]
    · simp only [remoteOf, Option.map_some, hDsrc, hDsp, toAddress_addrOcts, reduceCtorEq,
        false_or, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        unfold Udp.replyPort at h2
        have hz : sport.val ≠ 0 := by
          intro h0; rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at h2; cases h2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hz), Option.some.injEq] at h2
        refine ⟨a, pt, ⟨rfl, rfl⟩, UScalar.eq_of_val_eq h2.symm, ?_, h1⟩
        intro e; exact hz (by rw [e]; rfl)
      · rintro ⟨a', pt', ⟨rfl, rfl⟩, h1, h2, h3⟩
        refine ⟨h3, ?_⟩
        unfold Udp.replyPort
        have hz : sport.val ≠ 0 := fun e => h2 (UScalar.eq_of_val_eq e)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hz), h1]
  unfold Udp.Host.ReceivePort.Receives Takes
  rw [hfrom, hb, hb1, hpp, hDport, hDsd, hsd]
  simp only [Result.ok.injEq]
  have hport : s.port.val = port.val ↔ s.port = port :=
    ⟨fun h => UScalar.eq_of_val_eq h, fun h => h ▸ rfl⟩
  rw [hport]
  constructor
  · rintro ⟨rfl, ha, hr⟩
    refine ⟨rfl, hs0, hbv.2 ?_, hr⟩
    rcases ha with ha | ha
    · rw [ha] at hpa
      exact Or.inl (localOcts_none hpa.symm)
    · rw [hpa] at ha
      exact Or.inr ha
  · rintro ⟨rfl, -, hbt, hr⟩
    refine ⟨rfl, ?_, hr⟩
    rcases hbv.1 hbt with ha | ha
    · rw [ha] at hpa
      left
      cases h : p.address
      · rfl
      · rw [h] at hpa; simp [localOcts] at hpa
    · right
      rw [hpa, ha]

theorem srcOf_eq {src dst : fictionet_core.addresses.Address} {A : Udp.IpAddrs}
    (h : SameIp src dst A) : Udp.Host.srcOf A = toAddress src ∧ Udp.Host.dstOf A = toAddress dst := by
  match src, dst, A, h with
  | .V4 _, .V4 _, .v4 _ _ _ _, ⟨hs, hd⟩ => subst hs hd; exact ⟨rfl, rfl⟩
  | .V6 _, .V6 _, .v6 _ _ _ _, ⟨hs, hd⟩ => subst hs hd; exact ⟨rfl, rfl⟩

theorem source_invalid_spec (src dst : fictionet_core.addresses.Address)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (A : Udp.IpAddrs) (hA : SameIp src dst A)
    (f : Udp.Host.SourceFacts) (h1 : f.directedBroadcast = dg.source_directed_broadcast)
    (h2 : f.fromOutside = dg.from_outside) :
    ∃ b, source_invalid src dg = ok b ∧ b = Udp.Host.InvalidSource f (Udp.Host.srcOf A) := by
  rw [(srcOf_eq hA).1]
  rcases src with x | x
  · exact source_invalid_v4 x dg f h1 h2
  · exact source_invalid_v6 x dg f h2

theorem group_spec (d : fictionet_core.addresses.Address) :
    ∃ g, (match d with
      | .V4 a => do let i ← lift (core.num.U32.from_be_bytes a); group4 i
      | .V6 a => do let i ← lift (core.num.U128.from_be_bytes a); group6 i) = ok g ∧
      g = (toAddress d).groupAddress := by
  rcases d with x | x
  · obtain ⟨b0, b1, b2, b3, hx⟩ := v4_list x
    have hn := v4_num x b0 b1 b2 b3 hx
    obtain ⟨g, hg, hgv⟩ := group4_spec (core.num.U32.from_be_bytes x)
    refine ⟨g, by simp only [lift, bind_ok, hg], ?_⟩
    have l0 : b0.val < 256 := by scalar_tac
    have l1 : b1.val < 256 := by scalar_tac
    have l2 : b2.val < 256 := by scalar_tac
    have l3 : b3.val < 256 := by scalar_tac
    rw [Bool.eq_iff_iff, hgv, hn]
    simp only [toAddress, Udp.Host.Address.groupAddress, Udp.Host.Address.multicast,
      Udp.Host.Address.limitedBroadcast, hx, List.map_cons, List.map_nil, List.head?_cons,
      List.all_cons, List.all_nil, tn, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, Bool.and_true]
    omega
  · obtain ⟨g, hg, hgv⟩ := group6_spec (core.num.U128.from_be_bytes x)
    obtain ⟨b0, rest, hx, hh⟩ := v6_head x
    refine ⟨g, by simp only [lift, bind_ok, hg], ?_⟩
    rw [Bool.eq_iff_iff, hgv, hh]
    simp [toAddress, Udp.Host.Address.groupAddress, Udp.Host.Address.multicast,
      Udp.Host.Address.limitedBroadcast, hx]

theorem unanswerable_spec (src dst : fictionet_core.addresses.Address)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (A : Udp.IpAddrs) (hA : SameIp src dst A)
    (a : Udp.Host.Arrival) (hdb : a.directedBroadcast = dg.directed_broadcast)
    (hl : a.link = (match dg.link with
      | .Unicast => .unicast | .Multicast => .multicast | .Broadcast => .broadcast))
    (hsdb : a.sourceDirectedBroadcast = dg.source_directed_broadcast)
    (hany : a.sourceAnycast = dg.source_anycast) :
    ∃ b, unanswerable src dst dg = ok b ∧ (b = true ↔ Udp.Host.IcmpErrorForbidden a A) := by
  obtain ⟨hs, hd⟩ := srcOf_eq hA
  obtain ⟨g, hg, hgv⟩ := group_spec dst
  have hlc : ∃ lc lb, (match dg.link with
      | .Unicast => ok (fictionet_interface_packets.LinkCast.Unicast, true)
      | .Multicast => ok (fictionet_interface_packets.LinkCast.Multicast, false)
      | .Broadcast => ok (fictionet_interface_packets.LinkCast.Broadcast, false) :
        Result (fictionet_interface_packets.LinkCast × Bool)) = ok (lc, lb) ∧
      (lb = false ↔ a.linkBroadcast = true) := by
    unfold Udp.Host.Arrival.linkBroadcast
    rw [hl]
    rcases dg.link with _ | _ | _ <;> exact ⟨_, _, rfl, by decide⟩
  obtain ⟨lc, lb, hlm, hlbv⟩ := hlc
  have hn : ∃ n, not_single_host src { dg with link := lc } = ok n ∧
      (n = true ↔ Udp.Host.NotSingleHost a.sourceFacts (toAddress src)) := by
    rcases src with x | x
    · exact nsh_v4 x _ a.sourceFacts hsdb
    · exact nsh_v6 x _ a.sourceFacts hany
  obtain ⟨n, hn, hnv⟩ := hn
  refine ⟨g || dg.directed_broadcast || !lb || n, ?_, ?_⟩
  · unfold unanswerable
    rcases dst with y | y <;> simp only [lift, bind_ok] at hg ⊢ <;> rw [hg, bind_ok] <;>
    · rcases hk : dg.link <;> simp only [hk, Result.ok.injEq, Prod.mk.injEq] at hlm ⊢ <;>
      · obtain ⟨rfl, rfl⟩ := hlm
        simp [hn]
  · unfold Udp.Host.IcmpErrorForbidden
    rw [hs, hd, ← hgv, ← hnv, ← hlbv, hdb]
    simp only [Bool.or_eq_true, Bool.not_eq_true', or_assoc]

/-! ## Statement notations

Each map between translated values and `rfc/udp`'s is written in the
statements below through these notations, which leave no constant behind. -/

set_option quotPrecheck false in
/-- The arrival's IP header addresses are the translated addresses' octets. -/
scoped notation:max "fromIp " src:max dst:max a:max =>
  match (generalizing := false) src, dst with
  | fictionet_core.addresses.Address.V4 s, fictionet_core.addresses.Address.V4 d =>
      (a).source = octs s.val ∧ (a).destination = octs d.val
  | fictionet_core.addresses.Address.V6 s, fictionet_core.addresses.Address.V6 d =>
      (a).source = octs s.val ∧ (a).destination = octs d.val
  | _, _ => False

set_option quotPrecheck false in
/-- What IP's record says of the arrival is what the arrival says: its
verdicts on the source and destination, how the link frame was addressed,
and the specific destination (the header destination, an own IPv4 address,
or none). -/
scoped notation:max "ipFacts " dg:max a:max =>
  (a).sourceDirectedBroadcast = fictionet_interface_datagrams.Datagram.source_directed_broadcast dg ∧
  (a).fromOutside = fictionet_interface_datagrams.Datagram.from_outside dg ∧
  (a).sourceAnycast = fictionet_interface_datagrams.Datagram.source_anycast dg ∧
  (a).directedBroadcast = fictionet_interface_datagrams.Datagram.directed_broadcast dg ∧
  (a).link = (match (generalizing := false) fictionet_interface_datagrams.Datagram.link dg with
    | fictionet_interface_packets.LinkCast.Unicast => StackBoundary.LinkCast.unicast
    | fictionet_interface_packets.LinkCast.Multicast => StackBoundary.LinkCast.multicast
    | fictionet_interface_packets.LinkCast.Broadcast => StackBoundary.LinkCast.broadcast) ∧
  (a).specificDestination =
    (match (generalizing := false) fictionet_interface_datagrams.Datagram.specific dg with
    | fictionet_interface_datagrams.Specific.Destination => some (a).destination
    | fictionet_interface_datagrams.Specific.Own4 x => some (octs x.val)
    | fictionet_interface_datagrams.Specific.Unknown => none
    | fictionet_interface_datagrams.Specific.Acquiring => some (a).destination)

set_option quotPrecheck false in
/-- A socket's local address, as octets, or none for every local address. -/
scoped notation:max "localOf " o:max =>
  match (generalizing := false) o with
  | none => (none : Option (List UInt8))
  | some (fictionet_core.addresses.Address.V4 x) => some (octs x.val)
  | some (fictionet_core.addresses.Address.V6 x) => some (octs x.val)

set_option quotPrecheck false in
/-- `as_ref` and `as_mut` give the same slice, and what is written back
through `as_mut` with that length is what `as_ref` then gives. -/
scoped notation:max "lawful " r:max m:max =>
  ∀ x, ∃ s back, core.convert.AsRef.as_ref r x = ok s ∧
    core.convert.AsMut.as_mut m x = ok (s, back) ∧
    ∀ s', Slice.length s' = Slice.length s → core.convert.AsRef.as_ref r (back s') = ok s'

set_option quotPrecheck false in
/-- The remote a socket filters on, as a receive port names it. -/
scoped notation:max "remoteOfN " r:max =>
  Option.map (fun x : fictionet_core.addresses.Address × U16 =>
    ((match (generalizing := false) x.1 with
      | fictionet_core.addresses.Address.V4 y => Udp.Host.Address.v4 (octs y.val) (by simp)
      | fictionet_core.addresses.Address.V6 y => Udp.Host.Address.v6 (octs y.val) (by simp)),
      x.2.val)) r

set_option quotPrecheck false in
/-- The IP options IP handed up with the datagram: the octets of its packet
after the fixed IPv4 (20 octets) or IPv6 (40 octets) header, up to where the
datagram starts (RFC 1122 3.4: "The parameter opt contains all the IP options
received in the datagram"); none when the record's start is not past the
fixed header. -/
scoped notation:max "optionsOf " dg:max =>
  (let fixed := if ((fictionet_interface_datagrams.Datagram.packet dg).val.headD 0#u8).val / 16 = 6
      then 40 else 20
   let start := (fictionet_interface_datagrams.Datagram.start dg).val
   let «end» := (fictionet_interface_datagrams.Datagram.end dg).val
   if fixed ≤ start ∧ start ≤ «end» ∧ «end» ≤ (fictionet_interface_datagrams.Datagram.packet dg).length ∧
       «end» - fixed ≤ 65535 then
     octs (((fictionet_interface_datagrams.Datagram.packet dg).val.drop fixed).take (start - fixed))
   else [])

theorem remoteOf_eq (r : Option (fictionet_core.addresses.Address × U16)) :
    (remoteOfN r) = remoteOf r := by
  rcases r with _ | ⟨_ | _, _⟩ <;> rfl

theorem localOf_eq (o : Option fictionet_core.addresses.Address) : (localOf o) = localOcts o := by
  rcases o with _ | ⟨_⟩ | ⟨_⟩ <;> rfl

theorem fromIp_eq (src dst : fictionet_core.addresses.Address) (a : Udp.Host.Arrival) :
    (fromIp src dst a) = FromIp src dst a := by
  rcases src with ⟨_⟩ | ⟨_⟩ <;> rcases dst with ⟨_⟩ | ⟨_⟩ <;> rfl

/-! ## Receive -/

theorem octet0_spec (p : Slice U8) : octet p 0#usize = ok (p.val.headD 0#u8) := by
  unfold octet
  by_cases h : (0#usize) < Slice.len p
  · simp only [h, ↓reduceIte]
    have h' : 0 < p.length := by have : (0#usize).val < (Slice.len p).val := h; simpa using this
    obtain ⟨v, hv, hvv⟩ := ok_of_spec' (Slice.index_usize_spec p 0#usize h')
    rw [hv, hvv]
    have hh : ∀ (l : List U8) (hl : 0 < l.length), l[0] = l.headD 0#u8 := by
      intro l hl; cases l with
      | nil => simp at hl
      | cons x xs => rfl
    exact congrArg ok (hh p.val h')
  · simp only [h, ↓reduceIte]
    have h0 : p.length = 0 := by
      have h1 : ¬ (0#usize).val < (Slice.len p).val := h
      rw [slice_len_val] at h1
      have : (0#usize).val = 0 := rfl
      omega
    have : p.val = [] := List.eq_nil_of_length_eq_zero h0
    rw [this]; rfl

theorem shr4 (n : U8) : ∃ z : U8, n >>> 4#i32 = ok z ∧ z.val = n.val / 16 := by
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec' (U8.ShiftRight_IScalar_spec n 4#i32 (by decide) (by decide))
  rw [show (4#i32).toNat = 4 from rfl, Nat.shiftRight_eq_div_pow] at hzv
  exact ⟨z, hz, hzv⟩

/-- `options_in` reads the IP options IP handed up with the datagram
(`optionsOf`). -/
theorem options_in_spec (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ o : Slice U8, options_in dg = ok o ∧ octs o.val = (optionsOf dg) := by
  obtain ⟨z, hz, hzv⟩ := shr4 (dg.packet.val.headD 0#u8)
  have hst : (UScalar.cast .Usize dg.start).val = dg.start.val := U32.cast_Usize_val_eq _
  have hen : (UScalar.cast .Usize dg.end).val = dg.end.val := U32.cast_Usize_val_eq _
  set fixed : Usize := if z = 6#u8 then 40#usize else 20#usize with hfixed
  have hfv : fixed.val = (if (dg.packet.val.headD 0#u8).val / 16 = 6 then 40 else 20) := by
    rw [hfixed]
    by_cases h6 : z = 6#u8
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h6), ite_eq_left_of_eq_true _ _ (eq_true (by rw [← hzv, h6]; rfl))]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h6), ite_eq_right_of_eq_false _ _ (eq_false (by intro e; exact h6 (UScalar.eq_of_val_eq (by rw [hzv, e]; rfl))))]; rfl
  have hfx : (if z = 6#u8 then ok 40#usize else ok 20#usize : Result Usize) = ok fixed := by
    rw [hfixed]; split <;> rfl
  have hpl := slice_len_val dg.packet
  have hL6 : LENGTH6_MAX.val = 65535 := by unfold LENGTH6_MAX; rfl
  by_cases h1 : fixed.val ≤ dg.start.val ∧ dg.start.val ≤ dg.end.val ∧ dg.end.val ≤ dg.packet.length
  · have hc1 : (((fixed > UScalar.cast .Usize dg.start) ||
        (UScalar.cast .Usize dg.start > UScalar.cast .Usize dg.end)) ||
        (UScalar.cast .Usize dg.end > Slice.len dg.packet)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show ¬ (UScalar.cast .Usize dg.start).val < fixed.val; rw [hst]; omega
      · show ¬ (UScalar.cast .Usize dg.end).val < (UScalar.cast .Usize dg.start).val; rw [hst, hen]; omega
      · show ¬ (Slice.len dg.packet).val < (UScalar.cast .Usize dg.end).val; rw [hen, hpl]; omega
    obtain ⟨d, hd, hdv, -⟩ := ok_of_spec'
      (Usize.sub_spec (x := UScalar.cast .Usize dg.end) (y := fixed) (by rw [hen]; omega))
    rw [hen] at hdv
    by_cases h2 : dg.end.val - fixed.val ≤ 65535
    · have hc2 : ¬ (d > LENGTH6_MAX) := by
        simp only [gt_iff_lt, not_lt]; show d.val ≤ LENGTH6_MAX.val; omega
      obtain ⟨o, ho, hov, -⟩ := ok_of_spec'
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          ({ start := fixed, «end» := UScalar.cast .Usize dg.start } : core.ops.range.Range Usize)
          dg.packet (by show fixed.val ≤ _; rw [hst]; exact h1.1)
          (by show _ ≤ dg.packet.length; rw [hst]; omega))
      refine ⟨o, ?_, ?_⟩
      · unfold options_in
        rw [octet0_spec, bind_ok, hz, bind_ok, hfx, bind_ok]
        simp only [lift, bind_ok, hc1, Bool.false_eq_true, ↓reduceIte, hd, hc2]
        exact ho
      · rw [hov]
        simp only []
        rw [← hfv]
        simp only [h1.1, h1.2.1, h1.2.2, h2, and_self, ↓reduceIte, List.slice, hst]
    · have hc2 : d > LENGTH6_MAX := by
        show LENGTH6_MAX.val < d.val; omega
      obtain ⟨o, ho, hov, -⟩ := ok_of_spec'
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
          ({ «end» := 0#usize } : core.ops.range.RangeTo Usize) dg.packet (by simp))
      refine ⟨o, ?_, ?_⟩
      · unfold options_in
        rw [octet0_spec, bind_ok, hz, bind_ok, hfx, bind_ok]
        simp only [lift, bind_ok, hc1, Bool.false_eq_true, ↓reduceIte, hd, hc2]
        exact ho
      · rw [hov]
        simp only []
        rw [← hfv]
        simp only [h2, and_false, ↓reduceIte]
        simp [List.slice]
  · have hc1 : (((fixed > UScalar.cast .Usize dg.start) ||
        (UScalar.cast .Usize dg.start > UScalar.cast .Usize dg.end)) ||
        (UScalar.cast .Usize dg.end > Slice.len dg.packet)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      by_contra hn
      simp only [not_or] at hn
      apply h1
      have ha : ¬ (UScalar.cast .Usize dg.start).val < fixed.val := hn.1.1
      have hb : ¬ (UScalar.cast .Usize dg.end).val < (UScalar.cast .Usize dg.start).val := hn.1.2
      have hc : ¬ (Slice.len dg.packet).val < (UScalar.cast .Usize dg.end).val := hn.2
      rw [hst] at ha hb; rw [hen] at hb hc; rw [hpl] at hc; omega
    obtain ⟨o, ho, hov, -⟩ := ok_of_spec'
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        ({ «end» := 0#usize } : core.ops.range.RangeTo Usize) dg.packet (by simp))
    refine ⟨o, ?_, ?_⟩
    · unfold options_in
      rw [octet0_spec, bind_ok, hz, bind_ok, hfx, bind_ok]
      simp only [lift, bind_ok, hc1, ↓reduceIte]
      exact ho
    · rw [hov]
      simp only []
      rw [← hfv]
      have hnot : ¬ (fixed.val ≤ dg.start.val ∧ dg.start.val ≤ dg.end.val ∧
          dg.end.val ≤ dg.packet.length ∧ dg.end.val - fixed.val ≤ 65535) :=
        fun ⟨a, b, c, _⟩ => h1 ⟨a, b, c⟩
      simp only [hnot, ↓reduceIte]
      simp [List.slice]

/-- Whether IP took a datagram only for the host's address acquisition. -/
theorem acquiring_false {x : fictionet_interface_datagrams.Specific} (h : x ≠ .Acquiring) :
    acquiring x = ok false := by
  cases x <;> first | rfl | exact absurd rfl h

/-- A header read from a prefix of at least eight octets is the header of
the whole. -/
theorem parseHeader_take (l : List UInt8) (n : Nat) (h : 8 ≤ n) :
    Udp.parseHeader (l.take n) = Udp.parseHeader l := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [Udp.parseHeader, List.take_succ_cons, show k + 8 = (k + 7) + 1 by omega,
      show k + 7 = (k + 6) + 1 by omega, show k + 6 = (k + 5) + 1 by omega,
      show k + 5 = (k + 4) + 1 by omega, show k + 4 = (k + 3) + 1 by omega,
      show k + 3 = (k + 2) + 1 by omega, show k + 2 = (k + 1) + 1 by omega]

/-- `checksummed` reads the Checksum field the header parse reads: `Checked`
exactly when it is not zero. -/
theorem checksummed_spec (o : Slice U8) (H : Udp.Header)
    (hp : Udp.parseHeader (octs o.val) = some H) :
    ∃ c, checksummed o = ok c ∧ (c = .Checked ↔ H.checksum ≠ 0) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, ho⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 rest, o.val = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest := by
    rcases hv : o.val with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ |
      ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;> rw [hv] at hp <;> simp [Udp.parseHeader] at hp
    exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  rw [ho] at hp
  · simp only [List.map_cons, Udp.parseHeader, Option.some.injEq] at hp
    subst hp
    have hl : 7 < o.length := by
      show 7 < o.val.length
      rw [ho]; simp
    obtain ⟨x6, hx6, hx6v⟩ := ok_of_spec' (Slice.index_usize_spec o 6#usize (by scalar_tac))
    obtain ⟨x7, hx7, hx7v⟩ := ok_of_spec' (Slice.index_usize_spec o 7#usize (by scalar_tac))
    simp [ho] at hx6v hx7v
    rw [hx6v] at hx6
    rw [hx7v] at hx7
    have hb : Udp.be16 ⟨b6.bv⟩ ⟨b7.bv⟩ = b6.val * 256 + b7.val := be16_val b6 b7
    unfold checksummed
    simp only [hx6, hx7, bind_ok]
    by_cases hz : b6 = 0#u8 ∧ b7 = 0#u8
    · obtain ⟨h6, h7⟩ := hz
      refine ⟨.Absent, by simp [h6, h7], ?_⟩
      show Checksummed.Absent = .Checked ↔ Udp.be16 ⟨b6.bv⟩ ⟨b7.bv⟩ ≠ 0
      rw [hb, h6, h7]
      simp
    · refine ⟨.Checked, by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hz)], ?_⟩
      simp only [hb, true_iff]
      intro e
      apply hz
      have h6 : b6.val = 0 := by omega
      have h7 : b7.val = 0 := by omega
      exact ⟨UScalar.eq_of_val_eq h6, UScalar.eq_of_val_eq h7⟩

theorem take_rfc {X M P R A : Type}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList A) (BOOT : Result Bootstrap)
    (self : Udp X M P R A) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (octets : Slice U8)
    (st : Udp.Host.State) (a : Udp.Host.Arrival) (n : Usize)
    (hends : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hbin : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok octets)
    (hbytes : a.bytes = octs octets.val)
    (haddr : fromIp src dst a)
    (hfacts : ipFacts dg a)
    (hdel : ∀ ctx, a.ctx {} = some ctx → Udp.IpDelivery ctx)
    (hopt : a.options = (optionsOf dg))
    (hspec : dg.specific ≠ .Acquiring)
    (hM : lawful refM mutM) (hP : lawful refP mutP)
    (hR : ∀ i, ∃ o back, rowsI.row self.rows i = ok o ∧ rowsI.row_mut self.rows i = ok (o, back))
    (hn : rowsI.count self.rows = ok n)
    (hports : ∀ p, p ∈ st.ports ↔ ∃ i s, i.val < n.val ∧ rowsI.row self.rows i = ok (some s) ∧
      s.port ≠ 0#u16 ∧ p.port = s.port.val ∧ p.remote = (remoteOfN s.remote) ∧
      p.address.map Udp.Host.Address.octets = localOf s.address)
    (hwait : ∀ i s p, i.val < n.val → rowsI.row self.rows i = ok (some s) → s.rx.len ≠ 0#usize →
      p ∈ st.ports → p.port = s.port.val → p.remote = (remoteOfN s.remote) →
      p.address.map Udp.Host.Address.octets = localOf s.address → st.Waiting p)
    (hq : ∀ i s, i.val < n.val → rowsI.row self.rows i = ok (some s) → ∀ met pay,
      refM.as_ref s.rx.meta = ok met → refP.as_ref s.rx.payload = ok pay →
      0 < met.length ∧ (optionsOf dg).length + (Udp.maxLength - Udp.headerLen) ≤ pay.length ∧
      pay.length + pay.length ≤ Usize.max ∧ met.length + met.length ≤ Usize.max ∧
      s.rx.len.val ≤ met.length ∧ s.rx.tail.val ≤ pay.length ∧
      (s.rx.len.val ≠ 0 → s.rx.start.val < met.length ∧
        ∀ m ∈ met.val[s.rx.start.val]?, m.offset.val ≤ pay.length)) :
    ∃ r self', Udp.take ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ self dg =
        ok (r, self') ∧
      ∃ ctx, a.ctx {} = some ctx ∧
      match r with
      | .Up _ => False
      | .Held => False
      | .Refused pu => pu.datagram = dg ∧ self' = self ∧
          Udp.Host.ArrivalRecommended st {} a (.unclaimed true) ∧
          ∀ e, ¬ Udp.RejectAllowed ctx a.bytes e
      | .Done =>
          (self' = self ∧ (∃ e, Udp.Host.ArrivalAllowed st {} a (.reject e false false)) ∧
            ∀ d, ¬ Udp.Receive ctx a.bytes (.accept d)) ∨
          (self' = self ∧ Udp.Host.ArrivalRecommended st {} a (.unclaimed false) ∧
            ∀ e, ¬ Udp.RejectAllowed ctx a.bytes e) ∨
          (∃ i s back p d, rowsI.row_mut self.rows i = ok (some s, back) ∧
            self' = { self with rows := back (some s) } ∧
            p.port = s.port.val ∧ p.address.map Udp.Host.Address.octets = localOf s.address ∧
            Udp.Host.ArrivalAllowed st {} a (.lost p d) ∧
            ∀ e, ¬ Udp.RejectAllowed ctx a.bytes e) ∨
          (∃ i s back p d q, rowsI.row_mut self.rows i = ok (some s, back) ∧
            self' = { self with rows := back (some { s with rx := q }) } ∧
            p.port = s.port.val ∧ p.address.map Udp.Host.Address.octets = localOf s.address ∧
            Udp.Host.ArrivalAllowed st {} a (.deliver p d a.options none) ∧
            (∀ e, ¬ Udp.RejectAllowed ctx a.bytes e) ∧
            ∃ (met : Slice Meta) (pay : Slice U8) (at' : Usize) (data : List U8),
              refM.as_ref s.rx.meta = ok met ∧ refP.as_ref s.rx.payload = ok pay ∧
              octs data = a.options ++ d.data ∧ at'.val + data.length ≤ pay.length ∧
              (∃ met' m sp c k, refM.as_ref q.meta = ok met' ∧
                met'.val = met.val.set ((s.rx.start.val + s.rx.len.val) % met.length) m ∧
                m.local = dst ∧ m.remote = src ∧ m.offset = at' ∧ m.len.val = data.length ∧
                d.srcPort = (if m.port.val = 0 then none else some m.port.val) ∧
                m.entry = .Datagram sp c k ∧ k.val = a.options.length ∧
                sp.map (fun x => match (generalizing := false) x with
                  | fictionet_core.addresses.Address.V4 y => octs y.val
                  | fictionet_core.addresses.Address.V6 y => octs y.val) = d.specificDestination ∧
                (c = .Checked ↔ d.checksummed = true)) ∧
              (∃ pay', refP.as_ref q.payload = ok pay' ∧ pay'.val = pay.val.setSlice! at'.val data) ∧
              q.start = s.rx.start ∧ q.len.val = s.rx.len.val + 1 ∧
              q.tail.val = at'.val + data.length) := by
  have hacq : acquiring dg.specific = ok false := acquiring_false hspec
  rw [fromIp_eq] at haddr
  obtain ⟨A, hA, hctx⟩ := arrival_ctx src dst a haddr
  have hdel' := hdel _ hctx
  obtain ⟨fsdb, ffo, fany, fdb, flink, fspec⟩ := hfacts
  set ctx := a.ctxAt {} A with hctxdef
  have hrf : ctx.refuseNoChecksum = false := rfl
  have htp : ctx.tunnelPorts = Udp.noTunnelPorts := rfl
  have hctxA : ctx.addrs = A := rfl
  rw [← hctxA] at hA
  have hrow : ∀ i, ∃ o, rowsI.row self.rows i = ok o := fun i => by
    obtain ⟨o, _, h, _⟩ := hR i
    exact ⟨o, h⟩
  obtain ⟨r, hr, hm⟩ := verdict ctx src dst hA hrf htp octets
  rw [← hbytes] at hm
  rcases r with dd | e
  · obtain ⟨hdlen, hp, hlo, hoc, hcheck⟩ := hm
    have hdl := slice_len_val dd.octets
    obtain ⟨s0, hs0, hs0v, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        ({ «end» := Slice.len dd.octets } : core.ops.range.RangeTo Usize) octets
        (by show (Slice.len dd.octets).val ≤ _; rw [hdl]; exact hdlen))
    have hHlen : dd.octets.length = (spec dd.header).length := by
      have := congrArg List.length hoc
      rw [octs_length, Udp.datagramBytes, List.length_take, hbytes, octs_length] at this
      have h2 := hlo.2
      rw [hbytes, octs_length] at h2
      show dd.octets.val.length = _
      omega
    have hs0eq : s0.val = dd.octets.val := by
      apply octs_inj
      rw [hoc, hs0v, hbytes, Udp.datagramBytes, ← List.map_take]
      simp only [List.slice, Nat.sub_zero, List.drop_zero]
      rw [hdl, hHlen]
    obtain ⟨c, hc, hcf, hct⟩ := hcheck s0 hs0eq
    cases c
    · obtain ⟨hno, e, he⟩ := hcf rfl
      refine ⟨.Done, self, ?_, ctx, hctx, Or.inl ⟨rfl, ⟨e, ctx, hctx, ?_⟩, ?_⟩⟩
      · unfold Udp.take
        simp [hacq, hends, hbin, hr, hs0, hc]
      · exact Udp.rejectWithoutLogs he
      · exact hno
    · obtain ⟨sv, hsv, hsvv⟩ := source_invalid_spec src dst dg ctx.addrs hA a.sourceFacts fsdb ffo
      have hsvctx : ctx.sourceInvalid = sv := hsvv.symm
      by_cases hst : sv = true
      · subst hst
        refine ⟨.Done, self, ?_, ctx, hctx, Or.inl ⟨rfl, ⟨.invalidSource, ctx, hctx, ?_⟩, ?_⟩⟩
        · unfold Udp.take
          simp [hacq, hends, hbin, hr, hs0, hc, hsv]
        · exact Udp.rejectWithoutLogs hsvctx
        · rintro D ⟨_, _, _, hs', _⟩
          rw [hsvctx] at hs'; cases hs'
      have hsf : sv = false := by simpa using hst
      subst hsf
      obtain ⟨hnorej, hacc⟩ := hct rfl hsvctx
      set H := spec dd.header with hHdef
      set port := core.num.U16.from_be_bytes dd.header.destination with hportdef
      set sport := core.num.U16.from_be_bytes dd.header.source with hsportdef
      have hspc_ex : ∃ sp, specific dst dg = ok sp ∧ ctx.specificDestination = sp.map addrOcts := by
        cases dst with
        | V6 y =>
          refine ⟨some (.V6 y), ?_, ?_⟩
          · unfold specific
            cases hsd : dg.specific <;> simp [bind_ok]
          have hd' : Udp.SpecificDestinationValid ctx := hdel'
          rcases src with x | x <;> simp only [FromIp] at haddr
          cases hca : ctx.addrs with
          | v4 _ _ _ _ => rw [hca] at hA; exact False.elim hA
          | v6 _ _ _ _ =>
            rw [hca] at hA
            simp only [Udp.SpecificDestinationValid, hca] at hd'
            rw [hd', ← hA.2]
            rfl
        | V4 y =>
          obtain ⟨gb, hgb, hgbv⟩ := group4_spec (core.num.U32.from_be_bytes y)
          by_cases hgrp : (gb || dg.directed_broadcast) = true
          · refine ⟨match dg.specific with
              | .Destination => some (.V4 y)
              | .Own4 a => some (.V4 a)
              | .Unknown => none
              | .Acquiring => none, ?_, ?_⟩
            · unfold specific
              cases hsd : dg.specific <;>
                simp only [lift, bind_ok, hgb, hgrp, ↓reduceIte] <;> rfl
            · show a.specificDestination = _
              rw [fspec]
              cases hsd : dg.specific with
              | Destination =>
                rcases src with s1 | s1 <;> simp only [FromIp] at haddr
                rw [haddr.2]; rfl
              | Own4 x => rfl
              | Unknown => rfl
              | Acquiring => exact absurd hsd hspec
          · have hgrpF : (gb || dg.directed_broadcast) = false := by simpa using hgrp
            have hgbF : gb = false := by simp at hgrpF; exact hgrpF.1
            have hdbF : dg.directed_broadcast = false := by simp at hgrpF; exact hgrpF.2
            refine ⟨some (.V4 y), ?_, ?_⟩
            · unfold specific
              cases hsd : dg.specific <;>
                simp only [lift, bind_ok, hgb, hgrpF] <;> rfl
            · have hd' : Udp.SpecificDestinationValid ctx := hdel'
              rcases src with x | x <;> simp only [FromIp] at haddr
              cases hca : ctx.addrs with
              | v6 _ _ _ _ => rw [hca] at hA; exact False.elim hA
              | v4 _ d' _ _ =>
                rw [hca] at hA
                have hd2 : octs y.val = d' := hA.2
                have hnotg : ¬ (ctx.destinationIsBroadcast = true ∨ d' = [255, 255, 255, 255] ∨
                    (224 ≤ (d'.headD 0).toNat ∧ (d'.headD 0).toNat < 240)) := by
                  have hdb' : ctx.destinationIsBroadcast = false := by
                    show a.directedBroadcast = false; rw [fdb]; exact hdbF
                  rw [← hd2]
                  obtain ⟨b0, b1, b2, b3, hyl⟩ := v4_list y
                  have hnum := v4_num y b0 b1 b2 b3 hyl
                  have hlt : ¬ (core.num.U32.from_be_bytes y).val / 268435456 = 14 ∧
                      ¬ (core.num.U32.from_be_bytes y).val = 4294967295 :=
                    ⟨fun h => absurd (hgbv.2 (Or.inl h)) (by simp [hgbF]),
                     fun h => absurd (hgbv.2 (Or.inr h)) (by simp [hgbF])⟩
                  have hb0 : b0.val < 256 := b0.bv.isLt
                  have hb1 : b1.val < 256 := b1.bv.isLt
                  have hb2 : b2.val < 256 := b2.bv.isLt
                  have hb3 : b3.val < 256 := b3.bv.isLt
                  rintro (h | h | ⟨h1, h2⟩)
                  · rw [hdb'] at h; cases h
                  · simp only [hyl, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
                    have c0 : b0.val = 255 := (ueq b0 255).1 h.1
                    have c1 : b1.val = 255 := (ueq b1 255).1 h.2.1
                    have c2 : b2.val = 255 := (ueq b2 255).1 h.2.2.1
                    have c3 : b3.val = 255 := (ueq b3 255).1 h.2.2.2
                    exact hlt.2 (by omega)
                  · simp only [hyl, List.map_cons, List.headD_cons, tn] at h1 h2
                    exact hlt.1 (by omega)
                simp only [Udp.SpecificDestinationValid, hca, ite_eq_right hnotg] at hd'
                rw [hd', ← hd2]
                rfl
      obtain ⟨sp, hspc, hsd⟩ := hspc_ex
      obtain ⟨fr, hfr, hfm⟩ := find_loop_spec (X := X) refM mutM refP mutP rowsI addrL BOOT self.rows port sp src sport n hrow n.val
        0#usize (by simp)
      have hfind : Udp.find ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ self port sp src sport = ok fr := by
        unfold Udp.find
        simp [hn, hfr]
      let D : Udp.Delivered := ⟨Udp.replyPort H.srcPort, H.dstPort,
        Udp.datagramData a.bytes H, ctx.addrs,
        if H.checksum = 0 then false else true, ctx.specificDestination⟩
      have hD : Udp.Receive ctx a.bytes (.accept D) :=
        hacc D rfl rfl (by show Udp.datagramData a.bytes H = _; rw [hbytes]) rfl rfl rfl hdel'
      have hDsrc : D.addrs.src = addrOcts src := sameIp_src hA
      have hDsp : D.srcPort = Udp.replyPort sport.val := rfl
      rcases fr with _ | j
      · have hun : ∀ p ∈ st.ports, ¬ p.Receives D := by
          intro p hpm hrc
          obtain ⟨i, s, hin, hsi, hs0', hpp, hpr, hpa⟩ := (hports p).1 hpm
          rw [localOf_eq] at hpa
          rw [remoteOf_eq] at hpr
          have := (receives_iff ctx s sp hsd src sport p port D rfl rfl hDsrc hDsp hpp hpr hpa
            hs0').1 hrc
          exact hfm i (by simp) hin s hsi this
        obtain ⟨u, hu, huv⟩ := unanswerable_spec src dst dg ctx.addrs hA a fdb flink fsdb fany
        by_cases hut : u = true
        · subst hut
          refine ⟨.Done, self, ?_, ctx, hctx, Or.inr (Or.inl ⟨rfl, ?_, hnorej⟩)⟩
          · unfold Udp.take
            simp [hacq, hends, hbin, hr, hs0, hc, hsv, fictionet_pz.byteorder.U16.get, ← hportdef,
              ← hsportdef, hspc, hfind, hu]
          · exact ⟨ctx, hctx, ⟨⟨D, hD, hun⟩, fun h => by cases h⟩,
              fun hnf => absurd (huv.1 rfl) hnf⟩
        have huf : u = false := by simpa using hut
        subst huf
        refine ⟨.Refused { datagram := dg }, self, ?_, ctx, hctx, rfl, rfl, ?_, hnorej⟩
        · unfold Udp.take
          simp [hacq, hends, hbin, hr, hs0, hc, hsv, fictionet_pz.byteorder.U16.get, ← hportdef,
            ← hsportdef, hspc, hfind, hu]
        · have hnf : ¬ Udp.Host.IcmpErrorForbidden a ctx.addrs := fun h => by
            have := huv.2 h; cases this
          exact ⟨ctx, hctx, ⟨⟨D, hD, hun⟩, fun _ => hnf⟩, fun _ => rfl⟩
      · have hRI : ∀ (s : Socket M P) (p : Udp.Host.ReceivePort), p.port = s.port.val →
            p.remote = remoteOf s.remote →
            p.address.map Udp.Host.Address.octets = localOcts s.address →
            s.port ≠ 0#u16 → (p.Receives D ↔ Takes s port sp src sport) :=
          fun s p h1 h2 h3 h4 =>
            receives_iff ctx s sp hsd src sport p port D rfl rfl hDsrc hDsp h1 h2 h3 h4
        have hDsd : D.specificDestination = sp.map addrOcts := hsd
        clear hsvv hsvctx fspec flink fsdb ffo fany fdb hsd
        obtain ⟨-, hjn, s, hsj, hT⟩ := hfm
        obtain ⟨o', back, hrow', hrm⟩ := hR j
        rw [hsj, Result.ok.injEq] at hrow'
        subst hrow'
        obtain ⟨met, -, hmet, -, -⟩ := hM s.rx.meta
        obtain ⟨pay, -, hpay, -, -⟩ := hP s.rx.payload
        obtain ⟨hm0, hpbig, hpover, hdouble, hlq, htq, hsq⟩ := hq j s hjn hsj met pay hmet hpay
        have hHmax : (spec dd.header).length ≤ Udp.maxLength := by
          show (core.num.U16.from_be_bytes dd.header.length).val ≤ 65535
          scalar_tac
        have h8 : Udp.headerLen ≤ (spec dd.header).length := hlo.1
        have hoctl : (spec dd.header).length ≤ octets.length := by
          have := hlo.2
          rw [hbytes, octs_length] at this
          exact this
        have hs0len : s0.length = (Slice.len dd.octets).val := by
          show s0.val.length = _; rw [hs0eq]; rfl
        obtain ⟨s2, hs2, hs2v', hs2l'⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
            ({ start := HEADER } : core.ops.range.RangeFrom Usize) s0
            (by show HEADER.val ≤ s0.length
                rw [hs0len, hdl, hHlen]; simp only [HEADER]; exact h8))
        have hs2v : s2.val = octets.val.slice HEADER.val (Slice.len dd.octets).val := by
          rw [hs2v', hs0v]
          simp only [List.slice, Nat.sub_zero, List.drop_zero]
          rw [List.drop_take]
        have hs2l : s2.length = (Slice.len dd.octets).val - HEADER.val := by
          rw [hs2l', hs0len]
        have hs2len : s2.length = (spec dd.header).length - Udp.headerLen := by
          rw [hs2l]; show (Slice.len dd.octets).val - HEADER.val = _; rw [hdl, hHlen]; simp only [HEADER]; rfl
        have hs2data : octs s2.val = D.data := by
          show _ = Udp.datagramData a.bytes H
          rw [hs2v, hbytes, Udp.datagramData, Udp.datagramBytes]
          simp only [List.slice, ← List.map_take, ← List.map_drop]
          show _ = List.map _ (List.drop 8 (List.take (core.num.U16.from_be_bytes dd.header.length).val
            octets.val))
          congr 1
          rw [List.drop_take, hdl, hHlen]
          simp only [HEADER]
          rfl
        have hs2small : s2.length ≤ Udp.maxLength - Udp.headerLen := by
          rw [hs2len]; omega
        obtain ⟨opts, hopts, hoptsv⟩ := options_in_spec dg
        rw [← hopt] at hoptsv
        have hpS0 : Udp.parseHeader (octs s0.val) = some H := by
          rw [hs0v]
          simp only [List.slice, Nat.sub_zero, List.drop_zero]
          rw [List.map_take, parseHeader_take _ _ (by rw [hdl, hHlen]; exact h8), ← hbytes]
          exact hp
        obtain ⟨c, hcs, hcsv⟩ := checksummed_spec s0 H hpS0
        have hoptl : opts.length = a.options.length := by
          rw [← hoptsv, octs_length]
        obtain ⟨b, q', hpush, hfalse, htrue⟩ := push_parts_spec refM mutM refP mutP hM hP s.rx
          ⟨dst, src, sport, 0#usize, 0#usize, .Datagram sp c (Slice.len opts)⟩ opts s2 met pay hmet
          hpay hlq hsq htq hpover hdouble
        have hs0' : s.port ≠ 0#u16 := by rw [hT.1]; exact hT.2.1
        let p : Udp.Host.ReceivePort := ⟨s.address.map toAddress, s.port.val, remoteOf s.remote⟩
        have hpa : p.address.map Udp.Host.Address.octets = localOcts s.address :=
          toAddress_octets s.address
        have hpmem : p ∈ st.ports :=
          (hports p).2 ⟨j, s, hjn, hsj, hs0', rfl, by rw [remoteOf_eq], by rw [localOf_eq]; exact hpa⟩
        have hrecv : p.Receives D :=
          (hRI s p rfl rfl hpa hs0').2 hT
        have htake : Udp.take ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ self dg =
            ok (.Done, { self with rows := back (some { s with rx := q' }) }) := by
          unfold Udp.take
          simp [hacq, hends, hbin, hr, hs0, hc, hsv, fictionet_pz.byteorder.U16.get, ← hportdef,
            ← hsportdef, hspc, hfind, Udp.queue_arrival, hrm, hs2, hopts, hcs, hpush]
        refine ⟨.Done, _, htake, ctx, hctx, Or.inr (Or.inr ?_)⟩
        cases b
        · obtain ⟨rfl, hfull⟩ := hfalse rfl
          have hne : s.rx.len ≠ 0#usize := by
            intro h0
            rcases hfull with h | h | h
            · exact h (by rw [h0]; rfl)
            · omega
            · have e1 : opts.length = (optionsOf dg).length := by rw [hoptl, hopt]
              omega
          refine Or.inl ⟨j, s, back, p, D, hrm, rfl, rfl, by rw [localOf_eq]; exact hpa,
            ⟨ctx, hctx, hD, hpmem, hrecv, Or.inl ?_⟩, hnorej⟩
          exact hwait j s p hjn hsj hne hpmem rfl (by rw [remoteOf_eq])
            (by rw [localOf_eq]; exact hpa)
        · obtain ⟨at', len, hlenv, hat, -, -, -, hmq, ⟨pay', hpq, hpv⟩, hst, hln, htl⟩ := htrue rfl
          refine Or.inr ⟨j, s, back, p, D, q', hrm, rfl, rfl, by rw [localOf_eq]; exact hpa,
            ⟨ctx, hctx, hD, hpmem, hrecv, rfl, Or.inl rfl⟩, hnorej, met, pay, at',
            opts.val ++ s2.val, hmet, hpay, ?_, ?_, ?_, ⟨pay', hpq, hpv⟩, hst, hln, ?_⟩
          · rw [List.map_append, hoptsv, hs2data]
          · simp only [List.length_append, Slice.length] at hlenv hat ⊢; omega
          · refine ⟨_, ⟨dst, src, sport, at', len, .Datagram sp c (Slice.len opts)⟩, sp, c,
              Slice.len opts, hmq, ?_, rfl,
              rfl, rfl, by simp only [List.length_append, Slice.length] at hlenv ⊢; omega,
              rfl, rfl, by rw [slice_len_val, hoptl], ?_, ?_⟩
            · rw [Slice.set_val_eq]
              congr 1
              simp only [UScalar.val, BitVec.toNat_ofNat]
              have hlt : (s.rx.start.val + s.rx.len.val) % met.length <
                  2 ^ UScalarTy.Usize.numBits := by
                have := met.property
                have := Nat.mod_lt (s.rx.start.val + s.rx.len.val) (show 0 < met.length by omega)
                have hmx : Usize.max < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
                simp only [Slice.length] at *
                omega
              exact Nat.mod_eq_of_lt hlt
            · rw [hDsd]
              rcases sp with _ | ⟨_ | _⟩ <;> rfl
            · rw [hcsv]
              show H.checksum ≠ 0 ↔ (if H.checksum = 0 then false else true) = true
              by_cases h0 : H.checksum = 0 <;> simp [h0]
          · rw [htl]; simp only [List.length_append, Slice.length] at hlenv ⊢; omega
  · obtain ⟨hno, e', he'⟩ := hm
    refine ⟨.Done, self, ?_, ctx, hctx, Or.inl ⟨rfl, ⟨e', ctx, hctx, ?_⟩, ?_⟩⟩
    · unfold Udp.take
      simp [hacq, hends, hbin, hr]
    · exact Udp.rejectWithoutLogs he'
    · exact hno

#print axioms take_rfc

/-- The layer's `arrive` is `take`. -/
theorem arrive_eq {X M P R A : Type}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList A) (BOOT : Result Bootstrap) (self : Udp X M P R A) (now : U64)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ self now (.Upward (.Transport proto dg)) =
      Udp.take ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ self dg := rfl

/-! ## Sending: the send queue -/

theorem front_spec {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (q : Queue M P) (met : Slice Meta)
    (hm : refM.as_ref q.meta = ok met) (hne : q.len ≠ 0#usize) (hst : q.start.val < met.length) :
    Queue.front refM mutM refP mutP q = ok (some (met.val[q.start.val]'hst)) := by
  unfold Queue.front
  obtain ⟨m, hmv, hmeq⟩ := ok_of_spec (Slice.index_usize_spec met q.start hst)
  simp [hne, hm, hmv, hmeq]

theorem front_data_spec {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (q : Queue M P) (met : Slice Meta) (pay : Slice U8)
    (hm : refM.as_ref q.meta = ok met) (hp : refP.as_ref q.payload = ok pay)
    (hne : q.len ≠ 0#usize) (hst : q.start.val < met.length)
    (hfit : (met.val[q.start.val]'hst).offset.val + (met.val[q.start.val]'hst).len.val ≤ pay.length)
    (hout : Meta.options (met.val[q.start.val]'hst) = ok 0#usize) :
    ∃ d, Queue.front_data refM mutM refP mutP q = ok d ∧
      d.val = (pay.val.drop (met.val[q.start.val]'hst).offset.val).take
        (met.val[q.start.val]'hst).len.val := by
  unfold Queue.front_data
  obtain ⟨m, hmv, hmeq⟩ := ok_of_spec (Slice.index_usize_spec met q.start hst)
  have hmeq' : m = met.val[q.start.val]'hst := hmeq
  subst hmeq'
  obtain ⟨i0, hi0, hi0v⟩ := ok_of_spec (Usize.add_spec (x := (met.val[q.start.val]'hst).offset)
    (y := 0#usize) (by have := pay.property; scalar_tac))
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := (met.val[q.start.val]'hst).offset)
    (y := (met.val[q.start.val]'hst).len) (by have := pay.property; scalar_tac))
  have hi0' : i0 = (met.val[q.start.val]'hst).offset := UScalar.eq_of_val_eq (by rw [hi0v]; rfl)
  subst hi0'
  obtain ⟨d, hd, hdv, -⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    ({ start := (met.val[q.start.val]'hst).offset, «end» := i } : core.ops.range.Range Usize) pay
    (by show (met.val[q.start.val]'hst).offset.val ≤ i.val; omega)
    (by show i.val ≤ pay.length; omega))
  have hgt : ¬ (0#usize > (met.val[q.start.val]'hst).len) := by
    intro h; have : (met.val[q.start.val]'hst).len.val < (0#usize).val := h; simp at this
  refine ⟨d, ?_, ?_⟩
  · simp [hne, hm, hmv, hp, hi, hd, hout, hi0]
  · rw [hdv]
    simp only [List.slice, hiv]
    congr 1
    omega

theorem pop_spec {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (q : Queue M P) (met : Slice Meta)
    (hm : refM.as_ref q.meta = ok met) (hne : q.len ≠ 0#usize) (hst : q.start.val < met.length) :
    ∃ q', Queue.pop refM mutM refP mutP q = ok q' := by
  unfold Queue.pop
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := q.start) (y := 1#usize) (by
    have := met.property; scalar_tac))
  obtain ⟨i1, hi1, -⟩ := wrap_slot_spec i (Slice.len met)
    (by rw [slice_len_val]; omega)
  have hlen : 1 ≤ q.len.val := by
    have : q.len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq (by simpa using e))
    omega
  obtain ⟨i2, hi2, -⟩ := ok_of_spec (Usize.sub_spec (x := q.len) (y := 1#usize) (by scalar_tac))
  by_cases h0 : i2 = 0#usize
  · exact ⟨{ q with start := 0#usize, len := i2, tail := 0#usize, fragment := none },
      by simp [hne, hi2, h0]⟩
  · exact ⟨{ q with start := i1, len := i2, fragment := none }, by simp [hne, hm, hi, hi1, hi2, h0]⟩

/-- Every row is reached from `turn` within `count` steps. -/
theorem reach (turn n i : Nat) (hi : i < n) : ∃ k, k < n ∧ (turn + k) % n = i := by
  refine ⟨(i + n - turn % n) % n, Nat.mod_lt _ (by omega), ?_⟩
  have h1 : turn % n < n := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod_mod]
  have h2 := Nat.mod_add_div turn n
  have : turn + (i + n - turn % n) = i + n * (turn / n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

theorem next_sender_loop_spec {X M P R A : Type} (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList A) (BOOT : Result Bootstrap)
    (t : R) (count : Usize) (a0 : Nat) (hrow : ∀ i, ∃ o, rowsI.row t i = ok o) :
    ∀ (k : Nat) (at' seen : Usize), count.val - seen.val = k → seen.val ≤ count.val →
      (seen.val < count.val → at'.val = (a0 + seen.val) % count.val) →
      ∃ r, Udp.next_sender_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R A) t count at' seen = ok r ∧
        match r with
        | some j => j.val < count.val ∧ ∃ s, rowsI.row t j = ok (some s) ∧ s.tx.len ≠ 0#usize
        | none => ∀ k' : Nat, seen.val ≤ k' → k' < count.val → ∀ j : Usize,
            j.val = (a0 + k') % count.val → ∀ s, rowsI.row t j = ok (some s) →
            s.tx.len = 0#usize := by
  intro k
  induction k with
  | zero =>
    intro at' seen hk _ _
    refine ⟨none, ?_, ?_⟩
    · rw [Udp.next_sender_loop]
      have : ¬ seen < count := by scalar_tac
      simp only [this, ↓reduceIte]
    · intro k' hk1 hk2
      omega
  | succ k ih =>
    intro at' seen hk hle hat
    have hlt : seen < count := by scalar_tac
    have hatv := hat (by scalar_tac)
    have hc0 : 0 < count.val := by scalar_tac
    have hatlt : at'.val < count.val := by rw [hatv]; exact Nat.mod_lt _ hc0
    obtain ⟨seen1, hs1, hs1v⟩ := ok_of_spec (Usize.add_spec (x := seen) (y := 1#usize) (by
      scalar_tac))
    obtain ⟨at1, ha1, ha1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by
      scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hs1v ha1v
    have hnext : ∃ nx : Usize, (if at1 = count then Udp.next_sender_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R A) t count 0#usize seen1
        else Udp.next_sender_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R A) t count at1 seen1) =
          Udp.next_sender_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R A) t count nx seen1 ∧
        (seen1.val < count.val → nx.val = (a0 + seen1.val) % count.val) := by
      by_cases he : at1 = count
      · refine ⟨0#usize, by simp [he], fun _ => ?_⟩
        have hv : at1.val = count.val := by rw [he]
        have : (a0 + seen.val) % count.val + 1 = count.val := by rw [← hatv]; omega
        have hd := Nat.div_add_mod (a0 + seen.val) count.val
        have e : a0 + seen.val + 1 = count.val * ((a0 + seen.val) / count.val + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        show (0#usize).val = _
        rw [hs1v, ← Nat.add_assoc, e, Nat.mul_mod_right]
        rfl
      · refine ⟨at1, by simp [he], fun _ => ?_⟩
        have hv : at1.val ≠ count.val := fun e => he (UScalar.eq_of_val_eq e)
        rw [ha1v, hatv, hs1v, ← Nat.add_assoc]
        have h1 : (a0 + seen.val) % count.val + 1 < count.val := by rw [← hatv]; omega
        rw [Nat.add_mod (a0 + seen.val) 1, Nat.mod_eq_of_lt (a := 1) (by omega)]
        exact (Nat.mod_eq_of_lt h1).symm
    obtain ⟨nx, hnx, hnxv⟩ := hnext
    obtain ⟨r, hr, hm⟩ := ih nx seen1 (by omega) (by omega) hnxv
    obtain ⟨o, ho⟩ := hrow at'
    have rest : (∀ s, rowsI.row t at' = ok (some s) → s.tx.len = 0#usize) →
        (match (generalizing := false) r with
          | some j => j.val < count.val ∧ ∃ s, rowsI.row t j = ok (some s) ∧ s.tx.len ≠ 0#usize
          | none => ∀ k' : Nat, seen.val ≤ k' → k' < count.val → ∀ j : Usize,
              j.val = (a0 + k') % count.val → ∀ s, rowsI.row t j = ok (some s) →
              s.tx.len = 0#usize) := by
      intro hhere
      rcases r with _ | j
      · intro k' hk1 hk2 j hj s hs
        by_cases e : k' = seen.val
        · subst e
          have : j = at' := UScalar.eq_of_val_eq (by rw [hj, hatv])
          subst this
          exact hhere s hs
        · exact hm k' (by omega) hk2 j hj s hs
      · exact hm
    rcases o with _ | s
    · refine ⟨r, ?_, rest (fun s hs => by rw [ho] at hs; simp at hs)⟩
      rw [Udp.next_sender_loop]
      simp only [hlt, ↓reduceIte, ho, bind_ok, hs1, ha1]
      rw [hnx, hr]
    · by_cases hlen : s.tx.len > 0#usize
      · have hne : s.tx.len ≠ 0#usize := by
          intro e; have : 0 < s.tx.len.val := hlen; rw [e] at this; simp at this
        refine ⟨some at', ?_, hatlt, s, ho, hne⟩
        rw [Udp.next_sender_loop]
        simp only [hlt, ↓reduceIte, ho, bind_ok, hlen]
      · have hlenv : s.tx.len.val = 0 := by
          have : ¬ (0 < s.tx.len.val) := hlen
          omega
        refine ⟨r, ?_, rest (fun s' hs' => ?_)⟩
        · rw [Udp.next_sender_loop]
          simp only [hlt, ↓reduceIte, ho, bind_ok, hlen, hs1, ha1]
          rw [hnx, hr]
        · rw [ho, Result.ok.injEq, Option.some.injEq] at hs'
          subst hs'
          apply UScalar.eq_of_val_eq
          rw [hlenv]
          rfl

/-! ## The send queues across `prepare`'s drops -/

/-- A send queue's integrity: its positions lie in its entries, and every
queued entry lies inside its octets. -/
def TxInv {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (q : Queue M P) : Prop :=
  ∀ met pay, refM.as_ref q.meta = ok met → refP.as_ref q.payload = ok pay →
    q.len.val ≤ met.length ∧ (q.len.val ≠ 0 → q.start.val < met.length) ∧
    ∀ k, k < q.len.val → ∀ m ∈ met.val[(q.start.val + k) % met.length]?,
      m.offset.val + m.len.val ≤ pay.length ∧ ∃ sp sc t hl df, m.entry = .Outbound sp sc t hl df

theorem pop_spec2 {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    (q : Queue M P) (hinv : TxInv refM refP q) (hne : q.len ≠ 0#usize) :
    ∃ q', Queue.pop refM mutM refP mutP q = ok q' ∧ q'.meta = q.meta ∧ q'.payload = q.payload ∧
      q'.len.val + 1 = q.len.val ∧ TxInv refM refP q' ∧
      (q'.len.val ≠ 0 → ∀ met', refM.as_ref q.meta = ok met' →
        q'.start.val = (q.start.val + 1) % met'.length) := by
  obtain ⟨met, -, hm, -, -⟩ := hM q.meta
  obtain ⟨pay, -, hp, -, -⟩ := hP q.payload
  have hlen : 1 ≤ q.len.val := by
    have : q.len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq (by simpa using e))
    omega
  obtain ⟨hl, hs, hk⟩ := hinv met pay hm hp
  have hst := hs (by omega)
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := q.start) (y := 1#usize) (by
    have := met.property; scalar_tac))
  obtain ⟨i1, hi1, hi1v⟩ := wrap_slot_spec i (Slice.len met)
    (by rw [slice_len_val]; omega)
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.sub_spec (x := q.len) (y := 1#usize) (by scalar_tac))
  have one : (1#usize).val = 1 := rfl
  rw [one] at hiv hi2v
  rw [slice_len_val] at hi1v
  unfold Queue.pop
  by_cases h0 : i2 = 0#usize
  · refine ⟨{ q with start := 0#usize, len := i2, tail := 0#usize, fragment := none },
      by simp [hne, hi2, h0], rfl, rfl, by simp only; omega, ?_, ?_⟩
    · intro met' pay' hm' hp'
      have : i2.val = 0 := by rw [h0]; rfl
      refine ⟨by simp only; omega, fun h => absurd this h, fun k hk' => by simp only at hk'; omega⟩
    · intro h; exfalso; apply h; show i2.val = 0; rw [h0]; rfl
  · have hi2n : i2.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
    refine ⟨{ q with start := i1, len := i2, fragment := none }, by simp [hne, hm, hi, hi1, hi2, h0], rfl, rfl,
      by simp only; omega, ?_, fun _ met' hm' => by
        rw [hm, Result.ok.injEq] at hm'; subst hm'; simp only; rw [hi1v, hiv]⟩
    intro met' pay' hm' hp'
    rw [hm, Result.ok.injEq] at hm'
    rw [hp, Result.ok.injEq] at hp'
    subst hm' hp'
    refine ⟨by simp only; omega, fun _ => by simp only; rw [hi1v]; exact Nat.mod_lt _ (by omega),
      fun k hk' m hmm => ?_⟩
    simp only at hk' hmm
    apply hk (k + 1) (by omega) m
    rw [hi1v, hiv, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k] at hmm
    exact hmm

/-- The rows read back what is written back: `row` and `row_mut` see one
row, and a row written back through `row_mut` is what `row` then gives, the
others and the count unchanged. -/
def RowsLaw {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) : Prop :=
  (∀ t i, ∃ o back, rowsI.row t i = ok o ∧ rowsI.row_mut t i = ok (o, back)) ∧
  ∀ t i s back, rowsI.row_mut t i = ok (some s, back) → ∀ s',
    rowsI.count (back (some s')) = rowsI.count t ∧
    ∀ j, rowsI.row (back (some s')) j = if j = i then ok (some s') else rowsI.row t j

/-- How many datagrams a row's send queue holds. -/
noncomputable def rowLen {M P : Type} (r : Result (Option (Socket M P))) : Nat :=
  open Classical in
  if h : ∃ s, r = ok (some s) then (Classical.choose h).tx.len.val else 0

theorem rowLen_some {M P : Type} (s : Socket M P) : rowLen (ok (some s)) = s.tx.len.val := by
  have h : ∃ s', (ok (some s) : Result (Option (Socket M P))) = ok (some s') := ⟨s, rfl⟩
  unfold rowLen
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have := Classical.choose_spec h
  rw [Result.ok.injEq, Option.some.injEq] at this
  rw [← this]

/-- The queued datagrams of the rows below `n`, counted. -/
noncomputable def txl {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) (t : R)
    (j : Nat) : Nat :=
  if h : j < 2 ^ UScalarTy.Usize.numBits then rowLen (rowsI.row t (UScalar.ofNatCore j h)) else 0

noncomputable def total {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) (t : R)
    (n : Nat) : Nat :=
  ∑ j ∈ Finset.range n, txl rowsI t j

theorem ofNatCore_self (i : Usize) (h : i.val < 2 ^ UScalarTy.Usize.numBits) :
    UScalar.ofNatCore i.val h = i := UScalar.eq_of_val_eq (UScalar.ofNatCore_val_eq h)

theorem total_drop {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (hlaw : RowsLaw rowsI) (t : R) (i : Usize) (s : Socket M P) (back : Option (Socket M P) → R)
    (hrm : rowsI.row_mut t i = ok (some s, back)) (s' : Socket M P)
    (hl : s'.tx.len.val + 1 = s.tx.len.val) (n : Nat) (hi : i.val < n) :
    total rowsI (back (some s')) n + 1 = total rowsI t n := by
  obtain ⟨-, hback⟩ := hlaw.2 t i s back hrm s'
  obtain ⟨o, back', hr, hrm'⟩ := hlaw.1 t i
  rw [hrm, Result.ok.injEq, Prod.mk.injEq] at hrm'
  obtain ⟨rfl, -⟩ := hrm'
  have hmem : i.val ∈ Finset.range n := Finset.mem_range.2 hi
  unfold total
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hb : i.val < 2 ^ UScalarTy.Usize.numBits := by have := i.hBounds; scalar_tac
  have e1 : txl rowsI (back (some s')) i.val = s'.tx.len.val := by
    simp only [txl, hb, ↓reduceDIte, ofNatCore_self, hback, ↓reduceIte, rowLen_some]
  have e2 : txl rowsI t i.val = s.tx.len.val := by
    simp only [txl, hb, ↓reduceDIte, ofNatCore_self, hr, rowLen_some]
  have e3 : ∑ j ∈ (Finset.range n).erase i.val, txl rowsI (back (some s')) j =
      ∑ j ∈ (Finset.range n).erase i.val, txl rowsI t j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i.val := Finset.ne_of_mem_erase hj
    unfold txl
    split
    · rename_i hjb
      have : UScalar.ofNatCore j hjb ≠ i := fun e => hji (by rw [← e, UScalar.ofNatCore_val_eq])
      rw [hback]; simp only [this, ↓reduceIte]
    · rfl
  rw [e1, e2, e3]
  omega

theorem from_to_u32 (x : U32) : core.num.U32.from_be_bytes (core.num.U32.to_be_bytes x) = x := by
  apply UScalar.eq_of_val_eq
  rw [CodecMeaning.u32_from_be_bytes, CodecMeaning.u32_to_be_bytes, Wire.beNat_beBytes]
  exact Nat.mod_eq_of_lt (by have := x.hBounds; scalar_tac)

theorem from_to_u128 (x : U128) : core.num.U128.from_be_bytes (core.num.U128.to_be_bytes x) = x := by
  apply UScalar.eq_of_val_eq
  rw [CodecMeaning.u128_from_be_bytes, CodecMeaning.u128_to_be_bytes, Wire.beNat_beBytes]
  exact Nat.mod_eq_of_lt (by have := x.hBounds; scalar_tac)

/-! ## Send -/

theorem resolved_spec (a : fictionet_core.addresses.Address) (s4 : U32) (s6 : U128) :
    ∃ x, resolved a s4 s6 = ok x := by
  unfold resolved fictionet_core.addresses.Address.v4 fictionet_core.addresses.Address.v6
  rcases a with ⟨x⟩ | ⟨x⟩
  · by_cases h : core.num.U32.from_be_bytes x = 0#u32 <;> simp [h, lift]
  · by_cases h : core.num.U128.from_be_bytes x = 0#u128 <;> simp [h, lift]

theorem source_ok_ok (l r : fictionet_core.addresses.Address) (s4 : U32) (s6 : U128) :
    ∃ b, source_ok l r s4 s6 = ok b := by
  unfold source_ok
  rcases l with x | x <;> rcases r with y | y
  · obtain ⟨g, hg, -⟩ := group4_spec s4
    exact ⟨_, by simp only [lift, bind_ok, hg]; rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · obtain ⟨g, hg, -⟩ := group6_spec s6
    exact ⟨_, by simp only [lift, bind_ok, hg]; rfl⟩

/-- Whether a queued entry names the unspecified address under its socket's
bootstrap permission (`Entry::Outbound`'s `source`, `SourceCheck::Unspecified`). -/
def unspecOf : Entry → Bool
  | .Outbound _ .Unspecified _ _ _ => true
  | _ => false

/-- Whether a memory's bound lets a socket hold the bootstrap permission. -/
def acquiringOf : Bootstrap → Bool
  | .Acquiring => true
  | .Off => false

/-- The captured mode respects the memory's bootstrap bound. -/
theorem bootstrap_acquiring_spec {X M P R A : Type} (b : Bootstrap)
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList A)
    (mode : BootstrapMode X) (hmode : mode.mode = b) :
    BootstrapMode.acquiring (⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R A) mode =
      ok (acquiringOf b) := by
  cases b <;> simp [BootstrapMode.acquiring, hmode, acquiringOf]

/-- A queued source may be unspecified only while its memory supports acquisition. -/
theorem unspecified_source_spec {X M P R A : Type} (b : Bootstrap)
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList A)
    (m : Meta) (mode : BootstrapMode X) (hmode : mode.mode = b) :
    unspecified_source (⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R A) m mode =
      ok (unspecOf m.entry && acquiringOf b) := by
  have acquiring := bootstrap_acquiring_spec b refM mutM refP mutP rowsI addrL mode hmode
  unfold unspecified_source
  rcases hm : m.entry with ⟨sp, sc, t, hl, df⟩ | ⟨a, d, k⟩
  · cases sc <;> simp [unspecOf, acquiring]
  · simp [unspecOf]

/-- What `bootstrap_send` answers: the socket holds the permission, the
datagram was queued from 0.0.0.0, and it goes to 255.255.255.255. -/
def bootSendOf (bs : Bootstrap) (l r : fictionet_core.addresses.Address) : Bool :=
  match bs, l, r with
  | .Acquiring, .V4 s, .V4 d =>
      decide (core.num.U32.from_be_bytes s = 0#u32) &&
        decide (core.num.U32.from_be_bytes d = core.num.U32.MAX)
  | _, _, _ => false

theorem bootstrap_send_eq (bs : Bootstrap) (l r : fictionet_core.addresses.Address) :
    bootstrap_send bs l r = ok (bootSendOf bs l r) := by
  unfold bootstrap_send bootSendOf
  cases bs <;> rcases l with s | s <;> rcases r with d | d <;> simp [lift]

/-- A datagram `bootstrap_send` lets go from 0.0.0.0: from the IPv4
unspecified address, to the limited broadcast address. -/
theorem bootSendOf_true {bs : Bootstrap} {l r : fictionet_core.addresses.Address}
    (h : bootSendOf bs l r = true) :
    bs = .Acquiring ∧ (toAddress l).isV4 = true ∧ (toAddress l).zero = true ∧
      (toAddress r).limitedBroadcast = true ∧ ∃ A, SameIp l r A := by
  unfold bootSendOf at h
  rcases bs with _ | _ <;> rcases l with s | s <;> rcases r with d | d <;> simp at h
  obtain ⟨hs, hd⟩ := h
  refine ⟨rfl, rfl, ?_, ?_, ⟨.v4 (octs s.val) (octs d.val) (by simp) (by simp), rfl, rfl⟩⟩
  · have hsv : s.val = List.replicate 4 0#u8 := by
      obtain ⟨b0, b1, b2, b3, hl⟩ := v4_list s
      have hn := v4_num s b0 b1 b2 b3 hl
      have h0 : (core.num.U32.from_be_bytes s).val = 0 := by rw [hs]; rfl
      have hb0 : b0.val < 256 := b0.bv.isLt
      have hb1 : b1.val < 256 := b1.bv.isLt
      have hb2 : b2.val < 256 := b2.bv.isLt
      have hb3 : b3.val < 256 := b3.bv.isLt
      rw [hl]
      have e0 : b0 = 0#u8 := UScalar.eq_of_val_eq (by simp; omega)
      have e1 : b1 = 0#u8 := UScalar.eq_of_val_eq (by simp; omega)
      have e2 : b2 = 0#u8 := UScalar.eq_of_val_eq (by simp; omega)
      have e3 : b3 = 0#u8 := UScalar.eq_of_val_eq (by simp; omega)
      subst e0 e1 e2 e3; rfl
    simp [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, hsv]
  · have hdv : d.val = List.replicate 4 255#u8 := by
      obtain ⟨b0, b1, b2, b3, hl⟩ := v4_list d
      have hn := v4_num d b0 b1 b2 b3 hl
      have h0 : (core.num.U32.from_be_bytes d).val = 4294967295 := by rw [hd]; rfl
      have hb0 : b0.val < 256 := b0.bv.isLt
      have hb1 : b1.val < 256 := b1.bv.isLt
      have hb2 : b2.val < 256 := b2.bv.isLt
      have hb3 : b3.val < 256 := b3.bv.isLt
      rw [hl]
      have e0 : b0 = 255#u8 := UScalar.eq_of_val_eq (by simp; omega)
      have e1 : b1 = 255#u8 := UScalar.eq_of_val_eq (by simp; omega)
      have e2 : b2 = 255#u8 := UScalar.eq_of_val_eq (by simp; omega)
      have e3 : b3 = 255#u8 := UScalar.eq_of_val_eq (by simp; omega)
      subst e0 e1 e2 e3; rfl
    simp [toAddress, Udp.Host.Address.limitedBroadcast, hdv]
    decide

theorem fits_family_ok (r : fictionet_core.addresses.Address) (len s4 s6 : Usize) :
    ∃ b, fits_family r len s4 s6 = ok b ∧
      (b = true → len.val + 8 ≤ Udp.maxLength) := by
  unfold fits_family
  rcases r with y | y
  · obtain ⟨b, hb, hbv⟩ := UdpLayerSend.fits_spec len LENGTH4_MAX s4
      (by rw [UdpLayerSend.length4_val]; omega)
    refine ⟨b, hb, fun h => ?_⟩
    have := (hbv.1 h).1
    rw [UdpLayerSend.length4_val] at this
    show _ ≤ 65535; omega
  · obtain ⟨b, hb, hbv⟩ := UdpLayerSend.fits_spec len LENGTH6_MAX s6
      (by rw [UdpLayerSend.length6_val]; omega)
    refine ⟨b, hb, fun h => ?_⟩
    have := (hbv.1 h).1
    rw [UdpLayerSend.length6_val] at this
    show _ ≤ 65535; omega

/-! ## The host's other addresses

`Udp.addresses` holds every address of the host a datagram may go from
besides the interface's (`source4`, `source6`); `0` marks an empty place
(RFC 1122 3.3.4.2). `held4` and `held6` find a nonzero address among them.
UDP checks a queued datagram's source against them when it is queued and when
the host's addresses change (`check`), and keeps the answer in the entry
(`Entry::Outbound`'s `source`). -/

theorem held4_loop_spec (xs : Slice U32) (a : U32) :
    ∀ (k : Nat) (at' : Usize), xs.length - at'.val = k →
      ∃ b, held4_loop xs a at' = ok b ∧
        (b = true ↔ a ≠ 0#u32 ∧ ∃ j, at'.val ≤ j ∧ xs.val[j]? = some a) := by
  have hmax : xs.length ≤ Usize.max := xs.property
  have hlv : xs.length = xs.val.length := rfl
  intro k
  induction k with
  | zero =>
    intro at' hk
    refine ⟨false, ?_, ?_⟩
    · rw [held4_loop]
      have : ¬ at' < Slice.len xs := by
        intro h; have : at'.val < (Slice.len xs).val := h; rw [slice_len_val] at this; omega
      simp only [this, ↓reduceIte]
    · simp only [Bool.false_eq_true, false_iff, not_and, not_exists]
      intro _ j hj hx
      have := (List.getElem?_eq_some_iff.1 hx).1
      omega
  | succ k ih =>
    intro at' hk
    have hlt' : at'.val < xs.length := by omega
    have hlt : at' < Slice.len xs := by
      show at'.val < (Slice.len xs).val; rw [slice_len_val]; exact hlt'
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec xs at' hlt')
    obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    obtain ⟨r, hr, hrv⟩ := ih at1 (by simp at hat1v; omega)
    by_cases hc : ((a != 0#u32) && (x = a)) = true
    · refine ⟨true, ?_, ?_⟩
      · rw [held4_loop]; simp only [hlt, ↓reduceIte, hx, bind_ok, hc]
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
        refine ⟨fun _ => ⟨hc.1, at'.val, le_refl _, ?_⟩, fun _ => rfl⟩
        rw [List.getElem?_eq_getElem (by simpa using hlt'), ← hc.2, hxv]
    · refine ⟨r, ?_, ?_⟩
      · rw [held4_loop]; simp only [hlt, ↓reduceIte, hx, bind_ok, hc, Bool.false_eq_true, hat1, hr]
      · rw [hrv]
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and] at hc
        constructor
        · rintro ⟨h0, j, hj, hj'⟩; exact ⟨h0, j, by simp at hat1v; omega, hj'⟩
        · rintro ⟨h0, j, hj, hj'⟩
          refine ⟨h0, j, ?_, hj'⟩
          by_cases e : j = at'.val
          · subst e
            rw [List.getElem?_eq_getElem (by simpa using hlt'), Option.some.injEq] at hj'
            exact absurd (by rw [hxv]; exact hj') (hc h0)
          · simp at hat1v; omega

theorem held6_loop_spec (xs : Slice U128) (a : U128) :
    ∀ (k : Nat) (at' : Usize), xs.length - at'.val = k →
      ∃ b, held6_loop xs a at' = ok b ∧
        (b = true ↔ a ≠ 0#u128 ∧ ∃ j, at'.val ≤ j ∧ xs.val[j]? = some a) := by
  have hmax : xs.length ≤ Usize.max := xs.property
  have hlv : xs.length = xs.val.length := rfl
  intro k
  induction k with
  | zero =>
    intro at' hk
    refine ⟨false, ?_, ?_⟩
    · rw [held6_loop]
      have : ¬ at' < Slice.len xs := by
        intro h; have : at'.val < (Slice.len xs).val := h; rw [slice_len_val] at this; omega
      simp only [this, ↓reduceIte]
    · simp only [Bool.false_eq_true, false_iff, not_and, not_exists]
      intro _ j hj hx
      have := (List.getElem?_eq_some_iff.1 hx).1
      omega
  | succ k ih =>
    intro at' hk
    have hlt' : at'.val < xs.length := by omega
    have hlt : at' < Slice.len xs := by
      show at'.val < (Slice.len xs).val; rw [slice_len_val]; exact hlt'
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec xs at' hlt')
    obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    obtain ⟨r, hr, hrv⟩ := ih at1 (by simp at hat1v; omega)
    by_cases hc : ((a != 0#u128) && (x = a)) = true
    · refine ⟨true, ?_, ?_⟩
      · rw [held6_loop]; simp only [hlt, ↓reduceIte, hx, bind_ok, hc]
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
        refine ⟨fun _ => ⟨hc.1, at'.val, le_refl _, ?_⟩, fun _ => rfl⟩
        rw [List.getElem?_eq_getElem (by simpa using hlt'), ← hc.2, hxv]
    · refine ⟨r, ?_, ?_⟩
      · rw [held6_loop]; simp only [hlt, ↓reduceIte, hx, bind_ok, hc, Bool.false_eq_true, hat1, hr]
      · rw [hrv]
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and] at hc
        constructor
        · rintro ⟨h0, j, hj, hj'⟩; exact ⟨h0, j, by simp at hat1v; omega, hj'⟩
        · rintro ⟨h0, j, hj, hj'⟩
          refine ⟨h0, j, ?_, hj'⟩
          by_cases e : j = at'.val
          · subst e
            rw [List.getElem?_eq_getElem (by simpa using hlt'), Option.some.injEq] at hj'
            exact absurd (by rw [hxv]; exact hj') (hc h0)
          · simp at hat1v; omega

/-- `held4` finds `a` among the host's IPv4 addresses, `0` never. -/
theorem held4_spec (xs : Slice U32) (a : U32) :
    ∃ b, held4 xs a = ok b ∧ (b = true ↔ a ≠ 0#u32 ∧ a ∈ xs.val) := by
  obtain ⟨b, hb, hbv⟩ := held4_loop_spec xs a xs.length 0#usize (by simp)
  refine ⟨b, hb, ?_⟩
  rw [hbv, List.mem_iff_getElem?]
  simp

/-- The same for IPv6. -/
theorem held6_spec (xs : Slice U128) (a : U128) :
    ∃ b, held6 xs a = ok b ∧ (b = true ↔ a ≠ 0#u128 ∧ a ∈ xs.val) := by
  obtain ⟨b, hb, hbv⟩ := held6_loop_spec xs a xs.length 0#usize (by simp)
  refine ⟨b, hb, ?_⟩
  rw [hbv, List.mem_iff_getElem?]
  simp

/-- A datagram from `l` to `r` goes from one of the host's addresses `v4`, `v6`, of the
remote's family, never `0`. -/
def OtherAddr (v4 : Slice U32) (v6 : Slice U128) :
    fictionet_core.addresses.Address → fictionet_core.addresses.Address → Prop
  | .V4 u, .V4 _ => core.num.U32.from_be_bytes u ≠ 0#u32 ∧ core.num.U32.from_be_bytes u ∈ v4.val
  | .V6 u, .V6 _ =>
      core.num.U128.from_be_bytes u ≠ 0#u128 ∧ core.num.U128.from_be_bytes u ∈ v6.val
  | _, _ => False

/-- Whether a queued entry's source was checked to be one of the host's
addresses (`Entry::Outbound`'s `source`). -/
def checkedOf : Entry → Bool
  | .Outbound _ .Held _ _ _ => true
  | _ => false

/-- The Source Port a queued entry was queued from. -/
def portOfEntry : Entry → U16
  | .Outbound sp _ _ _ _ => sp
  | .Datagram _ _ _ => 0#u16

/-- `sendable`: the source checked when the datagram was queued, or
`source_ok`, and the datagram fits. -/
theorem sendable_eq {X M P R A : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList A) (BOOT : Result Bootstrap)
    (self : Udp X M P R A) (m : Meta) :
    Udp.sendable ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ self m =
      if checkedOf m.entry then fits_family m.remote m.len self.size4_max self.size6_max
      else (do
        let b ← source_ok m.local m.remote self.source4 self.source6
        if b then fits_family m.remote m.len self.size4_max self.size6_max else ok false) := by
  unfold Udp.sendable
  rcases m.entry with ⟨sp, sc, t, hl, df⟩ | ⟨a, b', k⟩
  · cases sc <;> simp [checkedOf]
  · simp [checkedOf]

/-- What `sendable` answers: the source was checked when the datagram was
queued (`checkedOf`) or `source_ok` accepts it, and the datagram fits
(`fits_family`). -/
theorem sendable_iff {X M P R A : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList A) (BOOT : Result Bootstrap)
    (self : Udp X M P R A) (m : Meta) (b : Bool)
    (h : Udp.sendable ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ self m = ok b) :
    b = true ↔ ((checkedOf m.entry = true ∨
        source_ok m.local m.remote self.source4 self.source6 = ok true) ∧
      fits_family m.remote m.len self.size4_max self.size6_max = ok true) := by
  rw [sendable_eq] at h
  obtain ⟨f, hf, -⟩ := fits_family_ok m.remote m.len self.size4_max self.size6_max
  obtain ⟨c, hc⟩ := source_ok_ok m.local m.remote self.source4 self.source6
  rw [hf] at h ⊢
  rw [hc]
  cases hck : checkedOf m.entry
  · rw [hc] at h
    cases c
    · simp only [hck, Bool.false_eq_true, ↓reduceIte, bind_ok, Result.ok.injEq] at h
      subst h; simp
    · simp only [hck, Bool.false_eq_true, ↓reduceIte, bind_ok, Result.ok.injEq] at h
      subst h; simp
  · simp only [hck, ↓reduceIte, Result.ok.injEq] at h
    subst h; simp

/-- `sendable` always answers. -/
theorem sendable_spec {X M P R A : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList A) (BOOT : Result Bootstrap)
    (self : Udp X M P R A) (m : Meta) :
    ∃ b, Udp.sendable ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ self m = ok b ∧
      (b = true ↔ ((checkedOf m.entry = true ∨
          source_ok m.local m.remote self.source4 self.source6 = ok true) ∧
        fits_family m.remote m.len self.size4_max self.size6_max = ok true)) := by
  have hex : ∃ b, Udp.sendable ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ self m = ok b := by
    obtain ⟨f, hf, -⟩ := fits_family_ok m.remote m.len self.size4_max self.size6_max
    obtain ⟨c, hc⟩ := source_ok_ok m.local m.remote self.source4 self.source6
    rw [sendable_eq, hf, hc]
    cases checkedOf m.entry <;> cases c <;> simp
  obtain ⟨b, hb⟩ := hex
  exact ⟨b, hb, sendable_iff refM mutM refP mutP rowsI addrL BOOT self m b hb⟩

/-- A socket among the first `n` rows of `t`, bound to `port` (not zero),
holds the bootstrap permission. -/
def AcqRow {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) (t : R) (n : Usize)
    (port : U16) : Prop :=
  ∃ j s, j.val < n.val ∧ rowsI.row t j = ok (some s) ∧ s.port = port ∧ port ≠ 0#u16 ∧
    s.bootstrap = .Acquiring

theorem find_acquiring_loop_spec {X M P R A : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (addrL : memory.AddressList A) (BOOT : Result Bootstrap)
    (t : R) (port : U16) (count : Usize) (hrow : ∀ i, ∃ o, rowsI.row t i = ok o) :
    ∀ (k : Nat) (at' : Usize), count.val - at'.val = k →
      ∃ r, Udp.find_acquiring_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ :
          memory.Memory X M P R A) t port count at' = ok r ∧
        match r with
        | some j => at'.val ≤ j.val ∧ j.val < count.val ∧ ∃ s, rowsI.row t j = ok (some s) ∧
            s.port = port ∧ port ≠ 0#u16 ∧ s.bootstrap = .Acquiring
        | none => ∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ∀ s,
            rowsI.row t j = ok (some s) → ¬ (s.port = port ∧ port ≠ 0#u16 ∧ s.bootstrap = .Acquiring) := by
  intro k
  induction k with
  | zero =>
    intro at' hk
    refine ⟨none, ?_, ?_⟩
    · rw [Udp.find_acquiring_loop]
      have : ¬ at' < count := by scalar_tac
      simp only [this, ↓reduceIte]
    · intro j hj hj' s _ _
      omega
  | succ k ih =>
    intro at' hk
    have hlt : at' < count := by scalar_tac
    obtain ⟨o, ho⟩ := hrow at'
    obtain ⟨at1, hat1, hat1v⟩ : ∃ at1 : Usize, at' + 1#usize = ok at1 ∧ at1.val = at'.val + 1 := by
      have := Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac)
      obtain ⟨v, hv, hvv⟩ := ok_of_spec this
      exact ⟨v, hv, by simpa using hvv⟩
    obtain ⟨r, hr, hm⟩ := ih at1 (by omega)
    have hnext : ∀ (hn : ∀ s, rowsI.row t at' = ok (some s) →
        ¬ (s.port = port ∧ port ≠ 0#u16 ∧ s.bootstrap = .Acquiring)),
        match r with
        | some j => at'.val ≤ j.val ∧ j.val < count.val ∧ ∃ s, rowsI.row t j = ok (some s) ∧
            s.port = port ∧ port ≠ 0#u16 ∧ s.bootstrap = .Acquiring
        | none => ∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ∀ s,
            rowsI.row t j = ok (some s) →
              ¬ (s.port = port ∧ port ≠ 0#u16 ∧ s.bootstrap = .Acquiring) := by
      intro hn
      rcases r with _ | j
      · intro j hj hj' s hs
        by_cases e : j.val = at'.val
        · have : j = at' := UScalar.eq_of_val_eq e
          subst this
          exact hn s hs
        · exact hm j (by omega) hj' s hs
      · obtain ⟨h1, h2, h3⟩ := hm
        exact ⟨by omega, h2, h3⟩
    rcases o with _ | s
    · refine ⟨r, ?_, hnext (fun s hs => by rw [ho] at hs; simp at hs)⟩
      rw [Udp.find_acquiring_loop]
      simp only [hlt, ↓reduceIte, ho, bind_ok, hat1, hr]
    · by_cases hT : s.port = port ∧ port ≠ 0#u16 ∧ s.bootstrap = .Acquiring
      · refine ⟨some at', ?_, le_refl _, hlt, s, ho, hT⟩
        rw [Udp.find_acquiring_loop]
        obtain ⟨h1, h2, h3⟩ := hT
        simp [hlt, ho, h1, h2, h3]
      · refine ⟨r, ?_, hnext (fun s' hs' => by rw [ho] at hs'; simp at hs'; subst hs'; exact hT)⟩
        rw [Udp.find_acquiring_loop]
        have hcond : ¬ (((s.port = port) && (port != 0#u16)) &&
            (match s.bootstrap with | .Off => false | .Acquiring => true)) = true := by
          intro hc
          apply hT
          cases hb : s.bootstrap <;> simp_all
        cases hb : s.bootstrap <;> simp_all

/-- What `find_acquiring` answers once the memory's bound has a value: a
socket bound to `port` holding the permission, in a memory whose sockets may
hold it, or none. -/
theorem find_acquiring_spec {X M P R A : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (addrL : memory.AddressList A) (b : Bootstrap)
    (self : Udp X M P R A) (hmode : self.bootstrap.mode = b) (port : U16) (n : Usize) (hn : rowsI.count self.rows = ok n)
    (hrow : ∀ i, ∃ o, rowsI.row self.rows i = ok o) :
    ∃ r, Udp.find_acquiring (⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ :
        memory.Memory X M P R A) self port = ok r ∧
      (r.isSome = true ↔ acquiringOf b = true ∧ AcqRow rowsI self.rows n port) ∧
      ∀ j, r = some j → j.val < n.val ∧ ∃ s, rowsI.row self.rows j = ok (some s) ∧
        s.port = port ∧ port ≠ 0#u16 ∧ s.bootstrap = .Acquiring := by
  have acquiring := bootstrap_acquiring_spec b refM mutM refP mutP rowsI addrL self.bootstrap hmode
  cases b
  · refine ⟨none, by unfold Udp.find_acquiring; simp [acquiring, acquiringOf], by simp [acquiringOf],
      fun j h => by cases h⟩
  · obtain ⟨r, hr, hm⟩ := find_acquiring_loop_spec (X := X) refM mutM refP mutP rowsI addrL
      (ok .Acquiring) self.rows port n hrow n.val 0#usize (by simp)
    refine ⟨r, by unfold Udp.find_acquiring; simp [acquiring, acquiringOf, hn, hr], ?_, ?_⟩
    · rcases r with _ | j
      · simp only [Option.isSome_none, Bool.false_eq_true, acquiringOf, true_and, false_iff]
        rintro ⟨j, s, hj, hs, hT⟩
        exact hm j (by simp) hj s hs hT
      · simp only [Option.isSome_some, acquiringOf, true_and, true_iff]
        obtain ⟨-, hj, s, hs, hT⟩ := hm
        exact ⟨j, s, hj, hs, hT⟩
    · intro j hj
      subst hj
      obtain ⟨-, hj, s, hs, hT⟩ := hm
      exact ⟨hj, s, hs, hT⟩

/-- A datagram queued from 0.0.0.0 under the permission goes from there now:
to 255.255.255.255, and the socket bound to the port it was queued from holds
the permission. -/
def BootsNow {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) (t : R) (n : Usize)
    (m : Meta) : Prop :=
  bootSendOf .Acquiring m.local m.remote = true ∧ AcqRow rowsI t n (portOfEntry m.entry)

/-- What `boots` answers once the memory's bound has a value. -/
theorem boots_spec {X M P R A : Type} (b : Bootstrap) (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList A)
    (self : Udp X M P R A) (hmode : self.bootstrap.mode = b) (m : Meta) (n : Usize) (hn : rowsI.count self.rows = ok n)
    (hrow : ∀ i, ∃ o, rowsI.row self.rows i = ok o) :
    ∃ c, Udp.boots ⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ self m = ok c ∧
      (c = true ↔ (unspecOf m.entry && acquiringOf b) = true ∧ BootsNow rowsI self.rows n m) := by
  obtain ⟨r, hr, hiff, -⟩ := find_acquiring_spec refM mutM refP mutP rowsI addrL b self hmode
    (portOfEntry m.entry) n hn hrow
  unfold Udp.boots
  rw [unspecified_source_spec b refM mutM refP mutP rowsI addrL m self.bootstrap hmode]
  cases hu : (unspecOf m.entry && acquiringOf b)
  · exact ⟨false, by simp, by simp⟩
  · have hacq : acquiringOf b = true := by simp only [Bool.and_eq_true] at hu; exact hu.2
    cases hbs : bootSendOf .Acquiring m.local m.remote
    · refine ⟨false, ?_, by simp [BootsNow, hbs]⟩
      rcases hm : m.entry with ⟨sp, sc, t, hl, df⟩ | ⟨a, bb, k⟩ <;> simp [bootstrap_send_eq, hbs]
    · refine ⟨r.isSome, ?_, ?_⟩
      · rcases hm : m.entry with ⟨sp, sc, t, hl, df⟩ | ⟨a, bb, k⟩ <;>
          (rw [hm] at hr; simp only [portOfEntry] at hr; simp [bootstrap_send_eq, hbs, hr])
      · rw [hiff]; simp [BootsNow, hbs, hacq]

/-- What `sendable_unspecified` answers once the memory's bound has a value. -/
theorem sendable_unspecified_spec {X M P R A : Type} (b : Bootstrap) (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList A)
    (self : Udp X M P R A) (hmode : self.bootstrap.mode = b) (m : Meta) (n : Usize) (hn : rowsI.count self.rows = ok n)
    (hrow : ∀ i, ∃ o, rowsI.row self.rows i = ok o) :
    ∃ c, Udp.sendable_unspecified ⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ self m = ok c ∧
      (c = true ↔ (unspecOf m.entry && acquiringOf b) = true ∧ BootsNow rowsI self.rows n m ∧
        fits_family m.remote m.len self.size4_max self.size6_max = ok true) := by
  unfold Udp.sendable_unspecified
  obtain ⟨c, hc, hcv⟩ := boots_spec b refM mutM refP mutP rowsI addrL self hmode m n hn hrow
  obtain ⟨f, hf, -⟩ := fits_family_ok m.remote m.len self.size4_max self.size6_max
  rw [hc]
  cases c
  · exact ⟨false, by simp, by simp only [Bool.false_eq_true, false_iff]; intro h; exact absurd (hcv.2 ⟨h.1, h.2.1⟩) (by simp)⟩
  · refine ⟨f, by simp [hf], ?_⟩
    rw [hf]
    constructor
    · intro h; subst h; exact ⟨(hcv.1 rfl).1, (hcv.1 rfl).2, rfl⟩
    · rintro ⟨-, -, h⟩; simpa using h

theorem refuse_spec {X M P R A : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList A) (BOOT : Result Bootstrap)
    (self : Udp X M P R A) (at' : Usize) (s : Socket M P) (back : Option (Socket M P) → R)
    (hrm : rowsI.row_mut self.rows at' = ok (some s, back)) (q' : Queue M P)
    (hpop : Queue.pop refM mutM refP mutP s.tx = ok q') :
    Udp.refuse ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ self at' =
      ok { self with rows := back (some { s with tx := q' }) } := by
  unfold Udp.refuse
  simp [hrm, hpop]

/-- `s1` is socket `s0` with some of the first datagrams of its send queue
dropped, each one that `unsendable` holds of. -/
def Dropped {M P : Type} (refM : core.convert.AsRef M (Slice Meta)) (unsendable : Meta → Prop)
    (s0 s1 : Socket M P) : Prop :=
  s1.port = s0.port ∧ s1.address = s0.address ∧ s1.rx = s0.rx ∧ s1.tx.meta = s0.tx.meta ∧
  s1.tx.payload = s0.tx.payload ∧ s1.tx.len.val ≤ s0.tx.len.val ∧
  ∀ met, refM.as_ref s0.tx.meta = ok met →
    (s1.tx.len.val ≠ 0 →
      s1.tx.start.val = (s0.tx.start.val + (s0.tx.len.val - s1.tx.len.val)) % met.length) ∧
    ∀ k, k < s0.tx.len.val - s1.tx.len.val → ∀ m ∈ met.val[(s0.tx.start.val + k) % met.length]?,
      unsendable m

theorem dropped_refl {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (hP : ∀ x : P, ∃ s, refP.as_ref x = ok s)
    (u : Meta → Prop) (s : Socket M P) (hinv : TxInv refM refP s.tx) : Dropped refM u s s := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, le_refl _, fun met hm => ⟨fun h => ?_, fun k hk => by omega⟩⟩
  obtain ⟨pay, hp⟩ := hP s.tx.payload
  obtain ⟨-, hst, -⟩ := hinv met pay hm hp
  rw [Nat.sub_self, Nat.add_zero, Nat.mod_eq_of_lt (hst h)]

theorem dropped_trans {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (u : Meta → Prop) (s0 s1 : Socket M P) (q' : Queue M P)
    (hm' : q'.meta = s0.tx.meta) (hp' : q'.payload = s0.tx.payload)
    (hl : q'.len.val + 1 = s0.tx.len.val)
    (hst : q'.len.val ≠ 0 → ∀ met, refM.as_ref s0.tx.meta = ok met →
      q'.start.val = (s0.tx.start.val + 1) % met.length)
    (hfront : ∀ met, refM.as_ref s0.tx.meta = ok met → ∀ m ∈ met.val[s0.tx.start.val % met.length]?, u m)
    (h : Dropped refM u { s0 with tx := q' } s1) : Dropped refM u s0 s1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6
  refine ⟨h1, h2, h3, by rw [h4, hm'], by rw [h5, hp'], by omega, fun met hm => ?_⟩
  have hm2 : refM.as_ref ({ s0 with tx := q' } : Socket M P).tx.meta = ok met := by
    simp only; rw [hm']; exact hm
  obtain ⟨hs, hk⟩ := h7 met hm2
  simp only at hs hk
  refine ⟨fun hne => ?_, fun k hk' m hmm => ?_⟩
  · have hq : q'.len.val ≠ 0 := by omega
    rw [hs hne, hst hq met hm, Nat.mod_add_mod]
    congr 1
    omega
  · rcases k with _ | k
    · exact hfront met hm m (by simpa using hmm)
    · have hq : q'.len.val ≠ 0 := by omega
      apply hk k (by omega) m
      rw [hst hq met hm, Nat.mod_add_mod]
      rw [show s0.tx.start.val + 1 + k = s0.tx.start.val + (k + 1) by omega]
      exact hmm

/-- What `prepare` gives when `send_error = none`: it leaves the rows
untouched, and returns either `none` (every send queue is empty, or the next
datagram is not sendable, left for `pull` to refuse up) or the first datagram
of a socket it may send: from the source `resolved` gives, not initializing,
or, for a datagram that names 0.0.0.0 under its socket's bootstrap permission
while the socket holds it (`sendable_unspecified`), from 0.0.0.0 and
initializing. -/
theorem prepare_spec {X M P R A : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList A) (b : Bootstrap)
    (hM : Lawful refM mutM) (hP : Lawful refP mutP) (hlaw : RowsLaw rowsI) (n : Usize)
    (self : Udp X M P R A) (hmode : self.bootstrap.mode = b) (now : U64)
    (hn : rowsI.count self.rows = ok n) (hse : self.send_error = none)
    (hdef : self.deferred_at = core.num.U64.MAX)
    (hinv : ∀ i s, i.val < n.val → rowsI.row self.rows i = ok (some s) → TxInv refM refP s.tx) :
    ∃ o self1, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare ⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ self now = ok (o, self1) ∧
      self1.rows = self.rows ∧ self1.turn = self.turn ∧ self1.source4 = self.source4 ∧
      self1.source6 = self.source6 ∧ self1.size4_max = self.size4_max ∧
      self1.size6_max = self.size6_max ∧ self1.send_error = self.send_error ∧
      self1.send_error_at = self.send_error_at ∧ self1.addresses = self.addresses ∧
      self1.bootstrap = self.bootstrap ∧
      match o with
      | none =>
          (∀ i s, i.val < n.val → rowsI.row self1.rows i = ok (some s) → s.tx.len = 0#usize) ∨
          ∃ at' s met m, at'.val < n.val ∧ rowsI.row self1.rows at' = ok (some s) ∧
            s.tx.len ≠ 0#usize ∧ refM.as_ref s.tx.meta = ok met ∧
            met.val[s.tx.start.val]? = some m ∧
            ((unspecOf m.entry && acquiringOf b) = false ∧
              Udp.sendable ⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ self m = ok false ∨
             (unspecOf m.entry && acquiringOf b) = true ∧
              (¬ BootsNow rowsI self.rows n m ∨
               fits_family m.remote m.len self.size4_max self.size6_max = ok false))
      | some h => ∃ at' s met m i rq, self1.chosen = at' ∧ at'.val < n.val ∧
          rowsI.row self1.rows at' = ok (some s) ∧ s.tx.len ≠ 0#usize ∧
          refM.as_ref s.tx.meta = ok met ∧ met.val[s.tx.start.val]? = some m ∧
          HEADER + m.len = ok i ∧ h = ⟨i, rq, 0#usize⟩ ∧
          ((unspecOf m.entry && acquiringOf b) = false ∧
            Udp.sendable ⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ self1 m = ok true ∧
            (∃ addrR, resolved m.local self1.source4 self1.source6 = ok addrR ∧
              send_of addrR m.remote m.entry i false = ok rq) ∨
           (unspecOf m.entry && acquiringOf b) = true ∧
            BootsNow rowsI self1.rows n m ∧
            fits_family m.remote m.len self1.size4_max self1.size6_max = ok true ∧
            send_of m.local m.remote m.entry i true = ok rq) := by
  have hrow : ∀ i, ∃ o, rowsI.row self.rows i = ok o := fun i => by
    obtain ⟨o, _, h, _⟩ := hlaw.1 self.rows i
    exact ⟨o, h⟩
  set a0 : Usize := if self.turn < n then self.turn else 0#usize with ha0
  obtain ⟨r, hr, hm⟩ := next_sender_loop_spec (X := X) refM mutM refP mutP rowsI addrL (ok b) self.rows n a0.val hrow n.val a0 0#usize
    (by simp) (by simp) (fun h => by
      simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
      rw [Nat.mod_eq_of_lt]
      rw [ha0]; split
      · scalar_tac
      · simp only [show (0#usize).val = 0 from rfl]; simpa using h)
  have hns : Udp.next_sender ⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ self = ok r := by
    unfold Udp.next_sender
    simp only [hn, bind_ok]
    rw [show (if self.turn < n then ok self.turn else ok 0#usize : Result Usize) = ok a0 by
      rw [ha0]; split <;> rfl, bind_ok, hr]
  rcases r with _ | at'
  · refine ⟨none, { self with chosen := core.num.Usize.MAX }, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Or.inl ?_⟩
    · unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      simp [hse, hdef, hns]
    · intro i s hi hs
      obtain ⟨k, hk, hkv⟩ := reach a0.val n.val i.val hi
      exact hm k (by simp) hk i hkv.symm s hs
  · obtain ⟨hatn, s, hs, hne⟩ := hm
    obtain ⟨met, -, hmet, -, -⟩ := hM s.tx.meta
    obtain ⟨pay, -, hpay, -, -⟩ := hP s.tx.payload
    have hti := hinv at' s hatn hs
    obtain ⟨hl, hst, hk⟩ := hti met pay hmet hpay
    have hne' : s.tx.len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq (by simpa using e))
    have hst' := hst hne'
    have hfront := front_spec refM mutM refP mutP s.tx met hmet hne hst'
    have hfirst : Udp.first ⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ self at' =
        ok (some (met.val[s.tx.start.val]'hst')) := by
      unfold Udp.first
      simp [hs, hfront]
    set m := met.val[s.tx.start.val]'hst' with hmdef
    have hmm : met.val[s.tx.start.val]? = some m := by
      rw [hmdef]; simp [List.getElem?_eq_getElem hst']
    have hus := unspecified_source_spec b refM mutM refP mutP rowsI addrL m self.bootstrap hmode
    obtain ⟨f, hf, hfv⟩ := fits_family_ok m.remote m.len self.size4_max self.size6_max
    have hsmall : f = true → m.len.val + 8 ≤ Udp.maxLength := hfv
    cases hu : (unspecOf m.entry && acquiringOf b)
    · rw [hu] at hus
      obtain ⟨c, hc, hcv⟩ := sendable_spec refM mutM refP mutP rowsI addrL (ok b) self m
      cases c
      · refine ⟨none, { self with chosen := core.num.Usize.MAX }, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          Or.inr ⟨at', s, met, m, hatn, hs, hne, hmet, hmm, Or.inl ⟨hu, hc⟩⟩⟩
        unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        simp [hse, hdef, hns, hfirst, hus, hc]
      · have hfit : f = true := by
          have := (hcv.1 rfl).2; rw [hf, Result.ok.injEq] at this; exact this
        have hsm := hsmall hfit
        obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by
          simp only [Udp.maxLength] at hsm; simp only [HEADER]; scalar_tac))
        obtain ⟨addrR, haddrR⟩ := resolved_spec m.local self.source4 self.source6
        obtain ⟨l, hl⟩ : ∃ l, fictionet_interface_datagrams.length i = ok l := by
          unfold fictionet_interface_datagrams.length; simp only [lift, bind_ok]; split <;> exact ⟨_, rfl⟩
        obtain ⟨rq, hrq⟩ : ∃ rq, send_of addrR m.remote m.entry i false = ok rq := by
          unfold send_of; split <;> simp [hl]
        refine ⟨some ⟨i, rq, 0#usize⟩, { self with chosen := at' }, ?_, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, at', s, met, m, i, rq, rfl, hatn, hs, hne, hmet, hmm, hi, rfl,
          Or.inl ⟨hu, ?_, addrR, haddrR, hrq⟩⟩
        · unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          simp [hse, hdef, hns, hfirst, hus, hc, haddrR, hi, hrq]
        · obtain ⟨c', hc', hcv'⟩ := sendable_spec refM mutM refP mutP rowsI addrL (ok b) { self with chosen := at' } m
          rw [hc', hcv'.2 (hcv.1 rfl)]
    · rw [hu] at hus
      obtain ⟨c, hsu, hcv⟩ := sendable_unspecified_spec b refM mutM refP mutP rowsI addrL self hmode m n hn hrow
      cases c
      · have hnot : ¬ BootsNow rowsI self.rows n m ∨
            fits_family m.remote m.len self.size4_max self.size6_max = ok false := by
          by_cases hB : BootsNow rowsI self.rows n m
          · right
            cases f
            · exact hf
            · exact absurd (hcv.2 ⟨hu, hB, hf⟩) (by simp)
          · exact Or.inl hB
        refine ⟨none, { self with chosen := core.num.Usize.MAX }, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          Or.inr ⟨at', s, met, m, hatn, hs, hne, hmet, hmm, Or.inr ⟨hu, hnot⟩⟩⟩
        unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        simp [hse, hdef, hns, hfirst, hus, Udp.prepare_unspecified, hsu]
      · obtain ⟨-, hB, hfit⟩ := hcv.1 rfl
        have hsm := hsmall (by rw [hf, Result.ok.injEq] at hfit; exact hfit)
        obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by
          simp only [Udp.maxLength] at hsm; simp only [HEADER]; scalar_tac))
        obtain ⟨l, hl⟩ : ∃ l, fictionet_interface_datagrams.length i = ok l := by
          unfold fictionet_interface_datagrams.length; simp only [lift, bind_ok]; split <;> exact ⟨_, rfl⟩
        obtain ⟨rq, hrq⟩ : ∃ rq, send_of m.local m.remote m.entry i true = ok rq := by
          unfold send_of; split <;> simp [hl]
        refine ⟨some ⟨i, rq, 0#usize⟩, { self with chosen := at' }, ?_, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, at', s, met, m, i, rq, rfl, hatn, hs, hne, hmet, hmm, hi, rfl,
          Or.inr ⟨hu, hB, hfit, hrq⟩⟩
        unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        simp [hse, hdef, hns, hfirst, hus, Udp.prepare_unspecified, hsu, hi, hrq]

/-- A source `source_ok` accepts, as `resolved` gives it: of the remote's
family, and the interface's nonzero non-group address. -/
theorem source_facts (l r : fictionet_core.addresses.Address) (s4 : U32) (s6 : U128)
    (hok : source_ok l r s4 s6 = ok true) (x : fictionet_core.addresses.Address)
    (hx : resolved l s4 s6 = ok x) :
    (∃ A, SameIp x r A) ∧
      (match (generalizing := false) x with
          | .V4 u => core.num.U32.from_be_bytes u = s4 ∧ s4 ≠ 0#u32
          | .V6 u => core.num.U128.from_be_bytes u = s6 ∧ s6 ≠ 0#u128) ∧
        (toAddress x).groupAddress = false ∧ (toAddress x).zero = false := by
  unfold source_ok at hok
  rcases l with a | a <;> rcases r with y | y
  · obtain ⟨g, hg, -⟩ := group4_spec s4
    simp only [lift, bind_ok, hg, Result.ok.injEq, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq, Bool.or_eq_true] at hok
    obtain ⟨⟨hs40, hgf⟩, hn⟩ := hok
    have hxv : x = .V4 (core.num.U32.to_be_bytes s4) ∨ (x = .V4 a ∧ core.num.U32.from_be_bytes a = s4) := by
      unfold resolved fictionet_core.addresses.Address.v4 at hx
      by_cases h0 : core.num.U32.from_be_bytes a = 0#u32
      · simp only [lift, bind_ok, h0, ↓reduceIte, Result.ok.injEq] at hx
        exact Or.inl hx.symm
      · simp only [lift, bind_ok, h0, ↓reduceIte, Result.ok.injEq] at hx
        rcases hn with hn | hn
        · exact absurd hn h0
        · exact Or.inr ⟨hx.symm, hn⟩
    have hnum : ∃ u, x = .V4 u ∧ core.num.U32.from_be_bytes u = s4 := by
      rcases hxv with h | ⟨h, hn⟩
      · exact ⟨_, h, from_to_u32 s4⟩
      · exact ⟨a, h, hn⟩
    obtain ⟨u, rfl, hu⟩ := hnum
    refine ⟨⟨.v4 (octs u.val) (octs y.val) (by simp) (by simp), rfl, rfl⟩, ⟨hu, hs40⟩, ?_, ?_⟩
    · obtain ⟨g2, hg2, hg2v⟩ := group_spec (.V4 u)
      simp only [lift, bind_ok, hu, hg, Result.ok.injEq] at hg2
      rw [← hg2v, ← hg2]
      simpa using hgf
    · cases hz : (toAddress (.V4 u)).zero
      · rfl
      · exfalso
        apply hs40
        apply UScalar.eq_of_val_eq
        rw [← hu, CodecMeaning.u32_from_be_bytes]
        have hall : ∀ b ∈ u.val, b = 0#u8 := by
          intro b hb
          have hmem : (⟨b.bv⟩ : UInt8) ∈ octs u.val := List.mem_map.2 ⟨b, hb, rfl⟩
          simp only [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, List.all_eq_true,
            beq_iff_eq] at hz
          have h0 := hz _ hmem
          apply UScalar.eq_of_val_eq
          simpa [UInt8.toNat] using h0
        have hlist : u.val = List.replicate 4 0#u8 := List.eq_replicate_iff.2 ⟨u.property, hall⟩
        rw [hlist]; decide
  · simp at hok
  · simp at hok
  · obtain ⟨g, hg, -⟩ := group6_spec s6
    simp only [lift, bind_ok, hg, Result.ok.injEq, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq, Bool.or_eq_true] at hok
    obtain ⟨⟨hs0, hgf⟩, hn⟩ := hok
    have hxv : x = .V6 (core.num.U128.to_be_bytes s6) ∨
        (x = .V6 a ∧ core.num.U128.from_be_bytes a = s6) := by
      unfold resolved fictionet_core.addresses.Address.v6 at hx
      by_cases h0 : core.num.U128.from_be_bytes a = 0#u128
      · simp only [lift, bind_ok, h0, ↓reduceIte, Result.ok.injEq] at hx
        exact Or.inl hx.symm
      · simp only [lift, bind_ok, h0, ↓reduceIte, Result.ok.injEq] at hx
        rcases hn with hn | hn
        · exact absurd hn h0
        · exact Or.inr ⟨hx.symm, hn⟩
    have hnum : ∃ u, x = .V6 u ∧ core.num.U128.from_be_bytes u = s6 := by
      rcases hxv with h | ⟨h, hn⟩
      · exact ⟨_, h, from_to_u128 s6⟩
      · exact ⟨a, h, hn⟩
    obtain ⟨u, rfl, hu⟩ := hnum
    refine ⟨⟨.v6 (octs u.val) (octs y.val) (by simp) (by simp), rfl, rfl⟩, ⟨hu, hs0⟩, ?_, ?_⟩
    · obtain ⟨g2, hg2, hg2v⟩ := group_spec (.V6 u)
      simp only [lift, bind_ok, hu, hg, Result.ok.injEq] at hg2
      rw [← hg2v, ← hg2]
      simpa using hgf
    · cases hz : (toAddress (.V6 u)).zero
      · rfl
      · exfalso
        apply hs0
        apply UScalar.eq_of_val_eq
        rw [← hu, CodecMeaning.u128_from_be_bytes]
        have hall : ∀ b ∈ u.val, b = 0#u8 := by
          intro b hb
          have hmem : (⟨b.bv⟩ : UInt8) ∈ octs u.val := List.mem_map.2 ⟨b, hb, rfl⟩
          simp only [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, List.all_eq_true,
            beq_iff_eq] at hz
          have h0 := hz _ hmem
          apply UScalar.eq_of_val_eq
          simpa [UInt8.toNat] using h0
        have hlist : u.val = List.replicate 16 0#u8 := List.eq_replicate_iff.2 ⟨u.property, hall⟩
        rw [hlist]; decide

theorem checksumAddrs_eq (A : Udp.IpAddrs) : ({ addrs := A } : Udp.SendCtx).checksumAddrs = A := by
  cases A <;> rfl

set_option quotPrecheck false in
/-- The translated addresses given to IP are the spec's IP addresses. -/
scoped notation:max "ipOf " src:max dst:max A:max =>
  match (generalizing := false) src, dst, A with
  | fictionet_core.addresses.Address.V4 s, fictionet_core.addresses.Address.V4 d,
      Udp.IpAddrs.v4 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
  | fictionet_core.addresses.Address.V6 s, fictionet_core.addresses.Address.V6 d,
      Udp.IpAddrs.v6 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
  | _, _, _ => False

theorem ipOf_eq (src dst : fictionet_core.addresses.Address) (A : Udp.IpAddrs) :
    (ipOf src dst A) = SameIp src dst A := by
  rcases src with ⟨_⟩ | ⟨_⟩ <;> rcases dst with ⟨_⟩ | ⟨_⟩ <;> cases A <;> rfl

/-- A datagram that `fits_family` refuses does not fit by `rfc/udp`'s
`SendFits`, for any send it stands for. -/
theorem fits_false_rfc (m : Meta) (z4 z6 : Usize)
    (hnf : fits_family m.remote m.len z4 z6 = ok true → False) :
    ∀ (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest),
      req.destination.isV4 = (match (generalizing := false) m.remote with
        | .V4 _ => true | .V6 _ => false) →
      req.data.length = m.len.val → req.options = [] → req.srcPort < 65536 →
      req.dstPort < 65536 → f.localFragmentation = false → f.route = [] →
      f.mmsS = (match (generalizing := false) m.remote with
        | .V4 _ => z4.val | .V6 _ => z6.val) →
      ¬ Udp.Host.SendFits f req := by
  intro f req h1 h2 h3 h4 h5 h6 hroute h7 hfits
  obtain ⟨b3, hb3, hb3v⟩ : ∃ b3, fits_family m.remote m.len z4 z6 = ok b3 ∧
      (b3 = true ↔ Udp.Host.SendFits f req) := by
    revert h1 h7
    rcases m.remote with a | a <;> intro h1 h7
    · exact UdpLayerSend.fits_family_rfc (.V4 a) m.len z4 z6 f req h1 h2
        h3 hroute h4 h5 h6 h7
    · exact UdpLayerSend.fits_family_rfc (.V6 a) m.len z4 z6 f req h1 h2
        h3 hroute h4 h5 h6 h7
  exact hnf (by rw [hb3, hb3v.2 hfits])

theorem unsendable_rfc {X M P R A : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList A) (BOOT : Result Bootstrap)
    (self : Udp X M P R A) (m : Meta) (h : Udp.sendable ⟨BOOT, refM, mutM, refP, mutP, rowsI, addrL⟩ self m = ok false) :
    source_ok m.local m.remote self.source4 self.source6 = ok false ∨
      ∀ (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest),
        req.destination.isV4 = (match (generalizing := false) m.remote with
          | .V4 _ => true | .V6 _ => false) →
        req.data.length = m.len.val → req.options = [] → req.srcPort < 65536 →
        req.dstPort < 65536 → f.localFragmentation = false → f.route = [] →
        f.mmsS = (match (generalizing := false) m.remote with
          | .V4 _ => self.size4_max.val | .V6 _ => self.size6_max.val) →
        ¬ Udp.Host.SendFits f req := by
  have hbv := sendable_iff refM mutM refP mutP rowsI addrL BOOT self m false h
  obtain ⟨c, hc⟩ := source_ok_ok m.local m.remote self.source4 self.source6
  cases c
  · exact Or.inl hc
  · right
    exact fits_false_rfc m self.size4_max self.size6_max (fun hf => by
      have := hbv.2 ⟨Or.inr hc, hf⟩; cases this)


set_option quotPrecheck false in
/-- The rows read back what is written back (`RowsLaw`). -/
scoped notation:max "rowsLaw " r:max =>
  (∀ t i, ∃ o back, fictionet_core.layer.Rows.row r t i = ok o ∧
    fictionet_core.layer.Rows.row_mut r t i = ok (o, back)) ∧
  ∀ t i s back, fictionet_core.layer.Rows.row_mut r t i = ok (some s, back) → ∀ s',
    fictionet_core.layer.Rows.count r (back (some s')) = fictionet_core.layer.Rows.count r t ∧
    ∀ j, fictionet_core.layer.Rows.row r (back (some s')) j =
      if j = i then ok (some s') else fictionet_core.layer.Rows.row r t j

set_option quotPrecheck false in
/-- A send queue's integrity (`TxInv`). -/
scoped notation:max "txInv " rm:max rp:max q:max =>
  ∀ met pay, core.convert.AsRef.as_ref rm (Queue.meta q) = ok met →
    core.convert.AsRef.as_ref rp (Queue.payload q) = ok pay →
    (Queue.len q).val ≤ Slice.length met ∧
    ((Queue.len q).val ≠ 0 → (Queue.start q).val < Slice.length met) ∧
    ∀ k, k < (Queue.len q).val → ∀ m ∈ met.val[((Queue.start q).val + k) % Slice.length met]?,
      (Meta.offset m).val + (Meta.len m).val ≤ Slice.length pay ∧
        ∃ sp sc t hl df, Meta.entry m = Entry.Outbound sp sc t hl df

set_option quotPrecheck false in
/-- Core's address as `rfc/udp`'s host address. -/
scoped notation:max "hostAddr " x:max =>
  match (generalizing := false) x with
  | fictionet_core.addresses.Address.V4 u => Udp.Host.Address.v4 (octs u.val) (by simp)
  | fictionet_core.addresses.Address.V6 u => Udp.Host.Address.v6 (octs u.val) (by simp)

theorem hostAddr_eq (x : fictionet_core.addresses.Address) : (hostAddr x) = toAddress x := by
  rcases x with _ | _ <;> rfl

/-- Fused `datagram.begin` + `Internet.copy` + `datagram.seal` (with computed
checksum) encodes a UDP datagram identically to `datagram.write`. -/
theorem begin_copy_seal_rfc (net : fictionet_proto_udp.datagram.Addresses) (A : Udp.IpAddrs)
    (ha : match (generalizing := false) net, A with
      | .V4 s d, .v4 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
      | .V6 s d, .v6 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
      | _, _ => False)
    (src dst : Std.U16) (length : Usize) (d out : Slice U8)
    (hlen : length.val = 8 + d.length) (hout : out.length = length.val) (hmax : length.val ≤ 65535) :
    ∃ (sum0 sum1 : fictionet_codec.checksum.Internet) (s2 s3 out2 : Slice U8)
      (imb : Slice U8 → Slice U8) (cnt : Usize),
      fictionet_proto_udp.datagram.begin net src dst length = ok sum0 ∧
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out { start := HEADER } =
        ok (s2, imb) ∧
      fictionet_codec.checksum.Internet.copy sum0 d s2 = ok (cnt, sum1, s3) ∧
      fictionet_proto_udp.datagram.seal src dst (UScalar.cast .U16 length)
        fictionet_proto_udp.datagram.Checksum.Computed sum1 (imb s3) = ok out2 ∧
      octs out2.val = Udp.layout ⟨src.val, dst.val, octs d.val⟩
        (Udp.transmittedChecksum (Udp.computedChecksum A
          (Udp.layout ⟨src.val, dst.val, octs d.val⟩ 0))) ∧
      Udp.Encodes { addrs := A } ⟨src.val, dst.val, octs d.val⟩ (octs out2.val) := by
  have hHv : HEADER.val = 8 := by simp only [HEADER]; rfl
  have hmod : length.val % 65536 = length.val := Nat.mod_eq_of_lt (by omega)
  have hcast : (UScalar.cast UScalarTy.U16 length).val = length.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
  obtain ⟨sum0, hbegin, hholds0⟩ := ok_of_spec (UdpDatagram.begin_spec net src dst length)
  rw [hmod] at hholds0
  obtain ⟨⟨s2, imb⟩, hs2, hs2v, hs2l, himb⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
      ({ start := HEADER } : core.ops.range.RangeFrom Usize) out
      (by show HEADER.val ≤ out.length; rw [hHv]; omega))
  have hs2eq : d.val.length = s2.val.length := by
    have : s2.val.length = out.length - HEADER.val := hs2l
    rw [this, hout, hlen, hHv]
    show d.length = 8 + d.length - 8
    omega
  have hsz : d.val.length + 8 ≤ Usize.max := by
    show d.length + 8 ≤ Usize.max
    have hmx : 65535 ≤ Usize.max := by
      rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
    omega
  obtain ⟨⟨cnt, sum1, s3⟩, hcopy, _, hsum1, hs3v⟩ := ok_of_spec
    (CodecMeaning.copy_spec sum0 d s2 hs2eq hsz)
  dsimp only at hsum1 hs3v
  have hholds1 : CodecMeaning.Holds sum1
      (UdpDatagram.pseudoBytes net length.val ++ Wire.beBytes 2 src.val ++
        Wire.beBytes 2 dst.val ++ Wire.beBytes 2 length.val ++ [0#u8, 0#u8] ++ d.val) :=
    hsum1 ▸ CodecMeaning.holds_foldl d.val sum0 _ hholds0
  have himb_val : (imb s3).val = out.val.take 8 ++ d.val := by
    rw [himb, hs3v]
    simp only [List.setSlice!, hHv]
    have hl : out.val.length = 8 + d.val.length := by
      show out.length = 8 + d.length; omega
    simp [hl]
  have h8 : 8 ≤ (imb s3).length := by
    show 8 ≤ (imb s3).val.length
    rw [himb_val, List.length_append, List.length_take]
    have : 8 ≤ out.val.length := by show 8 ≤ out.length; omega
    omega
  have hdrop : (imb s3).val.drop 8 = d.val := by
    rw [himb_val]
    have ht : (out.val.take 8).length = 8 := by
      rw [List.length_take]
      have : 8 ≤ out.val.length := by show 8 ≤ out.length; omega
      omega
    exact List.drop_left' ht
  obtain ⟨out2, hseal, hout2⟩ := ok_of_spec
    (UdpDatagram.seal_spec src dst (UScalar.cast .U16 length) .Computed sum1 _
      (fun _ => hholds1) (imb s3) h8)
  rw [hcast, hdrop] at hout2
  have hlen8 : Udp.headerLen + (octs d.val).length = length.val := by
    simp only [List.length_map, Udp.headerLen]; show 8 + d.length = _; omega
  have hck : Wire.internetChecksum
      (UdpDatagram.pseudoBytes net length.val ++ Wire.beBytes 2 src.val ++
        Wire.beBytes 2 dst.val ++ Wire.beBytes 2 length.val ++ [0#u8, 0#u8] ++ d.val) =
      Udp.computedChecksum A (Udp.layout ⟨src.val, dst.val, octs d.val⟩ 0) := by
    unfold Udp.computedChecksum
    rw [UdpDatagram.toWire_append, UdpDatagram.pseudoBytes_spec net A ha, Udp.layout, hlen8]
    have hlay : Udp.beBytes 2 src.val ++ Udp.beBytes 2 dst.val ++
        Udp.beBytes 2 length.val ++ Udp.beBytes 2 0 ++ octs d.val =
        octs (Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
          Wire.beBytes 2 length.val ++ Wire.beBytes 2 0 ++ d.val) := by
      simp only [List.map_append, UdpDatagram.octs_be2]
    rw [hlay, UdpDatagram.zeroField_octs, List.length_map]
    have hll : (Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
        Wire.beBytes 2 length.val ++ Wire.beBytes 2 0 ++ d.val).length = length.val := by
      simp only [List.length_append, Wire.beBytes, List.length_cons, List.length_nil]
      show 2 + 2 + 2 + 2 + d.length = _; omega
    have htake : (Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
        Wire.beBytes 2 length.val ++ Wire.beBytes 2 0 ++ d.val).take 6 =
        Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++ Wire.beBytes 2 length.val := by
      simp [Wire.beBytes]
    have hdrop' : (Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
        Wire.beBytes 2 length.val ++ Wire.beBytes 2 0 ++ d.val).drop 8 = d.val := by
      simp [Wire.beBytes]
    rw [hll, htake, hdrop']
    simp only [List.append_assoc]
  have hout_lay : octs out2.val = Udp.layout ⟨src.val, dst.val, octs d.val⟩
      (Udp.transmittedChecksum (Udp.computedChecksum A
        (Udp.layout ⟨src.val, dst.val, octs d.val⟩ 0))) := by
    rw [hout2, Udp.layout, hlen8, hck]
    simp only [List.map_append, UdpDatagram.octs_be2, List.append_assoc]
  have henc : Udp.Encodes { addrs := A } ⟨src.val, dst.val, octs d.val⟩ (octs out2.val) := by
    refine ⟨?_, ?_, by rw [hlen8]; exact hmax,
      Udp.transmittedChecksum (Udp.computedChecksum A
        (Udp.layout ⟨src.val, dst.val, octs d.val⟩ 0)), hout_lay, Or.inl ?_⟩
    · have := src.hBounds; simp only [UScalarTy.numBits] at this; omega
    · have := dst.hBounds; simp only [UScalarTy.numBits] at this; omega
    · rw [checksumAddrs_eq]
  exact ⟨sum0, sum1, s2, s3, out2, imb, cnt, hbegin, hs2, hcopy, hseal, hout_lay, henc⟩

theorem toAddress_v4_not_zero (u : Std.Array U8 4#usize) (h : core.num.U32.from_be_bytes u ≠ 0#u32) :
    (toAddress (.V4 u)).zero = false := by
  cases hz : (toAddress (.V4 u)).zero
  · rfl
  · exfalso
    apply h
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.u32_from_be_bytes]
    have hall : ∀ b ∈ u.val, b = 0#u8 := by
      intro b hb
      have hmem : (⟨b.bv⟩ : UInt8) ∈ octs u.val := List.mem_map.2 ⟨b, hb, rfl⟩
      simp only [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, List.all_eq_true,
        beq_iff_eq] at hz
      have h0 := hz _ hmem
      apply UScalar.eq_of_val_eq
      simpa [UInt8.toNat] using h0
    have hlist : u.val = List.replicate 4 0#u8 := List.eq_replicate_iff.2 ⟨u.property, hall⟩
    rw [hlist]; decide

theorem toAddress_v6_not_zero (u : Std.Array U8 16#usize)
    (h : core.num.U128.from_be_bytes u ≠ 0#u128) : (toAddress (.V6 u)).zero = false := by
  cases hz : (toAddress (.V6 u)).zero
  · rfl
  · exfalso
    apply h
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.u128_from_be_bytes]
    have hall : ∀ b ∈ u.val, b = 0#u8 := by
      intro b hb
      have hmem : (⟨b.bv⟩ : UInt8) ∈ octs u.val := List.mem_map.2 ⟨b, hb, rfl⟩
      simp only [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, List.all_eq_true,
        beq_iff_eq] at hz
      have h0 := hz _ hmem
      apply UScalar.eq_of_val_eq
      simpa [UInt8.toNat] using h0
    have hlist : u.val = List.replicate 16 0#u8 := List.eq_replicate_iff.2 ⟨u.property, hall⟩
    rw [hlist]; decide

/-- A source among the host's other addresses (`OtherAddr`), as `resolved`
gives it: itself, of the remote's family, nonzero, not a group address when
none of the host's addresses is one, and not an initialization send when the
host holds no IPv4 address of its own while the interface has none. -/
theorem other_facts (l r : fictionet_core.addresses.Address) (s4 : U32) (s6 : U128)
    (v4 : Slice U32) (v6 : Slice U128) (hoth : OtherAddr v4 v6 l r)
    (hg4 : ∀ x ∈ v4.val, group4 x = ok false ∧ (s4 = 0#u32 → x = 0#u32))
    (hg6 : ∀ x ∈ v6.val, group6 x = ok false)
    (x : fictionet_core.addresses.Address) (hx : resolved l s4 s6 = ok x) :
    x = l ∧ (∃ A, SameIp x r A) ∧
      (match (generalizing := false) x with
        | .V4 u => core.num.U32.from_be_bytes u ≠ 0#u32 ∧ core.num.U32.from_be_bytes u ∈ v4.val
        | .V6 u => core.num.U128.from_be_bytes u ≠ 0#u128 ∧
            core.num.U128.from_be_bytes u ∈ v6.val) ∧
      (toAddress x).groupAddress = false ∧ (toAddress x).zero = false := by
  rcases l with u | u <;> rcases r with y | y <;> simp only [OtherAddr] at hoth
  · obtain ⟨hne, hmem⟩ := hoth
    unfold resolved at hx
    simp only [lift, bind_ok, hne, ↓reduceIte, Result.ok.injEq] at hx
    subst hx
    obtain ⟨hg, hz4⟩ := hg4 _ hmem
    refine ⟨rfl, ⟨.v4 (octs u.val) (octs y.val) (by simp) (by simp), rfl, rfl⟩, ⟨hne, hmem⟩, ?_,
      toAddress_v4_not_zero u hne⟩
    obtain ⟨g2, hg2, hg2v⟩ := group_spec (.V4 u)
    simp only [lift, bind_ok, hg, Result.ok.injEq] at hg2
    rw [← hg2v, ← hg2]
  · obtain ⟨hne, hmem⟩ := hoth
    unfold resolved at hx
    simp only [lift, bind_ok, hne, ↓reduceIte, Result.ok.injEq] at hx
    subst hx
    have hg := hg6 _ hmem
    refine ⟨rfl, ⟨.v6 (octs u.val) (octs y.val) (by simp) (by simp), rfl, rfl⟩, ⟨hne, hmem⟩, ?_,
      toAddress_v6_not_zero u hne⟩
    obtain ⟨g2, hg2, hg2v⟩ := group_spec (.V6 u)
    simp only [lift, bind_ok, hg, Result.ok.injEq] at hg2
    rw [← hg2v, ← hg2]

theorem send_rfc_core {X M P R A : Type}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList A) (b : Bootstrap)
    (self : Udp X M P R A) (hmode : self.bootstrap.mode = b) (now : U64) (n : Usize)
    (hM : lawful refM mutM) (hP : lawful refP mutP) (hRows : rowsLaw rowsI)
    (hn : rowsI.count self.rows = ok n) (hse : self.send_error = none)
    (hdef : self.deferred_at = core.num.U64.MAX)
    (hq : ∀ i s, i.val < n.val → rowsI.row self.rows i = ok (some s) → txInv refM refP s.tx)
    (haddrs : ∃ v4 v6, addrL.ipv4 self.addresses = ok v4 ∧ addrL.ipv6 self.addresses = ok v6 ∧
      (∀ x ∈ v4.val, group4 x = ok false ∧ (self.source4 = 0#u32 → x = 0#u32)) ∧
      (∀ x ∈ v6.val, group6 x = ok false) ∧
      ∀ i s met m, i.val < n.val → rowsI.row self.rows i = ok (some s) → s.tx.len ≠ 0#usize →
        refM.as_ref s.tx.meta = ok met → met.val[s.tx.start.val]? = some m →
        (unspecOf m.entry && acquiringOf b) = true ∨
        source_ok m.local m.remote self.source4 self.source6 = ok true ∨
          (match (generalizing := false) m.local, m.remote with
            | .V4 u, .V4 _ =>
                core.num.U32.from_be_bytes u ≠ 0#u32 ∧ core.num.U32.from_be_bytes u ∈ v4.val
            | .V6 u, .V6 _ =>
                core.num.U128.from_be_bytes u ≠ 0#u128 ∧ core.num.U128.from_be_bytes u ∈ v6.val
            | _, _ => False)) :
    ∃ o self1,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare ⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ self now = ok (o, self1) ∧
      self1.rows = self.rows ∧
      match o with
      | none =>
          (∀ i s, i.val < n.val → rowsI.row self1.rows i = ok (some s) → s.tx.len = 0#usize) ∨
          ∃ i s met m, i.val < n.val ∧ rowsI.row self1.rows i = ok (some s) ∧
            s.tx.len ≠ 0#usize ∧ refM.as_ref s.tx.meta = ok met ∧
            met.val[s.tx.start.val]? = some m ∧
            ((unspecOf m.entry && acquiringOf b) = false ∧
                source_ok m.local m.remote self.source4 self.source6 = ok false ∨
              (unspecOf m.entry && acquiringOf b) = true ∧
                ¬ BootsNow rowsI self.rows n m ∨
              ∀ (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest),
                req.destination.isV4 = (match (generalizing := false) m.remote with
                  | .V4 _ => true | .V6 _ => false) →
                req.data.length = m.len.val → req.options = [] → req.srcPort < 65536 →
                req.dstPort < 65536 → f.localFragmentation = false → f.route = [] →
                f.mmsS = (match (generalizing := false) m.remote with
                  | .V4 _ => self.size4_max.val | .V6 _ => self.size6_max.val) →
                ¬ Udp.Host.SendFits f req)
      | some h => h.requested.protocol.val = Udp.protocolNumber.toNat ∧
          ∃ i s met pay m sp sc tos hl df, i.val < n.val ∧ rowsI.row self1.rows i = ok (some s) ∧
            s.tx.len ≠ 0#usize ∧ refM.as_ref s.tx.meta = ok met ∧
            refP.as_ref s.tx.payload = ok pay ∧ met.val[s.tx.start.val]? = some m ∧
            m.entry = .Outbound sp sc tos hl df ∧ h.requested.tos = tos ∧ h.requested.hop_limit = hl ∧
            h.requested.dont_fragment = df ∧ h.requested.destination = m.remote ∧
            ((resolved m.local self.source4 self.source6 = ok h.requested.source ∧
              (match (generalizing := false) h.requested.source with
                | .V4 u => (core.num.U32.from_be_bytes u = self.source4 ∧ self.source4 ≠ 0#u32) ∨
                    ∃ v4, addrL.ipv4 self.addresses = ok v4 ∧ core.num.U32.from_be_bytes u ≠ 0#u32 ∧
                      core.num.U32.from_be_bytes u ∈ v4.val
                | .V6 u => (core.num.U128.from_be_bytes u = self.source6 ∧ self.source6 ≠ 0#u128) ∨
                    ∃ v6, addrL.ipv6 self.addresses = ok v6 ∧ core.num.U128.from_be_bytes u ≠ 0#u128 ∧
                      core.num.U128.from_be_bytes u ∈ v6.val) ∧
              h.requested.initializing = false ∧
              (∀ f : Udp.Host.SendFacts, (hostAddr h.requested.source) ∈ f.hostAddresses →
                Udp.Host.SourceOk f (hostAddr h.requested.source) (hostAddr h.requested.destination))) ∨
             (h.requested.source = m.local ∧ h.requested.initializing = true ∧
              sc = .Unspecified ∧ b = .Acquiring ∧ AcqRow rowsI self.rows n sp ∧
              (∀ f : Udp.Host.SendFacts, f.bootstrap = true →
                Udp.Host.SourceOk f (hostAddr h.requested.source) (hostAddr h.requested.destination)))) ∧
            (∀ (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest),
              req.destination.isV4 = (match m.remote with | .V4 _ => true | .V6 _ => false) →
              req.data.length = m.len.val → req.options = [] → req.srcPort < 65536 →
              req.dstPort < 65536 → f.localFragmentation = false → f.route = [] →
              f.mmsS = (match m.remote with
                | .V4 _ => self.size4_max.val | .V6 _ => self.size6_max.val) →
              Udp.Host.SendFits f req) ∧
            h.len.val = (Udp.layout ⟨sp.val, m.port.val,
              octs ((pay.val.drop m.offset.val).take m.len.val)⟩ 0).length ∧
            ∃ A : Udp.IpAddrs, ipOf h.requested.source h.requested.destination A ∧
            ∀ out : Slice U8, out.length = h.len.val →
              ∃ self2 out',
                Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit ⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ self1 now out = ok (self2, out') ∧
                octs out'.val = Udp.layout ⟨sp.val, m.port.val,
                    octs ((pay.val.drop m.offset.val).take m.len.val)⟩
                  (Udp.transmittedChecksum (Udp.computedChecksum A (Udp.layout ⟨sp.val,
                    m.port.val, octs ((pay.val.drop m.offset.val).take m.len.val)⟩ 0))) ∧
                Udp.Encodes { addrs := A } ⟨sp.val, m.port.val,
                  octs ((pay.val.drop m.offset.val).take m.len.val)⟩ (octs out'.val) := by
  have hlaw : RowsLaw rowsI := hRows
  obtain ⟨o, self1, hprep, hrows1, ht1, hs4, hs6, hz4, hz6, hse1, hsea1, had1, hboot1, hm⟩ :=
    prepare_spec refM mutM refP mutP rowsI addrL b hM hP hlaw n self hmode now hn hse hdef
      (fun i s hi hs => hq i s hi hs)
  refine ⟨o, self1, hprep, hrows1, ?_⟩
  rcases o with _ | h
  · rcases hm with hall | ⟨at', s, met, m, hatn, hs, hne, hmet, hmm, ⟨hu, huns⟩ | ⟨hu, hbs | hnf⟩⟩
    · exact Or.inl hall
    · refine Or.inr ⟨at', s, met, m, hatn, hs, hne, hmet, hmm, ?_⟩
      rcases unsendable_rfc refM mutM refP mutP rowsI addrL (ok b) self m huns with h1 | h1
      · exact Or.inl ⟨hu, h1⟩
      · exact Or.inr (Or.inr h1)
    · exact Or.inr ⟨at', s, met, m, hatn, hs, hne, hmet, hmm, Or.inr (Or.inl ⟨hu, hbs⟩)⟩
    · refine Or.inr ⟨at', s, met, m, hatn, hs, hne, hmet, hmm, Or.inr (Or.inr ?_)⟩
      exact fits_false_rfc m self.size4_max self.size6_max (fun h1 => by rw [hnf] at h1; simp at h1)
  · obtain ⟨at', s, met, m, i, rq, hrest⟩ := hm
    obtain ⟨hch, hatn, hs, hne, hmet, hmm, hi, hh, hcase⟩ := hrest
    subst hh
    obtain ⟨pay, -, hpay, -, -⟩ := hP s.tx.payload
    have hne' : s.tx.len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq (by simpa using e))
    have hs0 : rowsI.row self.rows at' = ok (some s) := by rwa [hrows1] at hs
    obtain ⟨-, hst, hk⟩ := hq at' s hatn hs0 met pay hmet hpay
    have hst' := hst hne'
    have hmeq : m = met.val[s.tx.start.val]'hst' := by
      rw [List.getElem?_eq_getElem hst', Option.some.injEq] at hmm; exact hmm.symm
    obtain ⟨hfit, sp, sc, tos, hl, df, hent⟩ := hk 0 (by omega) m
      (by rw [Nat.add_zero, Nat.mod_eq_of_lt hst']; exact hmm)
    obtain ⟨v4, v6, had4, had6, hg4, hg6, hsrcs⟩ := haddrs
    obtain ⟨l, hl'⟩ : ∃ l, fictionet_interface_datagrams.length i = ok l := by
      unfold fictionet_interface_datagrams.length; simp only [lift, bind_ok]; split <;> exact ⟨_, rfl⟩
    have hfam : fits_family m.remote m.len self1.size4_max self1.size6_max = ok true := by
      rcases hcase with ⟨-, hsend, -⟩ | ⟨-, -, hf, -⟩
      · exact ((sendable_iff refM mutM refP mutP rowsI addrL (ok b) self1 m true hsend).1 rfl).2
      · exact hf
    have hsmall : m.len.val + 8 ≤ Udp.maxLength := by
      obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok m.remote m.len self1.size4_max self1.size6_max
      rw [hfam, Result.ok.injEq] at hb2
      exact hb2v hb2.symm
    have hHv : HEADER.val = 8 := by simp only [HEADER]; rfl
    have ihv : i.val = 8 + m.len.val := by
      obtain ⟨i', hi', hiv'⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by
        simp only [Udp.maxLength] at hsmall; simp only [HEADER]; scalar_tac))
      rw [hi, Result.ok.injEq] at hi'
      subst hi'
      rw [hiv', hHv]
    have hdatalen : ((pay.val.drop m.offset.val).take m.len.val).length = m.len.val := by
      simp only [List.length_take, List.length_drop]
      have : m.offset.val + m.len.val ≤ pay.val.length := hfit
      omega
    have hfront := front_spec refM mutM refP mutP s.tx met hmet hne hst'
    rw [← hmeq] at hfront
    -- The source IP is given, its facts, and the source `emit` writes.
    obtain ⟨src, init, hrq, hsrcIs, hemitLocal, ⟨AA, hA⟩, hgoal⟩ :
        ∃ src init, rq = (fictionet_interface_datagrams.IpSend.mk src m.remote PROTOCOL tos hl df
            () l none init : fictionet_interface_datagrams.IpSend U32 Unit) ∧
          (src = m.local ∨ resolved m.local self.source4 self.source6 = ok src) ∧
          ((Udp.boots (⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R A)
                { self1 with chosen := core.num.Usize.MAX } m = ok false ∧
              resolved m.local self1.source4 self1.source6 = ok src) ∨
            (Udp.boots (⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R A)
                { self1 with chosen := core.num.Usize.MAX } m = ok true ∧ src = m.local)) ∧
          (∃ A, SameIp src m.remote A) ∧
          ((resolved m.local self.source4 self.source6 = ok src ∧
              (match (generalizing := false) src with
                | .V4 u => (core.num.U32.from_be_bytes u = self.source4 ∧ self.source4 ≠ 0#u32) ∨
                    ∃ v4, addrL.ipv4 self.addresses = ok v4 ∧ core.num.U32.from_be_bytes u ≠ 0#u32 ∧
                      core.num.U32.from_be_bytes u ∈ v4.val
                | .V6 u => (core.num.U128.from_be_bytes u = self.source6 ∧ self.source6 ≠ 0#u128) ∨
                    ∃ v6, addrL.ipv6 self.addresses = ok v6 ∧ core.num.U128.from_be_bytes u ≠ 0#u128 ∧
                      core.num.U128.from_be_bytes u ∈ v6.val) ∧
              init = false ∧
              (∀ f : Udp.Host.SendFacts, (hostAddr src) ∈ f.hostAddresses →
                Udp.Host.SourceOk f (hostAddr src) (hostAddr m.remote))) ∨
             (src = m.local ∧ init = true ∧ sc = .Unspecified ∧ b = .Acquiring ∧
              AcqRow rowsI self.rows n sp ∧
              (∀ f : Udp.Host.SendFacts, f.bootstrap = true →
                Udp.Host.SourceOk f (hostAddr src) (hostAddr m.remote)))) := by
      rcases hcase with ⟨hu, hsend, addrR, haddrR, hrq⟩ | ⟨hu, hbs, -, hrq⟩
      · rw [hent] at hrq
        simp [send_of, hl'] at hrq
        have hus : unspecified_source (⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ :
            memory.Memory X M P R A) m self1.bootstrap = ok false := by
          rw [unspecified_source_spec b refM mutM refP mutP rowsI addrL m _ (hboot1 ▸ hmode), hu]
        rw [hs4, hs6] at haddrR
        have hsrc0 : source_ok m.local m.remote self.source4 self.source6 = ok true ∨
            OtherAddr v4 v6 m.local m.remote := by
          rcases hsrcs at' s met m hatn hs0 hne hmet hmm with h1 | h1 | h1
          · rw [hu] at h1; cases h1
          · exact Or.inl h1
          · exact Or.inr h1
        have hbo : Udp.boots (⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R A)
            { self1 with chosen := core.num.Usize.MAX } m = ok false := by
          unfold Udp.boots; simp [hus]
        refine ⟨addrR, false, hrq.symm, Or.inr haddrR,
          Or.inl ⟨hbo, by rw [hs4, hs6]; exact haddrR⟩, ?_⟩
        · rcases hsrc0 with hsok | hoth
          · obtain ⟨⟨A, hA⟩, hnum, hgrp, hzero⟩ :=
              source_facts m.local m.remote self.source4 self.source6 hsok addrR haddrR
            refine ⟨⟨A, hA⟩, Or.inl ⟨haddrR, ?_, rfl, fun f hmem => ?_⟩⟩
            · clear haddrR hA hgrp hzero
              cases addrR <;> exact Or.inl hnum
            · rw [hostAddr_eq] at hmem ⊢
              exact Or.inl ⟨hmem, hgrp, hzero⟩
          · obtain ⟨-, ⟨A, hA⟩, hmem, hgrp, hzero⟩ := other_facts m.local m.remote self.source4
              self.source6 v4 v6 hoth hg4 hg6 addrR haddrR
            refine ⟨⟨A, hA⟩, Or.inl ⟨haddrR, ?_, rfl, fun f hmem' => ?_⟩⟩
            · clear haddrR hA hgrp hzero
              cases addrR
              · exact Or.inr ⟨v4, had4, hmem⟩
              · exact Or.inr ⟨v6, had6, hmem⟩
            · rw [hostAddr_eq] at hmem' ⊢
              exact Or.inl ⟨hmem', hgrp, hzero⟩
      · rw [hent] at hrq
        simp [send_of, hl'] at hrq
        have hus : unspecified_source (⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ :
            memory.Memory X M P R A) m self1.bootstrap = ok true := by
          rw [unspecified_source_spec b refM mutM refP mutP rowsI addrL m _ (hboot1 ▸ hmode), hu]
        obtain ⟨-, hv4, hz, hbc, ⟨AA, hA⟩⟩ := bootSendOf_true hbs.1
        have hn1 : rowsI.count ({ self1 with chosen := core.num.Usize.MAX } : Udp X M P R A).rows =
            ok n := by simp only; rw [hrows1]; exact hn
        have hrow1 : ∀ j, ∃ o, rowsI.row ({ self1 with chosen := core.num.Usize.MAX } :
            Udp X M P R A).rows j = ok o := fun j => by
          obtain ⟨o, _, h, _⟩ := hlaw.1 self1.rows j
          exact ⟨o, h⟩
        obtain ⟨c, hc, hcv⟩ := boots_spec b refM mutM refP mutP rowsI addrL
          { self1 with chosen := core.num.Usize.MAX } (by rw [hboot1, hmode]) m n hn1 hrow1
        have hbo : Udp.boots (⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R A)
            { self1 with chosen := core.num.Usize.MAX } m = ok true := by
          rw [hc, hcv.2 ⟨hu, hbs⟩]
        have hacq : AcqRow rowsI self.rows n sp := by
          have h2 := hbs.2
          rw [hent] at h2
          rw [← hrows1]; exact h2
        have hmark : sc = .Unspecified ∧ b = .Acquiring := by
          rw [hent] at hu
          cases sc <;> cases b <;> simp [unspecOf, acquiringOf] at hu ⊢
        refine ⟨m.local, true, hrq.symm, Or.inl rfl,
          Or.inr ⟨hbo, rfl⟩, ⟨AA, hA⟩,
          Or.inr ⟨rfl, rfl, hmark.1, hmark.2, hacq, fun f hf => Or.inr ?_⟩⟩
        · rw [hostAddr_eq, hostAddr_eq]
          simp [Udp.Host.InitializationSend, hf, hv4, hz, hbc]
    subst hrq
    refine ⟨by show PROTOCOL.val = 17; simp only [PROTOCOL]; rfl,
      at', s, met, pay, m, sp, sc, tos, hl, df, hatn, hs, hne, hmet, hpay, hmm, hent, rfl, rfl, rfl, rfl,
      hgoal, ?_, ?_, AA, ?_, ?_⟩
    · intro f req h1 h2 h3 h4 h5 h6 hroute h7
      rw [hz4, hz6] at hfam
      revert h1 h7 hfam
      rcases m.remote with a | a <;> intro hfam h1 h7
      · obtain ⟨b3, hb3, hb3v⟩ := UdpLayerSend.fits_family_rfc (.V4 a) m.len self.size4_max
          self.size6_max f req h1 h2 h3 hroute h4 h5 h6 h7
        rw [hfam, Result.ok.injEq] at hb3
        exact hb3v.1 hb3.symm
      · obtain ⟨b3, hb3, hb3v⟩ := UdpLayerSend.fits_family_rfc (.V6 a) m.len self.size4_max
          self.size6_max f req h1 h2 h3 hroute h4 h5 h6 h7
        rw [hfam, Result.ok.injEq] at hb3
        exact hb3v.1 hb3.symm
    · show i.val = _
      rw [Udp.layout_eq, List.length_append, Udp.length_headerBytes, octs_length, hdatalen, ihv]
      rfl
    · rw [ipOf_eq]; exact hA
    · intro out hout
      obtain ⟨o', back, hrow', hrm⟩ := hlaw.1 self1.rows at'
      rw [hs, Result.ok.injEq] at hrow'
      subst hrow'
      have hout' : out.length = 8 + m.len.val := by rw [hout]; exact ihv
      have hfit' : (met.val[s.tx.start.val]'hst').offset.val +
          (met.val[s.tx.start.val]'hst').len.val ≤ pay.length := by rw [← hmeq]; exact hfit
      obtain ⟨d, hd, hdv⟩ := front_data_spec refM mutM refP mutP s.tx met pay hmet hpay hne hst'
        hfit' (by rw [← hmeq]; simp [Meta.options, hent])
      rw [← hmeq] at hdv
      have hdl : d.length = m.len.val := by
        show d.val.length = _; rw [hdv]; exact hdatalen
      have hAc : SameIp src m.remote ({ addrs := AA } : Udp.SendCtx).checksumAddrs := by
        rw [checksumAddrs_eq]; exact hA
      obtain ⟨x, hx, hsame⟩ := udp_addresses_spec src m.remote _ hAc
      rw [checksumAddrs_eq] at hsame
      obtain ⟨sum0, sum1, s2, s3, out2, imb, cnt, hbegin, hs2, hcopy, hseal, hout_lay, henc⟩ :=
        begin_copy_seal_rfc x AA hsame sp m.port i d out (by omega) hout
          (by simp only [Udp.maxLength] at hsmall; omega)
      rw [hdv] at hout_lay henc
      obtain ⟨q', hq'⟩ := pop_spec refM mutM refP mutP s.tx met hmet hne hst'
      obtain ⟨t1, ht1', -⟩ := ok_of_spec (Usize.add_spec (x := self1.chosen) (y := 1#usize) (by
        rw [hch]; have := n.hBounds; scalar_tac))
      have hemit : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit ⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ self1 now out =
          ok ({ self1 with rows := back (some { s with tx := q' }), turn := t1, chosen := core.num.Usize.MAX }, out2) := by
        unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
        have hlenout : Slice.len out = i := UScalar.eq_of_val_eq (by rw [slice_len_val, hout])
        rw [hch] at ht1' ⊢
        have hm' : ({ m with entry := Entry.Outbound sp sc tos hl df } : Meta) = m := by
          rw [← hent]
        have hfb : ∀ bb, Udp.boots (⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ :
              memory.Memory X M P R A) { self1 with chosen := core.num.Usize.MAX } m = ok bb →
            Udp.first_boots (⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ : memory.Memory X M P R A)
              { self1 with chosen := core.num.Usize.MAX } at' = ok bb := by
          intro bb hbb
          unfold Udp.first_boots Udp.first
          simp [hs, hfront, hbb]
        rcases hemitLocal with ⟨hbo, hres⟩ | ⟨hbo, hsrc⟩
        · simp [lift, hfb false hbo, hrm, hfront, hi, hlenout, hent, hres, hx, hbegin, hd, hs2,
            hcopy, hseal, hq', ht1']
        · subst hsrc
          simp [lift, hfb true hbo, hrm, hfront, hi, hlenout, hent, hx, hbegin, hd, hs2, hcopy,
            hseal, hq', ht1']
      exact ⟨_, out2, hemit, hout_lay, henc⟩

/-- `send_rfc_core`, stated over the translation and `rfc/udp` alone: a datagram
queued from 0.0.0.0 under the bootstrap permission named by its entry
(`SourceCheck::Unspecified`) and the memory's bound (`Bootstrap::Acquiring`),
and the socket holding the permission named by its rows. -/
theorem send_rfc {X M P R A : Type}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P)) (addrL : memory.AddressList A) (b : Bootstrap)
    (self : Udp X M P R A) (hmode : self.bootstrap.mode = b) (now : U64) (n : Usize)
    (hM : lawful refM mutM) (hP : lawful refP mutP) (hRows : rowsLaw rowsI)
    (hn : rowsI.count self.rows = ok n) (hse : self.send_error = none)
    (hdef : self.deferred_at = core.num.U64.MAX)
    (hq : ∀ i s, i.val < n.val → rowsI.row self.rows i = ok (some s) → txInv refM refP s.tx)
    (haddrs : ∃ v4 v6, addrL.ipv4 self.addresses = ok v4 ∧ addrL.ipv6 self.addresses = ok v6 ∧
      (∀ x ∈ v4.val, group4 x = ok false ∧ (self.source4 = 0#u32 → x = 0#u32)) ∧
      (∀ x ∈ v6.val, group6 x = ok false) ∧
      ∀ i s met m, i.val < n.val → rowsI.row self.rows i = ok (some s) → s.tx.len ≠ 0#usize →
        refM.as_ref s.tx.meta = ok met → met.val[s.tx.start.val]? = some m →
        ((∃ sp tos hl df, m.entry = .Outbound sp .Unspecified tos hl df) ∧ b = .Acquiring) ∨
        source_ok m.local m.remote self.source4 self.source6 = ok true ∨
          (match (generalizing := false) m.local, m.remote with
            | .V4 u, .V4 _ =>
                core.num.U32.from_be_bytes u ≠ 0#u32 ∧ core.num.U32.from_be_bytes u ∈ v4.val
            | .V6 u, .V6 _ =>
                core.num.U128.from_be_bytes u ≠ 0#u128 ∧ core.num.U128.from_be_bytes u ∈ v6.val
            | _, _ => False)) :
    ∃ o self1,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare ⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ self now = ok (o, self1) ∧
      self1.rows = self.rows ∧
      match o with
      | none =>
          (∀ i s, i.val < n.val → rowsI.row self1.rows i = ok (some s) → s.tx.len = 0#usize) ∨
          ∃ i s met m, i.val < n.val ∧ rowsI.row self1.rows i = ok (some s) ∧
            s.tx.len ≠ 0#usize ∧ refM.as_ref s.tx.meta = ok met ∧
            met.val[s.tx.start.val]? = some m ∧
            (¬ ((∃ sp tos hl df, m.entry = .Outbound sp .Unspecified tos hl df) ∧ b = .Acquiring) ∧
                source_ok m.local m.remote self.source4 self.source6 = ok false ∨
              ((∃ sp tos hl df, m.entry = .Outbound sp .Unspecified tos hl df) ∧ b = .Acquiring) ∧
                (∀ sp tos hl df, m.entry = .Outbound sp .Unspecified tos hl df →
                  ¬ (bootstrap_send .Acquiring m.local m.remote = ok true ∧
                    ∃ j s, j.val < n.val ∧ rowsI.row self.rows j = ok (some s) ∧ s.port = sp ∧
                      sp ≠ 0#u16 ∧ s.bootstrap = .Acquiring)) ∨
              ∀ (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest),
                req.destination.isV4 = (match (generalizing := false) m.remote with
                  | .V4 _ => true | .V6 _ => false) →
                req.data.length = m.len.val → req.options = [] → req.srcPort < 65536 →
                req.dstPort < 65536 → f.localFragmentation = false → f.route = [] →
                f.mmsS = (match (generalizing := false) m.remote with
                  | .V4 _ => self.size4_max.val | .V6 _ => self.size6_max.val) →
                ¬ Udp.Host.SendFits f req)
      | some h => h.requested.protocol.val = Udp.protocolNumber.toNat ∧
          ∃ i s met pay m sp sc tos hl df, i.val < n.val ∧ rowsI.row self1.rows i = ok (some s) ∧
            s.tx.len ≠ 0#usize ∧ refM.as_ref s.tx.meta = ok met ∧
            refP.as_ref s.tx.payload = ok pay ∧ met.val[s.tx.start.val]? = some m ∧
            m.entry = .Outbound sp sc tos hl df ∧ h.requested.tos = tos ∧ h.requested.hop_limit = hl ∧
            h.requested.dont_fragment = df ∧ h.requested.destination = m.remote ∧
            ((resolved m.local self.source4 self.source6 = ok h.requested.source ∧
              (match (generalizing := false) h.requested.source with
                | .V4 u => (core.num.U32.from_be_bytes u = self.source4 ∧ self.source4 ≠ 0#u32) ∨
                    ∃ v4, addrL.ipv4 self.addresses = ok v4 ∧ core.num.U32.from_be_bytes u ≠ 0#u32 ∧
                      core.num.U32.from_be_bytes u ∈ v4.val
                | .V6 u => (core.num.U128.from_be_bytes u = self.source6 ∧ self.source6 ≠ 0#u128) ∨
                    ∃ v6, addrL.ipv6 self.addresses = ok v6 ∧ core.num.U128.from_be_bytes u ≠ 0#u128 ∧
                      core.num.U128.from_be_bytes u ∈ v6.val) ∧
              h.requested.initializing = false ∧
              (∀ f : Udp.Host.SendFacts, (hostAddr h.requested.source) ∈ f.hostAddresses →
                Udp.Host.SourceOk f (hostAddr h.requested.source) (hostAddr h.requested.destination))) ∨
             (h.requested.source = m.local ∧ h.requested.initializing = true ∧
              sc = .Unspecified ∧ b = .Acquiring ∧
              (∃ j s, j.val < n.val ∧ rowsI.row self.rows j = ok (some s) ∧ s.port = sp ∧
                sp ≠ 0#u16 ∧ s.bootstrap = .Acquiring) ∧
              (∀ f : Udp.Host.SendFacts, f.bootstrap = true →
                Udp.Host.SourceOk f (hostAddr h.requested.source) (hostAddr h.requested.destination)))) ∧
            (∀ (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest),
              req.destination.isV4 = (match m.remote with | .V4 _ => true | .V6 _ => false) →
              req.data.length = m.len.val → req.options = [] → req.srcPort < 65536 →
              req.dstPort < 65536 → f.localFragmentation = false → f.route = [] →
              f.mmsS = (match m.remote with
                | .V4 _ => self.size4_max.val | .V6 _ => self.size6_max.val) →
              Udp.Host.SendFits f req) ∧
            h.len.val = (Udp.layout ⟨sp.val, m.port.val,
              octs ((pay.val.drop m.offset.val).take m.len.val)⟩ 0).length ∧
            ∃ A : Udp.IpAddrs, ipOf h.requested.source h.requested.destination A ∧
            ∀ out : Slice U8, out.length = h.len.val →
              ∃ self2 out',
                Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit ⟨ok b, refM, mutM, refP, mutP, rowsI, addrL⟩ self1 now out = ok (self2, out') ∧
                octs out'.val = Udp.layout ⟨sp.val, m.port.val,
                    octs ((pay.val.drop m.offset.val).take m.len.val)⟩
                  (Udp.transmittedChecksum (Udp.computedChecksum A (Udp.layout ⟨sp.val,
                    m.port.val, octs ((pay.val.drop m.offset.val).take m.len.val)⟩ 0))) ∧
                Udp.Encodes { addrs := A } ⟨sp.val, m.port.val,
                  octs ((pay.val.drop m.offset.val).take m.len.val)⟩ (octs out'.val) := by
  have hU : ∀ e : Entry, (unspecOf e && acquiringOf b) = true ↔
      ((∃ sp tos hl df, e = .Outbound sp .Unspecified tos hl df) ∧ b = .Acquiring) := by
    intro e
    constructor
    · intro h
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, by cases b <;> simp_all [acquiringOf]⟩
      rcases e with ⟨sp, sc, tos, hl, df⟩ | ⟨_, _, _⟩
      · cases sc <;> simp_all [unspecOf]
      · simp [unspecOf] at h1
    · rintro ⟨⟨sp, tos, hl, df, rfl⟩, rfl⟩; rfl
  obtain ⟨v4, v6, had4, had6, h4, h6, hsrc⟩ := haddrs
  obtain ⟨o, self1, h1, h2, h3⟩ := send_rfc_core refM mutM refP mutP rowsI addrL b self hmode now n hM hP hRows
    hn hse hdef hq ⟨v4, v6, had4, had6, h4, h6, fun i s met m hi hs hne hmet hmm => by
      rcases hsrc i s met m hi hs hne hmet hmm with h | h
      · exact Or.inl ((hU _).2 h)
      · exact Or.inr h⟩
  refine ⟨o, self1, h1, h2, ?_⟩
  rcases o with _ | h
  · rcases h3 with hall | ⟨i, s, met, m, hi, hs, hne, hmet, hmm, hc⟩
    · exact Or.inl hall
    · refine Or.inr ⟨i, s, met, m, hi, hs, hne, hmet, hmm, ?_⟩
      rcases hc with ⟨hu, hso⟩ | ⟨hu, hbn⟩ | hnf
      · refine Or.inl ⟨fun hx => ?_, hso⟩
        have hx' := (hU m.entry).2 hx
        rw [hu] at hx'
        cases hx'
      · refine Or.inr (Or.inl ⟨(hU _).1 hu, fun sp tos hl df he ⟨hbs, hrow⟩ => hbn ⟨?_, ?_⟩⟩)
        · rw [bootstrap_send_eq, Result.ok.injEq] at hbs; exact hbs
        · rw [he]; exact hrow
      · exact Or.inr (Or.inr hnf)
  · exact h3

#print axioms send_rfc

/-! ## IP's record, read where it lies

`Datagram<()>::ends_in` and `bytes_in` (`interfaces/datagrams`) on an IPv4
packet: the header's addresses and the transport's octets. The examples of
`Acceptance.lean` use them to meet `take_rfc`'s hypotheses on a concrete
packet. -/

theorem octet_spec (p : Slice U8) (k : Usize) (h : k.val < p.length) :
    fictionet_interface_datagrams.octet p k = ok (p.val[k.val]'h) := by
  unfold fictionet_interface_datagrams.octet
  have hk : k < Slice.len p := by scalar_tac
  simp only [hk, ↓reduceIte]
  obtain ⟨v, hv, hvv⟩ := ok_of_spec' (Slice.index_usize_spec p k h)
  rw [hv, hvv]

theorem index_ok (p : Slice U8) (j : Usize) (h : j.val < p.length) :
    Slice.index_usize p j = ok (p.val[j.val]'h) := by
  obtain ⟨v, hv, hvv⟩ := ok_of_spec' (Slice.index_usize_spec p j h)
  rw [hv, hvv]

theorem add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec' (Usize.add_spec (x := x) (y := y) h)
  exact ⟨z, hz, hzv⟩

theorem four_spec (p : Slice U8) (k : Usize) (h : k.val + 4 ≤ p.length) :
    ∃ a, fictionet_interface_datagrams.four p k = ok a ∧ a.val = (p.val.drop k.val).take 4 := by
  have hp := p.property
  obtain ⟨i, hi, hiv⟩ := add_ok k 4#usize (by scalar_tac)
  obtain ⟨i3, hi3, hi3v⟩ := add_ok k 1#usize (by scalar_tac)
  obtain ⟨i5, hi5, hi5v⟩ := add_ok k 2#usize (by scalar_tac)
  obtain ⟨i7, hi7, hi7v⟩ := add_ok k 3#usize (by scalar_tac)
  have hn : ¬ (i > Slice.len p) := by
    have := slice_len_val p
    have : i.val ≤ (Slice.len p).val := by simp at hiv; omega
    scalar_tac
  have l0 : k.val < p.length := by omega
  have l1 : i3.val < p.length := by simp at hi3v; omega
  have l2 : i5.val < p.length := by simp at hi5v; omega
  have l3 : i7.val < p.length := by simp at hi7v; omega
  refine ⟨Std.Array.make 4#usize [p.val[k.val], p.val[i3.val], p.val[i5.val], p.val[i7.val]] (by simp),
    ?_, ?_⟩
  · have hn' : ¬ p.val.length < i.val := by simp at hiv; simp only [Slice.length] at h; omega
    unfold fictionet_interface_datagrams.four
    simp [hi, hn', index_ok p k l0, hi3, index_ok p i3 l1, hi5, index_ok p i5 l2, hi7,
      index_ok p i7 l3]
  · simp only [Std.Array.make]
    simp at hi3v hi5v hi7v
    have e : ∀ (l : List U8) (n : Nat) (h : n + 4 ≤ l.length),
        (l.drop n).take 4 = [l[n], l[n+1], l[n+2], l[n+3]] := by
      intro l n h
      apply List.ext_getElem
      · simp; omega
      · intro j h1 h2
        simp only [List.length_cons, List.length_nil] at h2
        simp only [List.getElem_take, List.getElem_drop]
        rcases j with _ | _ | _ | _ | j
        · rfl
        · rfl
        · rfl
        · rfl
        · omega
    rw [e _ _ h]
    simp [hi3v, hi5v, hi7v]

theorem addresses_v4 (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (p : Slice U8)
    (hp : dg.packet = p)
    (h20 : 20 ≤ p.length) (hv : ∀ x, p.val[0]? = some x → x.val / 16 ≠ 6) :
    ∃ a b, fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg =
      ok (.V4 a, .V4 b) ∧ a.val = (p.val.drop 12).take 4 ∧ b.val = (p.val.drop 16).take 4 := by
  have z : (0#usize).val = 0 := rfl
  have h0 : (0#usize).val < p.length := by omega
  have h0' : 0 < p.val.length := by simp only [Slice.length] at h20; omega
  obtain ⟨s, hs, hsv, -⟩ := ok_of_spec' (U8.ShiftRight_IScalar_spec (p.val[0]'h0') 4#i32
    (by decide) (by decide))
  have hn6 : s ≠ 6#u8 := by
    intro e
    have := congrArg UScalar.val e
    rw [hsv, show (4#i32).toNat = 4 from rfl, Nat.shiftRight_eq_div_pow] at this
    exact hv _ (List.getElem?_eq_getElem h0') this
  obtain ⟨a, ha, hav⟩ := four_spec p 12#usize (by
    have : (12#usize).val = 12 := rfl; simp only [Slice.length] at h20 ⊢; omega)
  obtain ⟨b, hb, hbv⟩ := four_spec p 16#usize (by
    have : (16#usize).val = 16 := rfl; simp only [Slice.length] at h20 ⊢; omega)
  refine ⟨a, b, ?_, hav, hbv⟩
  unfold fictionet_interface_datagrams.DatagramSharedASliceU8.addresses
    fictionet_interface_datagrams.DatagramSharedASliceU8.has_ipv6_header
  rw [hp, octet_spec p 0#usize h0]
  simp [z, hs, bind_ok, hn6, ha, hb]

theorem datagram_spec (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (p : Slice U8)
    (hp : dg.packet = p)
    (h1 : dg.start.val ≤ dg.end.val) (h2 : dg.end.val ≤ p.length) :
    ∃ s, fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok s ∧
      s.val = p.val.slice dg.start.val dg.end.val := by
  have c1 : (UScalar.cast .Usize dg.start).val = dg.start.val := U32.cast_Usize_val_eq _
  have c2 : (UScalar.cast .Usize dg.end).val = dg.end.val := U32.cast_Usize_val_eq _
  obtain ⟨t, ht, htv, -⟩ := ok_of_spec' (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    ({ start := UScalar.cast .Usize dg.start, «end» := UScalar.cast .Usize dg.end } :
      core.ops.range.Range Usize) p (by show (UScalar.cast .Usize dg.start).val ≤ (UScalar.cast .Usize dg.end).val; omega)
      (by show (UScalar.cast .Usize dg.end).val ≤ p.length; omega))
  refine ⟨t, ?_, by rw [htv]; simp only [c1, c2]⟩
  unfold fictionet_interface_datagrams.DatagramSharedASliceU8.datagram fictionet_interface_datagrams.within
  rw [hp]
  have hn1 : ¬ (UScalar.cast .Usize dg.start > UScalar.cast .Usize dg.end) := by
    intro h; have : (UScalar.cast .Usize dg.end).val < (UScalar.cast .Usize dg.start).val := h; omega
  have hn2 : ¬ (UScalar.cast .Usize dg.end > Slice.len p) := by
    intro h; have : (Slice.len p).val < (UScalar.cast .Usize dg.end).val := h
    rw [slice_len_val] at this; omega
  simp only [lift, bind_ok, hn1, hn2, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    Slice.index_SliceIndexRangeUsizeSliceInst, ht]

end UdpLayerRfc
