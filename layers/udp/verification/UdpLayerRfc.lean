import FictionetLayerUdp
import UdpDatagram
import UdpHostSpec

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

* `take_rfc` (receive; `arrive` is `take`, `arrive_eq`). The layer's host is
  `rfc/udp`'s host with no receive settings (`{}`: no application asked to
  discard datagrams without a checksum, no zero-checksum tunnel port), whose
  receive ports are the bound sockets (port not zero, `remote` none, the
  socket's local address or every one), and in which a socket with a queued
  datagram has one waiting (`State.Waiting`). For every datagram IP hands
  up (`Up::Upward(Upward::Transport)` of `interfaces/datagrams`, its
  addresses and octets read in the packet by `Datagram<()>::ends_in` and
  `bytes_in`), `take` does what `ArrivalAllowed` allows:
  - it drops (`Done`, layer unchanged) exactly the datagrams the wire rules
    discard and never accept (`Udp.Receive ... (.accept d)` impossible): a
    short header, a Length below eight or past the octets, a nonzero
    checksum that does not match, a zero checksum over IPv6;
  - it refuses (`Refused`, which IP answers with Port Unreachable) exactly
    when the datagram is acceptable and no receive port takes it: the
    outcome `unclaimed`, and `unclaimed true` (the SHOULD of RFC 1122 4.1.3.1)
    whenever RFC 1122 3.2.2 and RFC 4443 2.4 (e) allow an ICMP error;
  - otherwise it gives the datagram to the first socket that takes it:
    `deliver`, the queue then holding exactly the datagram's data, its
    destination as `local`, its source as `remote`, and its source port (zero for none, `replyPort`) appended at
    the back, or, when that socket's queue has no room, `lost`, which
    `rfc/udp` allows only for a receive buffer that still holds data the
    application has not received (RFC 8085 5).
* `send_rfc` (send). `prepare` picks the next socket with a queued datagram
  (round robin from `turn`), or none exactly when no socket has one; its
  SEND (`IpSend`) asks IP for protocol 17, to the entry's `remote`, from its
  `local` as `resolved` gives it, and its length is that of the datagram
  `rfc/udp`'s `layout` makes of the queued data and the two ports. `emit`
  on an output of that length writes exactly that datagram with the Checksum
  field `transmittedChecksum (computedChecksum A ...)` over the addresses
  `A` it gave IP: never zero, never omitted, and an allowed encoding
  (`Udp.Encodes`).

What the statements assume, beyond the storage reading back:
* IP's facts about the arrival (`hip`, `hopt`): its source is not invalid
  (RFC 1122 4.1.3.6: discarded "by UDP or by the IP layer"; `take` does not
  check it), IP supplied a specific destination that agrees with the
  interface (`Udp.IpDelivery`), and either that specific destination is the
  header destination (a unicast datagram) or every socket takes every local
  address; and no IP options came with it. `take` reads neither IP's
  `specific` destination nor the packet's options: it matches a socket's
  address against the header destination, so a socket bound to one address
  does not get a broadcast or multicast datagram for that address, and
  options are not passed up (RFC 1122 4.1.3.2).
* `ends_in` and `bytes_in` return (they do on every packet; the examples
  use `ends_in_v4` and `bytes_in_spec` below for a concrete one).
* Each receive queue has at least one entry and room for the largest data
  (65527 octets): `rfc/udp` allows a loss only when the receive buffer
  still holds data, so an empty queue must take any datagram. With a
  smaller arena `take` drops a datagram into an empty queue, which
  `rfc/udp` does not allow.
* Each queued datagram to send fits the 16-bit Length (`Udp.headerLen +
  len ≤ Udp.maxLength`): `emit` does not check, and for a longer one it
  writes the data with eight octets it did not write before them. The
  same holds for an entry whose `local` and `remote` are of two families
  (no spec addresses `A` exist for it, so the statement says nothing
  there): `emit` then writes no header.
* The queue and turn positions stay within `usize` (sums of slice lengths
  and positions), and a queued entry lies inside its queue's octets.

Not covered here: whether the source address a send uses is the host's
(`SourceOk`, RFC 1122 4.1.3.6; `resolved` gives the interface's when the
entry names none), IP
options, TTL and TOS on a send, the SHOULD to log a zero IPv6 checksum
discard, ICMP errors, receive operations and binds (in `net/`). -/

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

theorem no_tunnel (port : Nat) : ¬ Udp.TunnelEnabled [] port := by
  simp [Udp.TunnelEnabled, Udp.TunnelPorts.modeAt]

/-- A datagram whose header the receive rules find, with no acceptable
reading, is one the rules discard for some reason. -/
theorem verdict (ctx : Udp.RecvCtx) (src dst : fictionet_core.addresses.Address)
    (hA : SameIp src dst ctx.addrs) (hs : ctx.sourceInvalid = false)
    (hr : ctx.refuseNoChecksum = false) (ht : ctx.tunnelPorts = []) (octets : Slice U8) :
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
            (c = true → (∀ e, ¬ Udp.RejectAllowed ctx (octs octets.val) e) ∧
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
    refine ⟨c, hc, fun hcf => ?_, fun hct => ?_⟩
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

/-- The socket at row `j` takes a datagram to `port` at `dest`. -/
def Takes {M P : Type} (s : Socket M P) (port : U16)
    (dest : fictionet_core.addresses.Address) : Prop :=
  s.port = port ∧ port ≠ 0#u16 ∧ bound_to s.address dest = ok true

theorem find_loop_spec {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (t : R) (port : U16) (dest : fictionet_core.addresses.Address) (count : Usize)
    (hrow : ∀ i, ∃ o, rowsI.row t i = ok o) :
    ∀ (k : Nat) (at' : Usize), count.val - at'.val = k →
      ∃ r, Udp.find_loop rowsI t port dest count at' = ok r ∧
        match r with
        | some j => at'.val ≤ j.val ∧ j.val < count.val ∧
            ∃ s, rowsI.row t j = ok (some s) ∧ Takes s port dest
        | none => ∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ∀ s,
            rowsI.row t j = ok (some s) → ¬ Takes s port dest := by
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
    have tail : ∀ s, rowsI.row t at' = ok (some s) → ¬ Takes s port dest →
        ∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ∀ s',
          rowsI.row t j = ok (some s') → (∀ j : Usize, at1.val ≤ j.val → j.val < count.val → ∀ s,
            rowsI.row t j = ok (some s) → ¬ Takes s port dest) → ¬ Takes s' port dest := by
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
    · obtain ⟨b, hb, hbv⟩ := bound_to_spec s.address dest
      by_cases hT : Takes s port dest
      · refine ⟨some at', ?_, le_refl _, hlt, s, ho, hT⟩
        rw [Udp.find_loop]
        obtain ⟨h1, h2, h3⟩ := hT
        rw [h3, Result.ok.injEq] at hb
        subst hb
        simp [hlt, ho, h1, h2, h3]
      · have hcond : ¬ (((s.port = port) && (port != 0#u16)) && b) = true := by
          intro hc
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
          obtain ⟨⟨h1, h2⟩, h3⟩ := hc
          exact hT ⟨h1, h2, h3 ▸ hb⟩
        refine ⟨r, ?_, ?_⟩
        · rw [Udp.find_loop]
          simp only [hlt, ↓reduceIte, ho, bind_ok, hb, hcond, hat1, hr]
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
      | some at' => at'.val + len.val ≤ pay.length ∧ q.len.val < met.length := by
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
      · refine ⟨some 0#usize, by simp [h2], ?_, ?_⟩
        · have : len.val ≤ (Slice.len pay).val := h2
          rw [z0]; omega
        · rw [h0] at hlt; exact hlt
      · refine ⟨none, by simp [h2], Or.inr (Or.inr ?_)⟩
        have : ¬ len.val ≤ (Slice.len pay).val := h2
        omega
    · have h0' : q.len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
      obtain ⟨hst, hoff⟩ := hs h0'
      obtain ⟨m, hmv, hmeq⟩ := ok_of_spec (Slice.index_usize_spec met q.start hst)
      have hmoff : m.offset.val ≤ pay.length := hoff m (by
        rw [hmeq]; simp [List.getElem?_eq_getElem hst])
      simp only [h0, ↓reduceIte, hmv, bind_ok]
      have hlen : len.val ≤ Usize.max := by scalar_tac
      by_cases h3 : q.tail > m.offset
      · simp only [h3, ↓reduceIte]
        obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := q.tail) (y := len) (by scalar_tac))
        rw [hi, bind_ok]
        by_cases h4 : i ≤ Slice.len pay
        · refine ⟨some q.tail, by simp [h4], ?_, hlt⟩
          have : i.val ≤ (Slice.len pay).val := h4
          omega
        · simp only [h4, ↓reduceIte]
          by_cases h5 : len < m.offset
          · refine ⟨some 0#usize, by simp [h5], ?_, hlt⟩
            have : len.val < m.offset.val := h5
            rw [z0]; omega
          · exact ⟨none, by simp [h5], Or.inl h0'⟩
      · simp only [h3, ↓reduceIte]
        obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := q.tail) (y := len) (by scalar_tac))
        rw [hi, bind_ok]
        by_cases h4 : i < m.offset
        · refine ⟨some q.tail, by simp [h4], ?_, hlt⟩
          have : i.val < m.offset.val := h4
          omega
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

theorem push_spec {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    (q : Queue M P) (loc rem : fictionet_core.addresses.Address) (port : U16)
    (data : Slice U8) (met : Slice Meta) (pay : Slice U8)
    (hm : refM.as_ref q.meta = ok met) (hp : refP.as_ref q.payload = ok pay)
    (hl : q.len.val ≤ met.length)
    (hs : q.len.val ≠ 0 → q.start.val < met.length ∧
      ∀ m ∈ met.val[q.start.val]?, m.offset.val ≤ pay.length)
    (ht : q.tail.val ≤ pay.length) (hover : pay.length + data.length ≤ Usize.max)
    (hdouble : met.length + met.length ≤ Usize.max) :
    ∃ b q', Queue.push refM mutM refP mutP q loc rem port data = ok (b, q') ∧
      (b = false → q' = q ∧ (q.len.val ≠ 0 ∨ met.length = 0 ∨ pay.length < data.length)) ∧
      (b = true → ∃ at' : Usize, at'.val + data.length ≤ pay.length ∧
        refM.as_ref q'.meta = ok (met.set
          ⟨BitVec.ofNat _ ((q.start.val + q.len.val) % met.length)⟩
          ⟨loc, rem, port, at', Slice.len data⟩) ∧
        (∃ pay', refP.as_ref q'.payload = ok pay' ∧ pay'.val = pay.val.setSlice! at'.val data.val) ∧
        q'.start = q.start ∧ q'.len.val = q.len.val + 1 ∧ q'.tail.val = at'.val + data.length) := by
  have hdl := slice_len_val data
  obtain ⟨o, ho, hom⟩ := place_spec refM mutM refP mutP q (Slice.len data) met pay hm hp hl hs ht
    (by rw [hdl]; exact hover)
  rcases o with _ | at'
  · refine ⟨false, q, ?_, fun _ => ⟨rfl, by rw [hdl] at hom; exact hom⟩, fun h => by simp at h⟩
    unfold Queue.push
    simp [ho]
  · obtain ⟨hat, hqlt⟩ := hom
    rw [hdl] at hat
    obtain ⟨backP, hmutP, hbP⟩ := lawful_of hP hp
    obtain ⟨backM, hmutM, hbM⟩ := lawful_of hM hm
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := Slice.len data)
      (by rw [hdl]; have := pay.property; scalar_tac))
    rw [hdl] at hi2v
    obtain ⟨⟨s1, imb⟩, hs1, hs1v, hs1l, himb⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        ({ start := at', «end» := i2 } : core.ops.range.Range Usize) pay
        (by show at'.val ≤ i2.val; omega) (by show i2.val ≤ pay.length; omega))
    obtain ⟨s2, hs2, hs2e⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
      core.marker.CopyU8 s1 data (by rw [hs1l]; simp only; omega))
    rw [hs2e] at hs2
    have hmlen : met.length ≠ 0 := by omega
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.add_spec (x := q.start) (y := q.len) (by
      by_cases h0 : q.len.val = 0
      · rw [h0]; scalar_tac
      · have := (hs h0).1; scalar_tac))
    obtain ⟨slot, hslot, hslotv⟩ := ok_of_spec (Usize.rem_spec (x := i3) (y := Slice.len met)
      (by rw [slice_len_val]; exact hmlen))
    have hslotlt : slot.val < met.length := by
      rw [hslotv, slice_len_val]; exact Nat.mod_lt _ (by omega)
    obtain ⟨s5, hs5, hs5v⟩ := ok_of_spec (Slice.update_spec met slot
      ⟨loc, rem, port, at', Slice.len data⟩ hslotlt)
    obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := q.len) (y := 1#usize) (by scalar_tac))
    have heq : Queue.push refM mutM refP mutP q loc rem port data =
        ok (true, ⟨backM s5, backP (imb data), q.start, i5, i2⟩) := by
      unfold Queue.push
      simp [ho, hmutP, hi2, hs1, hs2, hm, hi3, hslot, hmutM, hs5, hi5]
    refine ⟨true, _, heq, fun h => by simp at h, fun _ => ⟨at', hat, ?_, ?_, rfl, ?_, ?_⟩⟩
    · show refM.as_ref (backM s5) = _
      rw [hbM s5 (by rw [hs5v]; simp [Slice.length])]
      rw [hs5v]
      congr 2
      apply UScalar.eq_of_val_eq
      rw [hslotv, hi3v, slice_len_val]
      simp only [UScalar.val, BitVec.toNat_ofNat]
      have hlt : (q.start.val + q.len.val) % met.length < 2 ^ UScalarTy.Usize.numBits := by
        have := met.property
        have := Nat.mod_lt (q.start.val + q.len.val) (show 0 < met.length by omega)
        have hmx : Usize.max < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
        simp only [Slice.length] at *
        omega
      exact (Nat.mod_eq_of_lt hlt).symm
    · refine ⟨imb data, ?_, ?_⟩
      · exact hbP _ (by
          show (imb data).val.length = pay.val.length
          rw [himb]; simp)
      · rw [himb, Slice.setSlice!_val]
    · exact hi5v
    · exact hi2v

/-! ## Receive ports -/

/-- The host address of a socket's local address. -/
def toAddress : fictionet_core.addresses.Address → Udp.Host.Address
  | .V4 x => .v4 (octs x.val) (by simp)
  | .V6 x => .v6 (octs x.val) (by simp)

theorem toAddress_octets (o : Option fictionet_core.addresses.Address) :
    (o.map toAddress).map Udp.Host.Address.octets = localOcts o := by
  rcases o with _ | ⟨_⟩ | ⟨_⟩ <;> rfl

theorem localOcts_none {o : Option fictionet_core.addresses.Address} (h : localOcts o = none) :
    o = none := by
  rcases o with _ | _ <;> simp_all [localOcts]

/-- A receive port that stands for a socket takes a datagram exactly when
`find` would take it for that socket. -/
theorem receives_iff {M P : Type} (ctx : Udp.RecvCtx)
    (src dst : fictionet_core.addresses.Address) (hA : SameIp src dst ctx.addrs) (s : Socket M P)
    (hspec : ctx.specificDestination = some ctx.addrs.dst ∨ s.address = none)
    (p : Udp.Host.ReceivePort) (port : U16) (D : Udp.Delivered) (hDport : D.dstPort = port.val)
    (hDsd : D.specificDestination = ctx.specificDestination) (hpp : p.port = s.port.val)
    (hpr : p.remote = none) (hpa : p.address.map Udp.Host.Address.octets = localOcts s.address)
    (hs0 : s.port ≠ 0#u16) :
    p.Receives D ↔ Takes s port dst := by
  obtain ⟨b, hb, hbv⟩ := bound_to_spec s.address dst
  unfold Udp.Host.ReceivePort.Receives Udp.Host.ReceivePort.FromRemote Takes
  rw [hpr, hb, hpp, hDport, hDsd]
  simp only [and_true, Result.ok.injEq]
  have hport : s.port.val = port.val ↔ s.port = port :=
    ⟨fun h => UScalar.eq_of_val_eq h, fun h => h ▸ rfl⟩
  rw [hport]
  constructor
  · rintro ⟨rfl, ha⟩
    refine ⟨rfl, hs0, hbv.2 ?_⟩
    rcases ha with ha | ha
    · rw [ha] at hpa
      exact Or.inl (localOcts_none hpa.symm)
    · rcases hspec with hspec | hspec
      · rw [hspec, sameIp_dst hA, hpa] at ha
        exact Or.inr ha
      · exact Or.inl hspec
  · rintro ⟨rfl, -, hbt⟩
    refine ⟨rfl, ?_⟩
    rcases hbv.1 hbt with ha | ha
    · rw [ha] at hpa
      left
      cases h : p.address
      · rfl
      · rw [h] at hpa; simp [localOcts] at hpa
    · right
      rcases hspec with hspec | hspec
      · rw [hpa, ha, hspec, sameIp_dst hA]
      · rw [hspec] at ha; simp [localOcts] at ha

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

theorem localOf_eq (o : Option fictionet_core.addresses.Address) : (localOf o) = localOcts o := by
  rcases o with _ | ⟨_⟩ | ⟨_⟩ <;> rfl

theorem fromIp_eq (src dst : fictionet_core.addresses.Address) (a : Udp.Host.Arrival) :
    (fromIp src dst a) = FromIp src dst a := by
  rcases src with ⟨_⟩ | ⟨_⟩ <;> rcases dst with ⟨_⟩ | ⟨_⟩ <;> rfl

/-! ## Receive -/

theorem take_rfc {M P R : Type}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (self : Udp M P R) (proto : U8) (dg : fictionet_interface_datagrams.Datagram Unit)
    (packet : Slice U8) (src dst : fictionet_core.addresses.Address) (octets : Slice U8)
    (st : Udp.Host.State) (a : Udp.Host.Arrival) (n : Usize)
    (hends : fictionet_interface_datagrams.DatagramTuple.ends_in dg packet = ok (src, dst))
    (hbin : fictionet_interface_datagrams.DatagramTuple.bytes_in dg packet = ok octets)
    (hbytes : a.bytes = octs octets.val)
    (haddr : fromIp src dst a)
    (hip : ∀ ctx, a.ctx {} = some ctx → ctx.sourceInvalid = false ∧ Udp.IpDelivery ctx ∧
      (ctx.specificDestination = some ctx.addrs.dst ∨
        ∀ i s, rowsI.row self.rows i = ok (some s) → s.address = none))
    (hopt : a.options = [])
    (hM : lawful refM mutM) (hP : lawful refP mutP)
    (hR : ∀ i, ∃ o back, rowsI.row self.rows i = ok o ∧ rowsI.row_mut self.rows i = ok (o, back))
    (hn : rowsI.count self.rows = ok n)
    (hports : ∀ p, p ∈ st.ports ↔ ∃ i s, i.val < n.val ∧ rowsI.row self.rows i = ok (some s) ∧
      s.port ≠ 0#u16 ∧ p.port = s.port.val ∧ p.remote = none ∧
      p.address.map Udp.Host.Address.octets = localOf s.address)
    (hwait : ∀ i s p, i.val < n.val → rowsI.row self.rows i = ok (some s) → s.rx.len ≠ 0#usize →
      p ∈ st.ports → p.port = s.port.val →
      p.address.map Udp.Host.Address.octets = localOf s.address → st.Waiting p)
    (hq : ∀ i s, i.val < n.val → rowsI.row self.rows i = ok (some s) → ∀ met pay,
      refM.as_ref s.rx.meta = ok met → refP.as_ref s.rx.payload = ok pay →
      0 < met.length ∧ Udp.maxLength - Udp.headerLen ≤ pay.length ∧
      pay.length + Udp.maxLength ≤ Usize.max ∧ met.length + met.length ≤ Usize.max ∧
      s.rx.len.val ≤ met.length ∧ s.rx.tail.val ≤ pay.length ∧
      (s.rx.len.val ≠ 0 → s.rx.start.val < met.length ∧
        ∀ m ∈ met.val[s.rx.start.val]?, m.offset.val ≤ pay.length)) :
    ∃ r self', Udp.take refM mutM refP mutP rowsI self (.Upward (.Transport proto dg)) packet =
        ok (r, self') ∧
      ∃ ctx, a.ctx {} = some ctx ∧
      match r with
      | .Up _ => False
      | .Refused _ => self' = self ∧
          Udp.Host.ArrivalAllowed st {} a (.unclaimed false) ∧
          (¬ Udp.Host.IcmpErrorForbidden a ctx.addrs →
            Udp.Host.ArrivalRecommended st {} a (.unclaimed true)) ∧
          ∀ e, ¬ Udp.RejectAllowed ctx a.bytes e
      | .Done =>
          (self' = self ∧ (∃ e, Udp.Host.ArrivalAllowed st {} a (.reject e false false)) ∧
            ∀ d, ¬ Udp.Receive ctx a.bytes (.accept d)) ∨
          (∃ i s back p d, rowsI.row_mut self.rows i = ok (some s, back) ∧
            self' = { self with rows := back (some s) } ∧
            p.port = s.port.val ∧ p.address.map Udp.Host.Address.octets = localOf s.address ∧
            Udp.Host.ArrivalAllowed st {} a (.lost p d) ∧
            ∀ e, ¬ Udp.RejectAllowed ctx a.bytes e) ∨
          (∃ i s back p d q, rowsI.row_mut self.rows i = ok (some s, back) ∧
            self' = { self with rows := back (some { s with rx := q }) } ∧
            p.port = s.port.val ∧ p.address.map Udp.Host.Address.octets = localOf s.address ∧
            Udp.Host.ArrivalAllowed st {} a (.deliver p d [] none) ∧
            (∀ e, ¬ Udp.RejectAllowed ctx a.bytes e) ∧
            ∃ (met : Slice Meta) (pay : Slice U8) (at' : Usize) (data : List U8),
              refM.as_ref s.rx.meta = ok met ∧ refP.as_ref s.rx.payload = ok pay ∧
              octs data = d.data ∧ at'.val + data.length ≤ pay.length ∧
              (∃ met' m, refM.as_ref q.meta = ok met' ∧
                met'.val = met.val.set ((s.rx.start.val + s.rx.len.val) % met.length) m ∧
                m.local = dst ∧ m.remote = src ∧ m.offset = at' ∧ m.len.val = data.length ∧
                d.srcPort = (if m.port.val = 0 then none else some m.port.val)) ∧
              (∃ pay', refP.as_ref q.payload = ok pay' ∧ pay'.val = pay.val.setSlice! at'.val data) ∧
              q.start = s.rx.start ∧ q.len.val = s.rx.len.val + 1 ∧
              q.tail.val = at'.val + data.length) := by
  rw [fromIp_eq] at haddr
  obtain ⟨A, hA, hctx⟩ := arrival_ctx src dst a haddr
  obtain ⟨hsrc, hdel, hspec⟩ := hip _ hctx
  set ctx := a.ctxAt {} A with hctxdef
  have hrf : ctx.refuseNoChecksum = false := rfl
  have htp : ctx.tunnelPorts = [] := rfl
  have hctxA : ctx.addrs = A := rfl
  rw [← hctxA] at hA
  have hrow : ∀ i, ∃ o, rowsI.row self.rows i = ok o := fun i => by
    obtain ⟨o, _, h, _⟩ := hR i
    exact ⟨o, h⟩
  obtain ⟨r, hr, hm⟩ := verdict ctx src dst hA hsrc hrf htp octets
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
        simp [hends, hbin, hr, hs0, hc]
      · exact Udp.rejectWithoutLogs he
      · exact hno
    · obtain ⟨hnorej, hacc⟩ := hct rfl
      set H := spec dd.header with hHdef
      set port := core.num.U16.from_be_bytes dd.header.destination with hportdef
      set sport := core.num.U16.from_be_bytes dd.header.source with hsportdef
      obtain ⟨fr, hfr, hfm⟩ := find_loop_spec rowsI self.rows port dst n hrow n.val
        0#usize (by simp)
      have hfind : Udp.find refM mutM refP mutP rowsI self port dst = ok fr := by
        unfold Udp.find
        simp [hn, hfr]
      let D : Udp.Delivered := ⟨Udp.replyPort H.srcPort, H.dstPort,
        Udp.datagramData a.bytes H, ctx.addrs,
        if H.checksum = 0 then false else true, ctx.specificDestination⟩
      have hD : Udp.Receive ctx a.bytes (.accept D) :=
        hacc D rfl rfl (by show Udp.datagramData a.bytes H = _; rw [hbytes]) rfl rfl rfl hdel
      have hspecs : ∀ i s, rowsI.row self.rows i = ok (some s) →
          ctx.specificDestination = some ctx.addrs.dst ∨ s.address = none := by
        intro i s hs
        rcases hspec with h | h
        · exact Or.inl h
        · exact Or.inr (h i s hs)
      rcases fr with _ | j
      · refine ⟨.Refused { datagram := () }, self, ?_, ctx, hctx, rfl, ?_, ?_, hnorej⟩
        · unfold Udp.take
          simp [hends, hbin, hr, hs0, hc, fictionet_pz.byteorder.U16.get, ← hportdef, hfind]
        · have hun : ∀ p ∈ st.ports, ¬ p.Receives D := by
            intro p hpm hrc
            obtain ⟨i, s, hin, hsi, hs0', hpp, hpr, hpa⟩ := (hports p).1 hpm
            rw [localOf_eq] at hpa
            have := (receives_iff ctx src dst hA s (hspecs i s hsi) p port D rfl rfl hpp hpr
              hpa hs0').1 hrc
            exact hfm i (by simp) hin s hsi this
          exact ⟨ctx, hctx, ⟨D, hD, hun⟩, fun h => by cases h⟩
        · intro hnf
          have hun : ∀ p ∈ st.ports, ¬ p.Receives D := by
            intro p hpm hrc
            obtain ⟨i, s, hin, hsi, hs0', hpp, hpr, hpa⟩ := (hports p).1 hpm
            rw [localOf_eq] at hpa
            have := (receives_iff ctx src dst hA s (hspecs i s hsi) p port D rfl rfl hpp hpr
              hpa hs0').1 hrc
            exact hfm i (by simp) hin s hsi this
          exact ⟨ctx, hctx, ⟨⟨D, hD, hun⟩, fun _ => hnf⟩, fun _ => rfl⟩
      · obtain ⟨-, hjn, s, hsj, hT⟩ := hfm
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
        obtain ⟨s2, hs2, hs2v, hs2l⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
            ({ start := HEADER, «end» := Slice.len dd.octets } : core.ops.range.Range Usize) octets
            (by show HEADER.val ≤ (Slice.len dd.octets).val
                rw [hdl, hHlen]; simp only [HEADER]; exact h8)
            (by show (Slice.len dd.octets).val ≤ octets.length
                rw [hdl, hHlen]; exact hoctl))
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
        obtain ⟨b, q', hpush, hfalse, htrue⟩ := push_spec refM mutM refP mutP hM hP s.rx
          dst src sport s2 met pay hmet hpay hlq hsq htq
          (by have := hpover; simp only [Udp.maxLength, Udp.headerLen] at hs2small this ⊢; omega)
          hdouble
        have hs0' : s.port ≠ 0#u16 := by rw [hT.1]; exact hT.2.1
        let p : Udp.Host.ReceivePort := ⟨s.address.map toAddress, s.port.val, none⟩
        have hpa : p.address.map Udp.Host.Address.octets = localOcts s.address :=
          toAddress_octets s.address
        have hpmem : p ∈ st.ports :=
          (hports p).2 ⟨j, s, hjn, hsj, hs0', rfl, rfl, by rw [localOf_eq]; exact hpa⟩
        have hrecv : p.Receives D :=
          (receives_iff ctx src dst hA s (hspecs j s hsj) p port D rfl rfl rfl rfl hpa hs0').2
            hT
        have htake : Udp.take refM mutM refP mutP rowsI self (.Upward (.Transport proto dg)) packet =
            ok (.Done, { self with rows := back (some { s with rx := q' }) }) := by
          unfold Udp.take
          simp [hends, hbin, hr, hs0, hc, fictionet_pz.byteorder.U16.get, ← hportdef, ← hsportdef, hfind, hrm,
            hs2, hpush]
        refine ⟨.Done, _, htake, ctx, hctx, Or.inr ?_⟩
        cases b
        · obtain ⟨rfl, hfull⟩ := hfalse rfl
          have hne : s.rx.len ≠ 0#usize := by
            intro h0
            rcases hfull with h | h | h
            · exact h (by rw [h0]; rfl)
            · omega
            · simp only [Udp.maxLength, Udp.headerLen] at hpbig hs2small; omega
          refine Or.inl ⟨j, s, back, p, D, hrm, rfl, rfl, by rw [localOf_eq]; exact hpa,
            ⟨ctx, hctx, hD, hpmem, hrecv, ?_⟩, hnorej⟩
          exact hwait j s p hjn hsj hne hpmem rfl (by rw [localOf_eq]; exact hpa)
        · obtain ⟨at', hat, hmq, ⟨pay', hpq, hpv⟩, hst, hln, htl⟩ := htrue rfl
          refine Or.inr ⟨j, s, back, p, D, q', hrm, rfl, rfl, by rw [localOf_eq]; exact hpa,
            ⟨ctx, hctx, hD, hpmem, hrecv, hopt.symm, Or.inl rfl⟩, hnorej, met, pay, at', s2.val,
            hmet, hpay, hs2data, hat, ?_, ⟨pay', hpq, hpv⟩, hst, hln, htl⟩
          refine ⟨_, ⟨dst, src, sport, at', Slice.len s2⟩, hmq, ?_, rfl, rfl, rfl,
            slice_len_val s2, rfl⟩
          rw [Slice.set_val_eq]
          congr 1
          simp only [UScalar.val, BitVec.toNat_ofNat]
          have hlt : (s.rx.start.val + s.rx.len.val) % met.length < 2 ^ UScalarTy.Usize.numBits := by
            have := met.property
            have := Nat.mod_lt (s.rx.start.val + s.rx.len.val) (show 0 < met.length by omega)
            have hmx : Usize.max < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
            simp only [Slice.length] at *
            omega
          exact Nat.mod_eq_of_lt hlt
  · obtain ⟨hno, e', he'⟩ := hm
    refine ⟨.Done, self, ?_, ctx, hctx, Or.inl ⟨rfl, ⟨e', ctx, hctx, ?_⟩, ?_⟩⟩
    · unfold Udp.take
      simp [hends, hbin, hr]
    · exact Udp.rejectWithoutLogs he'
    · exact hno

#print axioms take_rfc

/-- The layer's `arrive` is `take`. -/
theorem arrive_eq {M P R : Type}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P)) (self : Udp M P R) (now : U64)
    (below : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram Unit)
      (fictionet_interface_datagrams.TransportError Unit fictionet_interface_datagrams.IcmpMessage))
    (packet : Slice U8) :
    Udp.Insts.Fictionet_coreLayerLayerUpDatagramTupleTransportErrorTupleIcmpMessageFromUdpUsizeTupleIcmpMessageToUdpUsizeTupleIpSendTupleTuplePortUnreachableTupleRecvError.arrive
      refM mutM refP mutP rowsI self now below packet =
      Udp.take refM mutM refP mutP rowsI self below packet := rfl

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
    (hfit : (met.val[q.start.val]'hst).offset.val + (met.val[q.start.val]'hst).len.val ≤ pay.length) :
    ∃ d, Queue.front_data refM mutM refP mutP q = ok d ∧
      d.val = (pay.val.drop (met.val[q.start.val]'hst).offset.val).take
        (met.val[q.start.val]'hst).len.val := by
  unfold Queue.front_data
  obtain ⟨m, hmv, hmeq⟩ := ok_of_spec (Slice.index_usize_spec met q.start hst)
  have hmeq' : m = met.val[q.start.val]'hst := hmeq
  subst hmeq'
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := (met.val[q.start.val]'hst).offset)
    (y := (met.val[q.start.val]'hst).len) (by have := pay.property; scalar_tac))
  obtain ⟨d, hd, hdv, -⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    ({ start := (met.val[q.start.val]'hst).offset, «end» := i } : core.ops.range.Range Usize) pay
    (by show (met.val[q.start.val]'hst).offset.val ≤ i.val; omega)
    (by show i.val ≤ pay.length; omega))
  refine ⟨d, ?_, ?_⟩
  · simp [hne, hm, hmv, hp, hi, hd]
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
  obtain ⟨i1, hi1, -⟩ := ok_of_spec (Usize.rem_spec (x := i) (y := Slice.len met)
    (by rw [slice_len_val]; omega))
  have hlen : 1 ≤ q.len.val := by
    have : q.len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq (by simpa using e))
    omega
  obtain ⟨i2, hi2, -⟩ := ok_of_spec (Usize.sub_spec (x := q.len) (y := 1#usize) (by scalar_tac))
  by_cases h0 : i2 = 0#usize
  · exact ⟨{ q with start := 0#usize, len := i2, tail := 0#usize },
      by simp [hne, hm, hi, hi1, hi2, h0]⟩
  · exact ⟨{ q with start := i1, len := i2 }, by simp [hne, hm, hi, hi1, hi2, h0]⟩

/-- Every row is reached from `turn` within `count` steps. -/
theorem reach (turn n i : Nat) (hi : i < n) : ∃ k, k < n ∧ (turn + k) % n = i := by
  refine ⟨(i + n - turn % n) % n, Nat.mod_lt _ (by omega), ?_⟩
  have h1 : turn % n < n := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod_mod]
  have h2 := Nat.mod_add_div turn n
  have : turn + (i + n - turn % n) = i + n * (turn / n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

theorem next_sender_loop_spec {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (t : R) (turn count : Usize) (hrow : ∀ i, ∃ o, rowsI.row t i = ok o)
    (hover : turn.val + count.val ≤ Usize.max) :
    ∀ (k : Nat) (seen : Usize), count.val - seen.val = k →
      ∃ r, Udp.next_sender_loop rowsI t turn count seen = ok r ∧
        match r with
        | some j => j.val < count.val ∧ ∃ s, rowsI.row t j = ok (some s) ∧ s.tx.len > 0#usize
        | none => ∀ k' : Nat, seen.val ≤ k' → k' < count.val → ∀ j : Usize,
            j.val = (turn.val + k') % count.val → ∀ s, rowsI.row t j = ok (some s) →
            s.tx.len = 0#usize := by
  intro k
  induction k with
  | zero =>
    intro seen hk
    refine ⟨none, ?_, ?_⟩
    · rw [Udp.next_sender_loop]
      have : ¬ seen < count := by scalar_tac
      simp only [this, ↓reduceIte]
    · intro k' hk1 hk2
      omega
  | succ k ih =>
    intro seen hk
    have hlt : seen < count := by scalar_tac
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := turn) (y := seen) (by scalar_tac))
    obtain ⟨at', hat, hatv⟩ := ok_of_spec (Usize.rem_spec (x := i1) (y := count) (by scalar_tac))
    obtain ⟨seen1, hs1, hs1v⟩ := ok_of_spec (Usize.add_spec (x := seen) (y := 1#usize) (by
      scalar_tac))
    obtain ⟨r, hr, hm⟩ := ih seen1 (by simp at hs1v; omega)
    obtain ⟨o, ho⟩ := hrow at'
    have hatlt : at'.val < count.val := by rw [hatv]; exact Nat.mod_lt _ (by omega)
    have rest : ∀ (hhere : ∀ s, rowsI.row t at' = ok (some s) → s.tx.len = 0#usize),
        (match r with
          | some j => j.val < count.val ∧ ∃ s, rowsI.row t j = ok (some s) ∧ s.tx.len > 0#usize
          | none => ∀ k' : Nat, seen.val ≤ k' → k' < count.val → ∀ j : Usize,
              j.val = (turn.val + k') % count.val → ∀ s, rowsI.row t j = ok (some s) →
              s.tx.len = 0#usize) := by
      intro hhere
      rcases r with _ | j
      · intro k' hk1 hk2 j hj s hs
        by_cases e : k' = seen.val
        · subst e
          have : j = at' := UScalar.eq_of_val_eq (by rw [hj, hatv, hi1v])
          subst this
          exact hhere s hs
        · exact hm k' (by simp at hs1v; omega) hk2 j hj s hs
      · exact hm
    rcases o with _ | s
    · refine ⟨r, ?_, rest (fun s hs => by rw [ho] at hs; simp at hs)⟩
      rw [Udp.next_sender_loop]
      simp [hlt, hi1, hat, ho, hs1, hr]
    · by_cases hlen : s.tx.len > 0#usize
      · have hlenv : 0 < s.tx.len.val := hlen
        refine ⟨some at', ?_, hatlt, s, ho, hlen⟩
        rw [Udp.next_sender_loop]
        simp [hlt, hi1, hat, ho, hlenv]
      · have hlenv : s.tx.len.val = 0 := by
          have : ¬ (0 < s.tx.len.val) := hlen
          omega
        refine ⟨r, ?_, rest (fun s' hs' => ?_)⟩
        · rw [Udp.next_sender_loop]
          simp [hlt, hi1, hat, ho, hlenv, hs1, hr]
        · rw [ho, Result.ok.injEq, Option.some.injEq] at hs'
          subst hs'
          apply UScalar.eq_of_val_eq
          rw [hlenv]
          rfl

/-! ## Send -/

theorem resolved_spec (a : fictionet_core.addresses.Address) (s4 : U32) (s6 : U128) :
    ∃ x, resolved a s4 s6 = ok x := by
  unfold resolved fictionet_core.addresses.Address.v4 fictionet_core.addresses.Address.v6
  rcases a with ⟨x⟩ | ⟨x⟩
  · by_cases h : core.num.U32.from_be_bytes x = 0#u32 <;> simp [h, lift]
  · by_cases h : core.num.U128.from_be_bytes x = 0#u128 <;> simp [h, lift]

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

theorem send_rfc {M P R : Type}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (self : Udp M P R) (now : U64) (n : Usize)
    (hM : lawful refM mutM) (hP : lawful refP mutP)
    (hR : ∀ i, ∃ o back, rowsI.row self.rows i = ok o ∧ rowsI.row_mut self.rows i = ok (o, back))
    (hn : rowsI.count self.rows = ok n) (hturn : self.turn.val + n.val ≤ Usize.max)
    (hq : ∀ i s, i.val < n.val → rowsI.row self.rows i = ok (some s) → s.tx.len ≠ 0#usize →
      ∀ met pay, refM.as_ref s.tx.meta = ok met → refP.as_ref s.tx.payload = ok pay →
      s.tx.start.val < met.length ∧ ∀ m ∈ met.val[s.tx.start.val]?,
        m.offset.val + m.len.val ≤ pay.length ∧ Udp.headerLen + m.len.val ≤ Udp.maxLength) :
    ∃ o self1,
      Udp.Insts.Fictionet_coreLayerLayerUpDatagramTupleTransportErrorTupleIcmpMessageFromUdpUsizeTupleIcmpMessageToUdpUsizeTupleIpSendTupleTuplePortUnreachableTupleRecvError.prepare
        refM mutM refP mutP rowsI self now = ok (o, self1) ∧
      match o with
      | none => ∀ i s, i.val < n.val → rowsI.row self.rows i = ok (some s) → s.tx.len = 0#usize
      | some h => h.requested.protocol.val = Udp.protocolNumber.toNat ∧
          ∃ i s met pay m, i.val < n.val ∧ rowsI.row self.rows i = ok (some s) ∧
            s.tx.len ≠ 0#usize ∧ refM.as_ref s.tx.meta = ok met ∧
            refP.as_ref s.tx.payload = ok pay ∧ met.val[s.tx.start.val]? = some m ∧
            h.requested.destination = m.remote ∧
            resolved m.local self.source4 self.source6 = ok h.requested.source ∧
            h.len.val = (Udp.layout ⟨s.port.val, m.port.val,
              octs ((pay.val.drop m.offset.val).take m.len.val)⟩ 0).length ∧
            ∀ out : Slice U8, out.length = h.len.val → ∀ A : Udp.IpAddrs,
              ipOf h.requested.source h.requested.destination A →
              ∃ self2 out',
                Udp.Insts.Fictionet_coreLayerLayerUpDatagramTupleTransportErrorTupleIcmpMessageFromUdpUsizeTupleIcmpMessageToUdpUsizeTupleIpSendTupleTuplePortUnreachableTupleRecvError.emit
                  refM mutM refP mutP rowsI self1 now out = ok (self2, out') ∧
                octs out'.val = Udp.layout ⟨s.port.val, m.port.val,
                    octs ((pay.val.drop m.offset.val).take m.len.val)⟩
                  (Udp.transmittedChecksum (Udp.computedChecksum A (Udp.layout ⟨s.port.val,
                    m.port.val, octs ((pay.val.drop m.offset.val).take m.len.val)⟩ 0))) ∧
                Udp.Encodes { addrs := A } ⟨s.port.val, m.port.val,
                  octs ((pay.val.drop m.offset.val).take m.len.val)⟩ (octs out'.val) := by
  have hrow : ∀ i, ∃ o, rowsI.row self.rows i = ok o := fun i => by
    obtain ⟨o, _, h, _⟩ := hR i
    exact ⟨o, h⟩
  obtain ⟨r, hr, hm⟩ := next_sender_loop_spec rowsI self.rows self.turn n hrow hturn n.val 0#usize
    (by simp)
  have hns : Udp.next_sender refM mutM refP mutP rowsI self = ok r := by
    unfold Udp.next_sender
    simp [hn, hr]
  rcases r with _ | at'
  · refine ⟨none, { self with chosen := core.num.Usize.MAX }, ?_, ?_⟩
    · unfold Udp.Insts.Fictionet_coreLayerLayerUpDatagramTupleTransportErrorTupleIcmpMessageFromUdpUsizeTupleIcmpMessageToUdpUsizeTupleIpSendTupleTuplePortUnreachableTupleRecvError.prepare
      simp [hns]
    · intro i s hi hs
      obtain ⟨k, hk, hkv⟩ := reach self.turn.val n.val i.val hi
      exact hm k (by simp) hk i hkv.symm s hs
  · obtain ⟨hatn, s, hs, hlen⟩ := hm
    have hne : s.tx.len ≠ 0#usize := by
      intro e; rw [e] at hlen; exact absurd hlen (by decide)
    obtain ⟨met, -, hmet, -, -⟩ := hM s.tx.meta
    obtain ⟨pay, -, hpay, -, -⟩ := hP s.tx.payload
    obtain ⟨hst, hmm⟩ := hq at' s hatn hs hne met pay hmet hpay
    set m := met.val[s.tx.start.val]'hst with hmdef
    obtain ⟨hfit, hsmall⟩ := hmm m (by rw [hmdef]; simp [List.getElem?_eq_getElem hst])
    have hfront := front_spec refM mutM refP mutP s.tx met hmet hne hst
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by
      simp only [Udp.headerLen, Udp.maxLength] at hsmall; simp only [HEADER]; scalar_tac))
    obtain ⟨addrR, haddrR⟩ := resolved_spec m.local self.source4 self.source6
    have hprep : Udp.Insts.Fictionet_coreLayerLayerUpDatagramTupleTransportErrorTupleIcmpMessageFromUdpUsizeTupleIcmpMessageToUdpUsizeTupleIpSendTupleTuplePortUnreachableTupleRecvError.prepare
        refM mutM refP mutP rowsI self now =
        ok (some ⟨i, (⟨addrR, m.remote, PROTOCOL, 0#u8, none, false, (), (), none, false⟩ :
            fictionet_interface_datagrams.IpSend Unit Unit)⟩, ({ self with chosen := at' })) := by
      unfold Udp.Insts.Fictionet_coreLayerLayerUpDatagramTupleTransportErrorTupleIcmpMessageFromUdpUsizeTupleIcmpMessageToUdpUsizeTupleIpSendTupleTuplePortUnreachableTupleRecvError.prepare
      simp [hns, hs, hfront, ← hmdef, hi, haddrR, send_of]
    have hdatalen : ((pay.val.drop m.offset.val).take m.len.val).length = m.len.val := by
      simp only [List.length_take, List.length_drop]
      have : m.offset.val + m.len.val ≤ pay.val.length := hfit
      omega
    have hHv : HEADER.val = 8 := by simp only [HEADER]; rfl
    refine ⟨_, _, hprep, ?_, at', s, met, pay, m, hatn, hs, hne, hmet, hpay,
      by rw [hmdef]; simp [List.getElem?_eq_getElem hst], rfl, haddrR, ?_, ?_⟩
    · show PROTOCOL.val = 17
      simp only [PROTOCOL]; rfl
    · show i.val = _
      rw [Udp.layout_eq, List.length_append, Udp.length_headerBytes, octs_length, hdatalen, hiv,
        hHv]
      rfl
    · intro out hout A hA
      rw [ipOf_eq] at hA
      obtain ⟨o', back, hrow', hrm⟩ := hR at'
      rw [hs, Result.ok.injEq] at hrow'
      subst hrow'
      have hout' : out.length = 8 + m.len.val := by rw [hout]; show i.val = _; rw [hiv, hHv]
      obtain ⟨⟨s1, imb⟩, hs1, hs1v, hs1l, himb⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
          ({ start := HEADER } : core.ops.range.RangeFrom Usize) out
          (by show HEADER.val ≤ out.length; rw [hHv]; omega))
      obtain ⟨d, hd, hdv⟩ := front_data_spec refM mutM refP mutP s.tx met pay hmet hpay hne hst hfit
      have hdl : d.length = m.len.val := by
        show d.val.length = _; rw [hdv]; exact hdatalen
      obtain ⟨s3, hs3, hs3e⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
        core.marker.CopyU8 s1 d (by rw [hs1l, hdl]; show out.length - HEADER.val = _; rw [hHv]; omega))
      rw [hs3e] at hs3
      have hAc : SameIp addrR m.remote ({ addrs := A } : Udp.SendCtx).checksumAddrs := by
        rw [checksumAddrs_eq]; exact hA
      obtain ⟨x, hx, hsame⟩ := udp_addresses_spec addrR m.remote _ hAc
      obtain ⟨w, out2, hw, hwiff, hwenc, -⟩ := UdpDatagram.write_rfc x { addrs := A } hsame s.port
        m.port .Computed (fun h => by cases h) (imb d)
      have hout1 : (imb d).val = out.val.take 8 ++ d.val := by
        rw [himb]
        simp only [List.setSlice!]
        show _ = _
        have hl : out.val.length = 8 + d.val.length := by
          rw [show d.val.length = d.length from rfl, hdl]; exact hout'
        rw [hHv]
        simp [hl]
      have hdrop : (imb d).val.drop Udp.headerLen = d.val := by
        rw [hout1]
        have : (out.val.take 8).length = 8 := by
          simp only [List.length_take]; have : 8 ≤ out.val.length := by
            show 8 ≤ out.length; omega
          omega
        exact List.drop_left' this
      have hwt : w = true := by
        rw [hwiff, hdrop]
        refine ⟨?_, by scalar_tac, by scalar_tac, ?_⟩
        · show Udp.headerLen ≤ (imb d).val.length
          rw [hout1]; simp only [List.length_append, List.length_take, Udp.headerLen]
          have : 8 ≤ out.val.length := by show 8 ≤ out.length; omega
          omega
        · rw [octs_length]
          show Udp.headerLen + d.length ≤ _
          rw [hdl]; exact hsmall
      have henc := hwenc hwt
      rw [hdrop, hdv] at henc
      obtain ⟨q', hq'⟩ := pop_spec refM mutM refP mutP s.tx met hmet hne hst
      obtain ⟨t1, ht1, -⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by
        have := n.hBounds; scalar_tac))
      have hemit : Udp.Insts.Fictionet_coreLayerLayerUpDatagramTupleTransportErrorTupleIcmpMessageFromUdpUsizeTupleIcmpMessageToUdpUsizeTupleIpSendTupleTuplePortUnreachableTupleRecvError.emit
          refM mutM refP mutP rowsI ({ self with chosen := at' }) now out =
          ok ((⟨back (some ⟨s.port, s.address, s.rx, q'⟩), t1, core.num.Usize.MAX, self.source4,
            self.source6, self.queues⟩ : Udp M P R), out2) := by
        unfold Udp.Insts.Fictionet_coreLayerLayerUpDatagramTupleTransportErrorTupleIcmpMessageFromUdpUsizeTupleIcmpMessageToUdpUsizeTupleIpSendTupleTuplePortUnreachableTupleRecvError.emit
        have hlenout : Slice.len out = i := UScalar.eq_of_val_eq (by rw [slice_len_val, hout])
        simp [hrm, hfront, ← hmdef, hi, hlenout, hs1, hd, hs3, haddrR, hx, hw, hq', ht1]
      refine ⟨_, out2, hemit, ?_, ?_⟩
      · obtain ⟨y, hy, hyc⟩ := henc.2.2.2
        rw [hy, checksumAddrs_eq] at *
        rcases hyc with hyc | ⟨-, hmo⟩
        · rw [hyc]
        · exfalso
          obtain ⟨-, hmo⟩ := hmo
          rcases hmo with ⟨-, h⟩ | ⟨-, h, -⟩
          · cases h
          · exact no_tunnel _ h
      · exact henc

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

theorem ends_in_v4 (dg : fictionet_interface_datagrams.Datagram Unit) (p : Slice U8)
    (h20 : 20 ≤ p.length) (hv : ∀ x, p.val[0]? = some x → x.val / 16 ≠ 6) :
    ∃ a b, fictionet_interface_datagrams.DatagramTuple.ends_in dg p =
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
  unfold fictionet_interface_datagrams.DatagramTuple.ends_in
  rw [octet_spec p 0#usize h0]
  simp only [z, hs, bind_ok, hn6, ↓reduceIte, ha, hb]

theorem bytes_in_spec (dg : fictionet_interface_datagrams.Datagram Unit) (p : Slice U8)
    (h1 : dg.start.val ≤ dg.end.val) (h2 : dg.end.val ≤ p.length) :
    ∃ s, fictionet_interface_datagrams.DatagramTuple.bytes_in dg p = ok s ∧
      s.val = p.val.slice dg.start.val dg.end.val := by
  have c1 : (UScalar.cast .Usize dg.start).val = dg.start.val := U32.cast_Usize_val_eq _
  have c2 : (UScalar.cast .Usize dg.end).val = dg.end.val := U32.cast_Usize_val_eq _
  obtain ⟨t, ht, htv, -⟩ := ok_of_spec' (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    ({ start := UScalar.cast .Usize dg.start, «end» := UScalar.cast .Usize dg.end } :
      core.ops.range.Range Usize) p (by show (UScalar.cast .Usize dg.start).val ≤ (UScalar.cast .Usize dg.end).val; omega)
      (by show (UScalar.cast .Usize dg.end).val ≤ p.length; omega))
  refine ⟨t, ?_, by rw [htv]; simp only [c1, c2]⟩
  unfold fictionet_interface_datagrams.DatagramTuple.bytes_in fictionet_interface_datagrams.within
  have hn1 : ¬ (UScalar.cast .Usize dg.start > UScalar.cast .Usize dg.end) := by
    intro h; have : (UScalar.cast .Usize dg.end).val < (UScalar.cast .Usize dg.start).val := h; omega
  have hn2 : ¬ (UScalar.cast .Usize dg.end > Slice.len p) := by
    intro h; have : (Slice.len p).val < (UScalar.cast .Usize dg.end).val := h
    rw [slice_len_val] at this; omega
  simp only [lift, bind_ok, hn1, hn2, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    Slice.index_SliceIndexRangeUsizeSliceInst, ht]

end UdpLayerRfc
