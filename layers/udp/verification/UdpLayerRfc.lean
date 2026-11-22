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
  up, `take` does what `ArrivalAllowed` allows:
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
    addresses and its source port (zero for none, `replyPort`) appended at
    the back, or, when that socket's queue has no room, `lost`, which
    `rfc/udp` allows only for a receive buffer that still holds data the
    application has not received (RFC 8085 5).
* `send_rfc` (send). `prepare` picks the next socket with a queued datagram
  (round robin from `turn`), or none exactly when no socket has one; its
  header asks IP for protocol 17 and gives the length of the datagram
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
  address; and no IP options came with it. The boundary record
  (`fictionet_layer_boundary.Datagram`) carries neither the specific
  destination nor the options, so a socket bound to one address does not
  get a broadcast or multicast datagram for that address, and options are
  not passed up (RFC 1122 4.1.3.2).
* Each receive queue has at least one entry and room for the largest data
  (65527 octets): `rfc/udp` allows a loss only when the receive buffer
  still holds data, so an empty queue must take any datagram. With a
  smaller arena `take` drops a datagram into an empty queue, which
  `rfc/udp` does not allow.
* Each queued datagram to send fits the 16-bit Length (`Udp.headerLen +
  len ≤ Udp.maxLength`): `emit` does not check, and for a longer one it
  writes the data with eight octets it did not write before them.
* The queue and turn positions stay within `usize` (sums of slice lengths
  and positions), and a queued entry lies inside its queue's octets.

Not covered here: the source address a send uses (`SourceOk`, RFC 1122
4.1.3.6; `resolved` gives the interface's when the socket names none), IP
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

/-- The octets of a 32-bit address. -/
def be4 (x : U32) : List UInt8 := octs (core.num.U32.to_be_bytes x).val

/-- The octets of a 128-bit address. -/
def be16 (x : U128) : List UInt8 := octs (core.num.U128.to_be_bytes x).val

@[simp] theorem be4_length (x : U32) : (be4 x).length = 4 := by simp [be4]

@[simp] theorem be16_length (x : U128) : (be16 x).length = 16 := by simp [be16]

theorem be4_inj {x y : U32} (h : be4 x = be4 y) : x = y := by
  have e := octs_inj h
  have hx := CodecMeaning.u32_to_be_bytes x
  have hy := CodecMeaning.u32_to_be_bytes y
  rw [hx, hy] at e
  have := congrArg Wire.beNat e
  rw [Wire.beNat_beBytes, Wire.beNat_beBytes] at this
  have hxl : x.val < 256 ^ 4 := by scalar_tac
  have hyl : y.val < 256 ^ 4 := by scalar_tac
  rw [Nat.mod_eq_of_lt hxl, Nat.mod_eq_of_lt hyl] at this
  exact UScalar.eq_of_val_eq this

theorem be16_inj {x y : U128} (h : be16 x = be16 y) : x = y := by
  have e := octs_inj h
  have hx := CodecMeaning.u128_to_be_bytes x
  have hy := CodecMeaning.u128_to_be_bytes y
  rw [hx, hy] at e
  have := congrArg Wire.beNat e
  rw [Wire.beNat_beBytes, Wire.beNat_beBytes] at this
  have hxl : x.val < 256 ^ 16 := by scalar_tac
  have hyl : y.val < 256 ^ 16 := by scalar_tac
  rw [Nat.mod_eq_of_lt hxl, Nat.mod_eq_of_lt hyl] at this
  exact UScalar.eq_of_val_eq this

/-- The translated addresses are the spec's IP addresses: the same family,
the same octets. -/
def SameIp : fictionet_layer_boundary.Addresses → Udp.IpAddrs → Prop
  | .V4 s d, .v4 s' d' _ _ => be4 s = s' ∧ be4 d = d'
  | .V6 s d, .v6 s' d' _ _ => be16 s = s' ∧ be16 d = d'
  | _, _ => False

/-- The destination address's octets. -/
def dstOcts : fictionet_layer_boundary.Addresses → List UInt8
  | .V4 _ d => be4 d
  | .V6 _ d => be16 d

/-- A socket's local address's octets: the source field of its addresses. -/
def localOcts : Option fictionet_layer_boundary.Addresses → Option (List UInt8)
  | none => none
  | some (.V4 s _) => some (be4 s)
  | some (.V6 s _) => some (be16 s)

theorem sameIp_dst {b : fictionet_layer_boundary.Addresses} {A : Udp.IpAddrs} (h : SameIp b A) :
    A.dst = dstOcts b := by
  match b, A, h with
  | .V4 _ _, .v4 _ _ _ _, ⟨_, hd⟩ => exact hd.symm
  | .V6 _ _, .v6 _ _ _ _, ⟨_, hd⟩ => exact hd.symm

theorem bound_to_spec (a : Option fictionet_layer_boundary.Addresses)
    (d : fictionet_layer_boundary.Addresses) :
    ∃ b, bound_to a d = ok b ∧ (b = true ↔ (a = none ∨ localOcts a = some (dstOcts d))) := by
  unfold bound_to
  rcases a with _ | ⟨s, _⟩ | ⟨s, _⟩ <;> rcases d with ⟨_, d⟩ | ⟨_, d⟩
  · exact ⟨true, rfl, by simp⟩
  · exact ⟨true, rfl, by simp⟩
  · refine ⟨_, rfl, ?_⟩
    simp only [localOcts, dstOcts, decide_eq_true_eq, reduceCtorEq, Option.some.injEq, false_or]
    exact ⟨fun h => h ▸ rfl, be4_inj⟩
  · refine ⟨false, rfl, ?_⟩
    simp only [localOcts, dstOcts, reduceCtorEq, Option.some.injEq, false_or, Bool.false_eq_true,
      false_iff]
    intro h
    have := congrArg List.length h
    simp at this
  · refine ⟨false, rfl, ?_⟩
    simp only [localOcts, dstOcts, reduceCtorEq, Option.some.injEq, false_or, Bool.false_eq_true,
      false_iff]
    intro h
    have := congrArg List.length h
    simp at this
  · refine ⟨_, rfl, ?_⟩
    simp only [localOcts, dstOcts, decide_eq_true_eq, reduceCtorEq, Option.some.injEq, false_or]
    exact ⟨fun h => h ▸ rfl, be16_inj⟩

set_option quotPrecheck false in
/-- The translated addresses are the spec's (as in `UdpDatagram`). -/
scoped notation:max "same " a:max addrs:max =>
  match (generalizing := false) a, addrs with
  | fictionet_proto_udp.datagram.Addresses.V4 s d, Udp.IpAddrs.v4 s' d' _ _ =>
      octs s.val = s' ∧ octs d.val = d'
  | fictionet_proto_udp.datagram.Addresses.V6 s d, Udp.IpAddrs.v6 s' d' _ _ =>
      octs s.val = s' ∧ octs d.val = d'
  | _, _ => False

theorem udp_addresses_spec (b : fictionet_layer_boundary.Addresses) (A : Udp.IpAddrs)
    (h : SameIp b A) : ∃ x, udp_addresses b = ok x ∧ same x A := by
  unfold udp_addresses
  match b, A, h with
  | .V4 s d, .v4 _ _ _ _, ⟨hs, hd⟩ =>
    exact ⟨.V4 (core.num.U32.to_be_bytes s) (core.num.U32.to_be_bytes d), by simp [lift], hs, hd⟩
  | .V6 s d, .v6 _ _ _ _, ⟨hs, hd⟩ =>
    exact ⟨.V6 (core.num.U128.to_be_bytes s) (core.num.U128.to_be_bytes d), by simp [lift], hs, hd⟩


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
theorem checksum_ok_spec (b : fictionet_layer_boundary.Addresses) (A : Udp.IpAddrs)
    (hA : SameIp b A) (o : Slice U8) (h8 : Udp.headerLen ≤ o.length) (H : Udp.Header)
    (hp : Udp.parseHeader (octs o.val) = some H) :
    ∃ c, checksum_ok b o = ok c ∧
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
    match b, A, hA with
    | .V4 _ _, .v4 _ _ _ _, _ =>
      refine ⟨true, rfl, ?_⟩
      simp [hv, Udp.noChecksum, Udp.IpAddrs.isV6]
    | .V6 _ _, .v6 _ _ _ _, _ =>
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
    obtain ⟨x, hx, hsame⟩ := udp_addresses_spec b A hA
    rw [hx, bind_ok]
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
def FromIp (b : fictionet_layer_boundary.Addresses) (a : Udp.Host.Arrival) : Prop :=
  match b with
  | .V4 s d => a.source = be4 s ∧ a.destination = be4 d
  | .V6 s d => a.source = be16 s ∧ a.destination = be16 d

theorem arrival_ctx (b : fictionet_layer_boundary.Addresses) (a : Udp.Host.Arrival)
    (h : FromIp b a) :
    ∃ A, SameIp b A ∧ a.ctx {} = some (a.ctxAt {} A) := by
  unfold Udp.Host.Arrival.ctx Udp.Host.Arrival.addrs Udp.Host.ipAddrsOf
  match b, h with
  | .V4 s d, ⟨hs, hd⟩ =>
    have l1 : a.source.length = 4 := by rw [hs]; simp
    have l2 : a.destination.length = 4 := by rw [hd]; simp
    refine ⟨.v4 a.source a.destination l1 l2, ⟨hs.symm, hd.symm⟩, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true ⟨l1, l2⟩)]
    rfl
  | .V6 s d, ⟨hs, hd⟩ =>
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
theorem verdict (ctx : Udp.RecvCtx) (below : fictionet_layer_boundary.Addresses)
    (hA : SameIp below ctx.addrs) (hs : ctx.sourceInvalid = false)
    (hr : ctx.refuseNoChecksum = false) (ht : ctx.tunnelPorts = []) (octets : Slice U8) :
    ∃ r, fictionet_proto_udp.datagram.read octets = ok r ∧
      match r with
      | .Err _ => (∀ D, ¬ Udp.Receive ctx (octs octets.val) (.accept D)) ∧
          ∃ e, Udp.RejectAllowed ctx (octs octets.val) e
      | .Ok d => d.octets.length ≤ octets.length ∧
          Udp.parseHeader (octs octets.val) = some (spec d.header) ∧
          Udp.LengthOk (octs octets.val) (spec d.header) ∧
          octs d.octets.val = Udp.datagramBytes (octs octets.val) (spec d.header) ∧
          ∀ o : Slice U8, o.val = d.octets.val → ∃ c, checksum_ok below o = ok c ∧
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
    obtain ⟨c, hc, hiff⟩ := checksum_ok_spec below ctx.addrs hA o h8 H hph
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
    (dest : fictionet_layer_boundary.Addresses) : Prop :=
  s.port = port ∧ port ≠ 0#u16 ∧ bound_to s.address dest = ok true

theorem find_loop_spec {M P R : Type} (rowsI : fictionet_layer_boundary.Rows R (Socket M P))
    (t : R) (port : U16) (dest : fictionet_layer_boundary.Addresses) (count : Usize)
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
    (q : Queue M P) (addresses : fictionet_layer_boundary.Addresses) (port : U16)
    (data : Slice U8) (met : Slice Meta) (pay : Slice U8)
    (hm : refM.as_ref q.meta = ok met) (hp : refP.as_ref q.payload = ok pay)
    (hl : q.len.val ≤ met.length)
    (hs : q.len.val ≠ 0 → q.start.val < met.length ∧
      ∀ m ∈ met.val[q.start.val]?, m.offset.val ≤ pay.length)
    (ht : q.tail.val ≤ pay.length) (hover : pay.length + data.length ≤ Usize.max)
    (hdouble : met.length + met.length ≤ Usize.max) :
    ∃ b q', Queue.push refM mutM refP mutP q addresses port data = ok (b, q') ∧
      (b = false → q' = q ∧ (q.len.val ≠ 0 ∨ met.length = 0 ∨ pay.length < data.length)) ∧
      (b = true → ∃ at' : Usize, at'.val + data.length ≤ pay.length ∧
        refM.as_ref q'.meta = ok (met.set
          ⟨BitVec.ofNat _ ((q.start.val + q.len.val) % met.length)⟩
          ⟨addresses, port, at', Slice.len data⟩) ∧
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
      ⟨addresses, port, at', Slice.len data⟩ hslotlt)
    obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := q.len) (y := 1#usize) (by scalar_tac))
    have heq : Queue.push refM mutM refP mutP q addresses port data =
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
def toAddress : fictionet_layer_boundary.Addresses → Udp.Host.Address
  | .V4 s _ => .v4 (be4 s) (by simp)
  | .V6 s _ => .v6 (be16 s) (by simp)

theorem toAddress_octets (o : Option fictionet_layer_boundary.Addresses) :
    (o.map toAddress).map Udp.Host.Address.octets = localOcts o := by
  rcases o with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

theorem localOcts_none {o : Option fictionet_layer_boundary.Addresses} (h : localOcts o = none) :
    o = none := by
  rcases o with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all [localOcts]

/-- A receive port that stands for a socket takes a datagram exactly when
`find` would take it for that socket. -/
theorem receives_iff {M P : Type} (ctx : Udp.RecvCtx) (below : fictionet_layer_boundary.Addresses)
    (hA : SameIp below ctx.addrs) (s : Socket M P)
    (hspec : ctx.specificDestination = some ctx.addrs.dst ∨ s.address = none)
    (p : Udp.Host.ReceivePort) (port : U16) (D : Udp.Delivered) (hDport : D.dstPort = port.val)
    (hDsd : D.specificDestination = ctx.specificDestination) (hpp : p.port = s.port.val)
    (hpr : p.remote = none) (hpa : p.address.map Udp.Host.Address.octets = localOcts s.address)
    (hs0 : s.port ≠ 0#u16) :
    p.Receives D ↔ Takes s port below := by
  obtain ⟨b, hb, hbv⟩ := bound_to_spec s.address below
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
scoped notation:max "fromIp " b:max a:max =>
  match (generalizing := false) b with
  | fictionet_layer_boundary.Addresses.V4 s d =>
      (a).source = octs (core.num.U32.to_be_bytes s).val ∧
        (a).destination = octs (core.num.U32.to_be_bytes d).val
  | fictionet_layer_boundary.Addresses.V6 s d =>
      (a).source = octs (core.num.U128.to_be_bytes s).val ∧
        (a).destination = octs (core.num.U128.to_be_bytes d).val

set_option quotPrecheck false in
/-- A socket's local address, as octets: the source of its addresses, or
none for every local address. -/
scoped notation:max "localOf " o:max =>
  match (generalizing := false) o with
  | none => (none : Option (List UInt8))
  | some (fictionet_layer_boundary.Addresses.V4 s _) => some (octs (core.num.U32.to_be_bytes s).val)
  | some (fictionet_layer_boundary.Addresses.V6 s _) => some (octs (core.num.U128.to_be_bytes s).val)

set_option quotPrecheck false in
/-- `as_ref` and `as_mut` give the same slice, and what is written back
through `as_mut` with that length is what `as_ref` then gives. -/
scoped notation:max "lawful " r:max m:max =>
  ∀ x, ∃ s back, core.convert.AsRef.as_ref r x = ok s ∧
    core.convert.AsMut.as_mut m x = ok (s, back) ∧
    ∀ s', Slice.length s' = Slice.length s → core.convert.AsRef.as_ref r (back s') = ok s'

theorem localOf_eq (o : Option fictionet_layer_boundary.Addresses) : (localOf o) = localOcts o := by
  rcases o with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

theorem fromIp_eq (b : fictionet_layer_boundary.Addresses) (a : Udp.Host.Arrival) :
    (fromIp b a) = FromIp b a := by
  rcases b with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

/-! ## Receive -/

theorem take_rfc {M P R : Type}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_layer_boundary.Rows R (Socket M P))
    (self : Udp M P R) (below : fictionet_layer_boundary.Datagram) (octets : Slice U8)
    (st : Udp.Host.State) (a : Udp.Host.Arrival) (n : Usize)
    (hbytes : a.bytes = octs octets.val)
    (haddr : fromIp below.addresses a)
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
    ∃ r self', Udp.take refM mutM refP mutP rowsI self below octets = ok (r, self') ∧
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
                m.addresses = below.addresses ∧ m.offset = at' ∧ m.len.val = data.length ∧
                d.srcPort = (if m.port.val = 0 then none else some m.port.val)) ∧
              (∃ pay', refP.as_ref q.payload = ok pay' ∧ pay'.val = pay.val.setSlice! at'.val data) ∧
              q.start = s.rx.start ∧ q.len.val = s.rx.len.val + 1 ∧
              q.tail.val = at'.val + data.length) := by
  rw [fromIp_eq] at haddr
  obtain ⟨A, hA, hctx⟩ := arrival_ctx below.addresses a haddr
  obtain ⟨hsrc, hdel, hspec⟩ := hip _ hctx
  set ctx := a.ctxAt {} A with hctxdef
  have hrf : ctx.refuseNoChecksum = false := rfl
  have htp : ctx.tunnelPorts = [] := rfl
  have hctxA : ctx.addrs = A := rfl
  rw [← hctxA] at hA
  have hrow : ∀ i, ∃ o, rowsI.row self.rows i = ok o := fun i => by
    obtain ⟨o, _, h, _⟩ := hR i
    exact ⟨o, h⟩
  obtain ⟨r, hr, hm⟩ := verdict ctx below.addresses hA hsrc hrf htp octets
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
        simp [hr, hs0, hc]
      · exact Udp.rejectWithoutLogs he
      · exact hno
    · obtain ⟨hnorej, hacc⟩ := hct rfl
      set H := spec dd.header with hHdef
      set port := core.num.U16.from_be_bytes dd.header.destination with hportdef
      set sport := core.num.U16.from_be_bytes dd.header.source with hsportdef
      obtain ⟨fr, hfr, hfm⟩ := find_loop_spec rowsI self.rows port below.addresses n hrow n.val
        0#usize (by simp)
      have hfind : Udp.find refM mutM refP mutP rowsI self port below.addresses = ok fr := by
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
      · refine ⟨.Refused .Unreachable, self, ?_, ctx, hctx, rfl, ?_, ?_, hnorej⟩
        · unfold Udp.take
          simp [hr, hs0, hc, fictionet_pz.byteorder.U16.get, ← hportdef, hfind]
        · have hun : ∀ p ∈ st.ports, ¬ p.Receives D := by
            intro p hpm hrc
            obtain ⟨i, s, hin, hsi, hs0', hpp, hpr, hpa⟩ := (hports p).1 hpm
            rw [localOf_eq] at hpa
            have := (receives_iff ctx below.addresses hA s (hspecs i s hsi) p port D rfl rfl hpp hpr
              hpa hs0').1 hrc
            exact hfm i (by simp) hin s hsi this
          exact ⟨ctx, hctx, ⟨D, hD, hun⟩, fun h => by cases h⟩
        · intro hnf
          have hun : ∀ p ∈ st.ports, ¬ p.Receives D := by
            intro p hpm hrc
            obtain ⟨i, s, hin, hsi, hs0', hpp, hpr, hpa⟩ := (hports p).1 hpm
            rw [localOf_eq] at hpa
            have := (receives_iff ctx below.addresses hA s (hspecs i s hsi) p port D rfl rfl hpp hpr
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
          below.addresses sport s2 met pay hmet hpay hlq hsq htq
          (by have := hpover; simp only [Udp.maxLength, Udp.headerLen] at hs2small this ⊢; omega)
          hdouble
        have hs0' : s.port ≠ 0#u16 := by rw [hT.1]; exact hT.2.1
        let p : Udp.Host.ReceivePort := ⟨s.address.map toAddress, s.port.val, none⟩
        have hpa : p.address.map Udp.Host.Address.octets = localOcts s.address :=
          toAddress_octets s.address
        have hpmem : p ∈ st.ports :=
          (hports p).2 ⟨j, s, hjn, hsj, hs0', rfl, rfl, by rw [localOf_eq]; exact hpa⟩
        have hrecv : p.Receives D :=
          (receives_iff ctx below.addresses hA s (hspecs j s hsj) p port D rfl rfl rfl rfl hpa hs0').2
            hT
        have htake : Udp.take refM mutM refP mutP rowsI self below octets =
            ok (.Done, { self with rows := back (some { s with rx := q' }) }) := by
          unfold Udp.take
          simp [hr, hs0, hc, fictionet_pz.byteorder.U16.get, ← hportdef, ← hsportdef, hfind, hrm,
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
          refine ⟨_, ⟨below.addresses, sport, at', Slice.len s2⟩, hmq, ?_, rfl, rfl,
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
      simp [hr]
    · exact Udp.rejectWithoutLogs he'
    · exact hno

#print axioms take_rfc

/-- The layer's `arrive` is `take`. -/
theorem arrive_eq {M P R : Type}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_layer_boundary.Rows R (Socket M P)) (self : Udp M P R) (now : U64)
    (below : fictionet_layer_boundary.Datagram) (octets : Slice U8) :
    Udp.Insts.Fictionet_coreLayerLayerDatagramBlankBlankDatagramPortRefusalBlank.arrive
      refM mutM refP mutP rowsI self now below octets =
      Udp.take refM mutM refP mutP rowsI self below octets := rfl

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

theorem next_sender_loop_spec {M P R : Type} (rowsI : fictionet_layer_boundary.Rows R (Socket M P))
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

theorem resolved_spec (a : fictionet_layer_boundary.Addresses) (s4 : U32) (s6 : U128) :
    ∃ x, resolved a s4 s6 = ok x := by
  unfold resolved
  rcases a with ⟨s, d⟩ | ⟨s, d⟩
  · by_cases h : s = 0#u32 <;> simp [h]
  · by_cases h : s = 0#u128 <;> simp [h]

theorem checksumAddrs_eq (A : Udp.IpAddrs) : ({ addrs := A } : Udp.SendCtx).checksumAddrs = A := by
  cases A <;> rfl

set_option quotPrecheck false in
/-- The translated addresses given to IP are the spec's IP addresses. -/
scoped notation:max "ipOf " b:max A:max =>
  match (generalizing := false) b, A with
  | fictionet_layer_boundary.Addresses.V4 s d, Udp.IpAddrs.v4 s' d' _ _ =>
      octs (core.num.U32.to_be_bytes s).val = s' ∧ octs (core.num.U32.to_be_bytes d).val = d'
  | fictionet_layer_boundary.Addresses.V6 s d, Udp.IpAddrs.v6 s' d' _ _ =>
      octs (core.num.U128.to_be_bytes s).val = s' ∧ octs (core.num.U128.to_be_bytes d).val = d'
  | _, _ => False

theorem ipOf_eq (b : fictionet_layer_boundary.Addresses) (A : Udp.IpAddrs) :
    (ipOf b A) = SameIp b A := by
  rcases b with ⟨_, _⟩ | ⟨_, _⟩ <;> cases A <;> rfl

theorem send_rfc {M P R : Type}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_layer_boundary.Rows R (Socket M P))
    (self : Udp M P R) (now : U64) (n : Usize)
    (hM : lawful refM mutM) (hP : lawful refP mutP)
    (hR : ∀ i, ∃ o back, rowsI.row self.rows i = ok o ∧ rowsI.row_mut self.rows i = ok (o, back))
    (hn : rowsI.count self.rows = ok n) (hturn : self.turn.val + n.val ≤ Usize.max)
    (hq : ∀ i s, i.val < n.val → rowsI.row self.rows i = ok (some s) → s.tx.len ≠ 0#usize →
      ∀ met pay, refM.as_ref s.tx.meta = ok met → refP.as_ref s.tx.payload = ok pay →
      s.tx.start.val < met.length ∧ ∀ m ∈ met.val[s.tx.start.val]?,
        m.offset.val + m.len.val ≤ pay.length ∧ Udp.headerLen + m.len.val ≤ Udp.maxLength) :
    ∃ o self1,
      Udp.Insts.Fictionet_coreLayerLayerDatagramBlankBlankDatagramPortRefusalBlank.prepare
        refM mutM refP mutP rowsI self now = ok (o, self1) ∧
      match o with
      | none => ∀ i s, i.val < n.val → rowsI.row self.rows i = ok (some s) → s.tx.len = 0#usize
      | some h => h.requested.protocol.val = Udp.protocolNumber.toNat ∧
          ∃ i s met pay m, i.val < n.val ∧ rowsI.row self.rows i = ok (some s) ∧
            s.tx.len ≠ 0#usize ∧ refM.as_ref s.tx.meta = ok met ∧
            refP.as_ref s.tx.payload = ok pay ∧ met.val[s.tx.start.val]? = some m ∧
            h.len.val = (Udp.layout ⟨s.port.val, m.port.val,
              octs ((pay.val.drop m.offset.val).take m.len.val)⟩ 0).length ∧
            ∀ out : Slice U8, out.length = h.len.val → ∀ A : Udp.IpAddrs,
              ipOf h.requested.addresses A →
              ∃ self2 out',
                Udp.Insts.Fictionet_coreLayerLayerDatagramBlankBlankDatagramPortRefusalBlank.emit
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
    · unfold Udp.Insts.Fictionet_coreLayerLayerDatagramBlankBlankDatagramPortRefusalBlank.prepare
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
    obtain ⟨addrR, haddrR⟩ := resolved_spec m.addresses self.source4 self.source6
    have hprep : Udp.Insts.Fictionet_coreLayerLayerDatagramBlankBlankDatagramPortRefusalBlank.prepare
        refM mutM refP mutP rowsI self now =
        ok (some { len := i, requested := { addresses := addrR, protocol := PROTOCOL } },
          { self with chosen := at' }) := by
      unfold Udp.Insts.Fictionet_coreLayerLayerDatagramBlankBlankDatagramPortRefusalBlank.prepare
      simp [hns, hs, hfront, ← hmdef, hi, haddrR]
    have hdatalen : ((pay.val.drop m.offset.val).take m.len.val).length = m.len.val := by
      simp only [List.length_take, List.length_drop]
      have : m.offset.val + m.len.val ≤ pay.val.length := hfit
      omega
    have hHv : HEADER.val = 8 := by simp only [HEADER]; rfl
    refine ⟨_, _, hprep, ?_, at', s, met, pay, m, hatn, hs, hne, hmet, hpay,
      by rw [hmdef]; simp [List.getElem?_eq_getElem hst], ?_, ?_⟩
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
      have hAc : SameIp addrR ({ addrs := A } : Udp.SendCtx).checksumAddrs := by
        rw [checksumAddrs_eq]; exact hA
      obtain ⟨x, hx, hsame⟩ := udp_addresses_spec addrR _ hAc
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
      have hemit : Udp.Insts.Fictionet_coreLayerLayerDatagramBlankBlankDatagramPortRefusalBlank.emit
          refM mutM refP mutP rowsI ({ self with chosen := at' }) now out =
          ok ((⟨back (some ⟨s.port, s.address, s.rx, q'⟩), t1, core.num.Usize.MAX, self.source4,
            self.source6, self.queues⟩ : Udp M P R), out2) := by
        unfold Udp.Insts.Fictionet_coreLayerLayerDatagramBlankBlankDatagramPortRefusalBlank.emit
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

end UdpLayerRfc
