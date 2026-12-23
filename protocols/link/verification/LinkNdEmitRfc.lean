import LinkNdFixed
import LinkWire.Constants

/-! # The octets `fixed::emit` writes, read as RFC 4861 reads them

`LinkNdFixed.emit_spec` says `ndp::fixed::emit` writes `wireOf checksum
header`. This file reads those octets with `LinkWireSpec`'s readers: the
type octet names the header's kind, Code is zero, the Checksum field holds
the checksum, every reserved field is zero (`Link.Nd.fixedReservedZero`),
and `Link.Nd.bodyOf` reads back the header's fields. -/

open Aeneas Aeneas.Std Result Wire
open fictionet_proto_link

namespace LinkNdEmitRfc

/-- The kind of a header, as `LinkWireSpec` names it. -/
def kindOf : ndp.Header → Link.Nd.Kind
  | .RouterSolicitation => .routerSolicitation
  | .RouterAdvertisement .. => .routerAdvertisement
  | .NeighborSolicitation .. => .neighborSolicitation
  | .NeighborAdvertisement .. => .neighborAdvertisement
  | .Redirect .. => .redirect

/-- An address read from its 16 octets. -/
abbrev addr (x : U128) : Link.Nd.Ip6 := Link.Nd.ip6At ((beBytes 16 x.val).map Link.ofWire) 0

/-- The body a header means. -/
def bodyOf : ndp.Header → Link.Nd.Body
  | .RouterSolicitation => .rs
  | .RouterAdvertisement hop managed other lifetime reachable retrans =>
    .ra (if hop.val = 0 then none else some hop.val) managed other lifetime.val
      (if reachable.val = 0 then none else some reachable.val)
      (if retrans.val = 0 then none else some retrans.val)
  | .NeighborSolicitation target => .ns (addr target)
  | .NeighborAdvertisement router solicited overrides target =>
    .na router solicited overrides (addr target)
  | .Redirect target destination => .redirect (addr target) (addr destination)

theorem wireLen_val (h : ndp.Header) : (LinkNdFixed.wireLen h).val = (kindOf h).fixedLen := by
  cases h <;> rfl

theorem byteAt_append_left (a c : List U8) (i : Nat) (h : i < a.length) :
    Link.byteAt ((a ++ c).map Link.ofWire) i = Link.byteAt (a.map Link.ofWire) i := by
  simp only [LinkWire.byteAt_map, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- The address in the 16 octets at `i`. -/
theorem ip6At_at (pre post : List U8) (x : U128) :
    Link.Nd.ip6At ((pre ++ beBytes 16 x.val ++ post).map Link.ofWire) pre.length = addr x := by
  apply Vector.ext
  intro j hj
  simp only [Link.Nd.ip6At, Vector.getElem_ofFn, List.map_append, List.getD_eq_getElem?_getD,
    List.append_assoc]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_map, Nat.add_sub_cancel_left, Nat.zero_add]
  rw [List.getElem?_append_left (by simp; omega)]

/-- The octets of a header, the checksum and the zero fields spelled out. -/
theorem wire_rs (c : Std.U16) :
    LinkNdFixed.wireOf c .RouterSolicitation =
      [133#u8, 0#u8] ++ beBytes 2 c.val ++ beBytes 4 0 := by
  simp [LinkNdFixed.wireOf, ndp.fixed.Solicitation.bytes, LinkWire.kind_router_solicitation_eq,
    LinkPz.to_be16, CodecMeaning.u32_to_be_bytes]

theorem wire_ra (c : Std.U16) (hop : U8) (managed other : Bool) (lifetime : U16)
    (reachable retrans : U32) :
    LinkNdFixed.wireOf c (.RouterAdvertisement hop managed other lifetime reachable retrans) =
      [134#u8, 0#u8] ++ beBytes 2 c.val ++ [hop, LinkNdFixed.raFlags managed other] ++
        beBytes 2 lifetime.val ++ beBytes 4 reachable.val ++ beBytes 4 retrans.val := by
  simp [LinkNdFixed.wireOf, ndp.fixed.Advertisement.bytes, ndp.kind.ROUTER_ADVERTISEMENT,
    LinkPz.to_be16, CodecMeaning.u32_to_be_bytes]

theorem wire_ns (c : Std.U16) (target : U128) :
    LinkNdFixed.wireOf c (.NeighborSolicitation target) =
      [135#u8, 0#u8] ++ beBytes 2 c.val ++ beBytes 4 0 ++ beBytes 16 target.val := by
  simp [LinkNdFixed.wireOf, ndp.fixed.Neighbor.bytes, LinkWire.kind_neighbor_solicitation_eq,
    LinkPz.to_be16, CodecMeaning.u32_to_be_bytes, CodecMeaning.u128_to_be_bytes]

theorem wire_na (c : Std.U16) (router solicited overrides : Bool) (target : U128) :
    LinkNdFixed.wireOf c (.NeighborAdvertisement router solicited overrides target) =
      [136#u8, 0#u8] ++ beBytes 2 c.val ++
        beBytes 4 (LinkNdFixed.naFlags router solicited overrides).val ++
        beBytes 16 target.val := by
  simp [LinkNdFixed.wireOf, ndp.fixed.Neighbor.bytes, ndp.kind.NEIGHBOR_ADVERTISEMENT,
    LinkPz.to_be16, CodecMeaning.u32_to_be_bytes, CodecMeaning.u128_to_be_bytes]

theorem wire_redirect (c : Std.U16) (target destination : U128) :
    LinkNdFixed.wireOf c (.Redirect target destination) =
      [137#u8, 0#u8] ++ beBytes 2 c.val ++ beBytes 4 0 ++ beBytes 16 target.val ++
        beBytes 16 destination.val := by
  simp [LinkNdFixed.wireOf, ndp.fixed.Redirect.bytes, LinkWire.kind_redirect_eq,
    LinkPz.to_be16, CodecMeaning.u32_to_be_bytes, CodecMeaning.u128_to_be_bytes]

/-- The octets `emit` writes, read by the spec: the kind, Code zero, the
checksum, reserved fields zero, and the header's body. -/
structure Reads (h : ndp.Header) (c : Std.U16) (b : Link.Bytes) : Prop where
  length : b.length = (kindOf h).fixedLen
  kind : Link.Nd.kindOf (Link.byteAt b 0) = some (kindOf h)
  code : Link.byteAt b 1 = 0
  checksum : Link.be16At b 2 = c.val
  reserved : Link.Nd.fixedReservedZero (kindOf h) b
  body : Link.Nd.bodyOf (kindOf h) b = bodyOf h

theorem raFlags_val (managed other : Bool) :
    (LinkNdFixed.raFlags managed other).val =
      (if managed then 128 else 0) + (if other then 64 else 0) := by
  cases managed <;> cases other <;> rfl

theorem naFlags_val (router solicited overrides : Bool) :
    (LinkNdFixed.naFlags router solicited overrides).val =
      (if router then 2147483648 else 0) + (if solicited then 1073741824 else 0) +
        (if overrides then 536870912 else 0) := by
  cases router <;> cases solicited <;> cases overrides <;> rfl

theorem be16_number (x : Nat) (h : x < 65536) : x / 256 % 256 * 256 + x % 256 = x := by
  omega

theorem be32_number (x : Nat) (h : x < 4294967296) :
    ((x / 16777216 % 256 * 256 + x / 65536 % 256) * 256 + x / 256 % 256) * 256 + x % 256 = x := by
  omega

/-- What the spec's readers see in an explicit list of octets. -/
macro "octets" : tactic => `(tactic| simp only [List.map_append, List.map_cons, List.map_nil,
  List.cons_append, List.nil_append, List.append_assoc, beBytes, Link.byteAt, Link.be16At,
  Link.be32At, List.getD_cons_zero, List.getD_cons_succ, LinkWire.ofWire_nat, byte_val,
  Nat.reducePow, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.div_one])

theorem reads_rs (c : Std.U16) :
    Reads .RouterSolicitation c ((LinkNdFixed.wireOf c .RouterSolicitation).map Link.ofWire) := by
  rw [wire_rs]
  have hc : c.val < 65536 := by scalar_tac
  refine ⟨by simp [kindOf, beBytes, Link.Nd.Kind.fixedLen], ?_, ?_, ?_, ?_, rfl⟩
  · octets; rfl
  · octets; rfl
  · octets; exact be16_number _ hc
  · intro i h4 h8
    interval_cases i <;> octets

theorem reads_ra (c : Std.U16) (hop : U8) (managed other : Bool) (lifetime : U16)
    (reachable retrans : U32) :
    Reads (.RouterAdvertisement hop managed other lifetime reachable retrans) c
      ((LinkNdFixed.wireOf c
        (.RouterAdvertisement hop managed other lifetime reachable retrans)).map Link.ofWire) := by
  rw [wire_ra]
  have hc : c.val < 65536 := by scalar_tac
  have hl : lifetime.val < 65536 := by scalar_tac
  have hr : reachable.val < 4294967296 := by scalar_tac
  have ht : retrans.val < 4294967296 := by scalar_tac
  have hf := raFlags_val managed other
  refine ⟨by simp [kindOf, beBytes, Link.Nd.Kind.fixedLen], ?_, ?_, ?_, ?_, ?_⟩
  · octets; rfl
  · octets; rfl
  · octets; exact be16_number _ hc
  · show Link.byteAt _ 5 % 64 = 0
    octets
    rw [hf]
    cases managed <;> cases other <;> rfl
  · simp only [Link.Nd.bodyOf, kindOf, bodyOf]
    octets
    rw [hf, be16_number _ hl, be32_number _ hr, be32_number _ ht]
    cases managed <;> cases other <;> rfl

theorem reads_ns (c : Std.U16) (target : U128) :
    Reads (.NeighborSolicitation target) c
      ((LinkNdFixed.wireOf c (.NeighborSolicitation target)).map Link.ofWire) := by
  rw [wire_ns]
  have hc : c.val < 65536 := by scalar_tac
  have ht : Link.Nd.ip6At (([135#u8, 0#u8] ++ beBytes 2 c.val ++ beBytes 4 0 ++
      beBytes 16 target.val).map Link.ofWire) 8 = addr target := by
    simpa using ip6At_at ([135#u8, 0#u8] ++ beBytes 2 c.val ++ beBytes 4 0) [] target
  refine ⟨by simp [kindOf, beBytes, Link.Nd.Kind.fixedLen], ?_, ?_, ?_, ?_, ?_⟩
  · octets; rfl
  · octets; rfl
  · octets; exact be16_number _ hc
  · intro i h4 h8
    interval_cases i <;> octets
  · simp only [Link.Nd.bodyOf, kindOf, bodyOf, ht]

theorem reads_na (c : Std.U16) (router solicited overrides : Bool) (target : U128) :
    Reads (.NeighborAdvertisement router solicited overrides target) c
      ((LinkNdFixed.wireOf c
        (.NeighborAdvertisement router solicited overrides target)).map Link.ofWire) := by
  rw [wire_na]
  have hc : c.val < 65536 := by scalar_tac
  have hf := naFlags_val router solicited overrides
  have ht : Link.Nd.ip6At (([136#u8, 0#u8] ++ beBytes 2 c.val ++
      beBytes 4 (LinkNdFixed.naFlags router solicited overrides).val ++
      beBytes 16 target.val).map Link.ofWire) 8 = addr target := by
    simpa using ip6At_at ([136#u8, 0#u8] ++ beBytes 2 c.val ++
      beBytes 4 (LinkNdFixed.naFlags router solicited overrides).val) [] target
  refine ⟨by simp [kindOf, beBytes, Link.Nd.Kind.fixedLen], ?_, ?_, ?_, ?_, ?_⟩
  · octets; rfl
  · octets; rfl
  · octets; exact be16_number _ hc
  · refine ⟨?_, ?_⟩
    · octets
      rw [hf]
      cases router <;> cases solicited <;> cases overrides <;> rfl
    · intro i h5 h8
      interval_cases i <;>
        (octets; rw [hf]; cases router <;> cases solicited <;> cases overrides <;> rfl)
  · simp only [Link.Nd.bodyOf, kindOf, bodyOf, ht]
    octets
    rw [hf]
    cases router <;> cases solicited <;> cases overrides <;> rfl

theorem reads_redirect (c : Std.U16) (target destination : U128) :
    Reads (.Redirect target destination) c
      ((LinkNdFixed.wireOf c (.Redirect target destination)).map Link.ofWire) := by
  rw [wire_redirect]
  have hc : c.val < 65536 := by scalar_tac
  have ht : Link.Nd.ip6At (([137#u8, 0#u8] ++ beBytes 2 c.val ++ beBytes 4 0 ++
      beBytes 16 target.val ++ beBytes 16 destination.val).map Link.ofWire) 8 = addr target := by
    simpa using ip6At_at ([137#u8, 0#u8] ++ beBytes 2 c.val ++ beBytes 4 0)
      (beBytes 16 destination.val) target
  have hd : Link.Nd.ip6At (([137#u8, 0#u8] ++ beBytes 2 c.val ++ beBytes 4 0 ++
      beBytes 16 target.val ++ beBytes 16 destination.val).map Link.ofWire) 24 =
        addr destination := by
    simpa using ip6At_at ([137#u8, 0#u8] ++ beBytes 2 c.val ++ beBytes 4 0 ++
      beBytes 16 target.val) [] destination
  refine ⟨by simp [kindOf, beBytes, Link.Nd.Kind.fixedLen], ?_, ?_, ?_, ?_, ?_⟩
  · octets; rfl
  · octets; rfl
  · octets; exact be16_number _ hc
  · intro i h4 h8
    interval_cases i <;> octets
  · simp only [Link.Nd.bodyOf, kindOf, bodyOf, ht, hd]

theorem reads (h : ndp.Header) (c : Std.U16) :
    Reads h c ((LinkNdFixed.wireOf c h).map Link.ofWire) := by
  cases h with
  | RouterSolicitation => exact reads_rs c
  | RouterAdvertisement => exact reads_ra c ..
  | NeighborSolicitation => exact reads_ns c ..
  | NeighborAdvertisement => exact reads_na c ..
  | Redirect => exact reads_redirect c ..

/-- `emit` into a room that holds the header writes the header's octets,
which read as `Reads` says, and keeps the rest of the room. -/
theorem emit_reads (header : ndp.Header) (c : Std.U16) (room : Slice U8)
    (hroom : (kindOf header).fixedLen ≤ room.val.length) :
    ∃ (n : Usize) (room' : Slice U8), ndp.fixed.emit header c room = ok (.Ok n, room') ∧
      n.val = (kindOf header).fixedLen ∧ room'.val.drop n.val = room.val.drop n.val ∧
      Reads header c ((room'.val.take n.val).map Link.ofWire) := by
  obtain ⟨room', he, hr⟩ := LinkNdFixed.emit_spec header c room
  have hlen : ¬ room.length < (LinkNdFixed.wireLen header).val := by
    rw [wireLen_val]
    simpa [Slice.length] using hroom
  simp only [hlen, ↓reduceIte] at he hr
  have hw := LinkNdFixed.wireOf_length c header
  refine ⟨_, room', he, wireLen_val header, ?_, ?_⟩
  · rw [hr, ← hw, List.drop_left]
  · rw [hr, ← hw, List.take_left]
    exact reads header c

end LinkNdEmitRfc
