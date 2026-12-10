import Library
import CallTime
import FictionetLayerLink

/-! # `Link::wrap_resolved`, the one place proofs read it

`wrap_resolved` writes the Ethernet header of a frame to a destination
already resolved. On a bare IP medium it writes nothing and changes
nothing. On Ethernet, a frame to an IPv6 hop first goes through
`wrapping6` (Neighbor Discovery notes the packet sent to the neighbour,
RFC 4861 7.3.3); a frame to an IPv4 hop changes no link state. Then the
header is written (`write_header`): the destination, the link's address
and the type of the hop's family (`ether_type`).

`wrap_resolved_effect` states a run as `WrapResolvedRun`. It is the only
proof that unfolds `Link.wrap_resolved`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The effect relation of `wrap_resolved`. -/
inductive WrapResolvedRun (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (rq : fictionet_interface_packets.Frame U32) (dst : Std.Array U8 6#usize) (out : Slice U8) :
    Link M A N O N6 R6 D6 Ow OU × Slice U8 → Prop
  /-- A bare IP medium: nothing written, the link unchanged. -/
  | bare (ip : s.medium = .Ip) : WrapResolvedRun s now rq dst out (s, out)
  /-- An IPv4 hop on Ethernet: the header written, the link unchanged. -/
  | v4 {a : Std.Array U8 4#usize} {k : U16} {out' : Slice U8}
      (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V4 a)
      (kind : ether_type rq.next_hop = ok k)
      (write : write_header out dst s.address k = ok out') :
      WrapResolvedRun s now rq dst out (s, out')
  /-- An IPv6 hop on Ethernet: `wrapping6` at the call's time, then the
  header written. -/
  | v6 {a : Std.Array U8 16#usize} {s1 : Link M A N O N6 R6 D6 Ow OU} {k : U16} {out' : Slice U8}
      (eth : s.medium = .Ethernet) (hop : rq.next_hop = .V6 a)
      (wrapped : Link.wrapping6 mem s (Machines.callNow now) (core.num.U128.from_be_bytes a) out = ok s1)
      (kind : ether_type rq.next_hop = ok k)
      (write : write_header out dst s1.address k = ok out') :
      WrapResolvedRun s now rq dst out (s1, out')

/-- The body on a bare IP medium. -/
private theorem wrap_resolved_ip {s : Link M A N O N6 R6 D6 Ow OU} (ip : s.medium = .Ip) (now : U64)
    (rq : fictionet_interface_packets.Frame U32) (dst : Std.Array U8 6#usize) (out : Slice U8) :
    Link.wrap_resolved mem s now rq dst out = ok (s, out) := by
  cases s with
  | mk medium =>
    simp only at ip
    subst ip
    unfold Link.wrap_resolved
    simp only [Machines.call_time_eq, Std.bind_ok]
    rfl

/-- The body for an IPv4 hop on Ethernet. -/
private theorem wrap_resolved_eth4 {s : Link M A N O N6 R6 D6 Ow OU} (eth : s.medium = .Ethernet) (now : U64)
    {rq : fictionet_interface_packets.Frame U32} {a : Std.Array U8 4#usize} (hop : rq.next_hop = .V4 a)
    (dst : Std.Array U8 6#usize) (out : Slice U8) :
    Link.wrap_resolved mem s now rq dst out = (do
      let k ← ether_type rq.next_hop
      let out1 ← write_header out dst s.address k
      ok (s, out1)) := by
  cases s with
  | mk medium =>
    simp only at eth
    subst eth
    unfold Link.wrap_resolved
    simp only [Machines.call_time_eq, Std.bind_ok, hop]
    rfl

/-- The body for an IPv6 hop on Ethernet, as the translation nests it. -/
private theorem wrap_resolved_eth6_nested {s : Link M A N O N6 R6 D6 Ow OU} (eth : s.medium = .Ethernet)
    (now : U64) {rq : fictionet_interface_packets.Frame U32} {a : Std.Array U8 16#usize}
    (hop : rq.next_hop = .V6 a) (dst : Std.Array U8 6#usize) (out : Slice U8) :
    Link.wrap_resolved mem s now rq dst out = (do
      let (s1, hop') ← (do
        let s2 ← Link.wrapping6 mem s (Machines.callNow now) (core.num.U128.from_be_bytes a) out
        ok (s2, fictionet_core.addresses.Address.V6 a))
      let k ← ether_type hop'
      let out1 ← write_header out dst s1.address k
      ok (s1, out1)) := by
  cases s with
  | mk medium =>
    simp only at eth
    subst eth
    unfold Link.wrap_resolved
    simp only [Machines.call_time_eq, Std.bind_ok, hop, lift]
    rfl

/-- The body for an IPv6 hop on Ethernet. -/
private theorem wrap_resolved_eth6 {s : Link M A N O N6 R6 D6 Ow OU} (eth : s.medium = .Ethernet) (now : U64)
    {rq : fictionet_interface_packets.Frame U32} {a : Std.Array U8 16#usize} (hop : rq.next_hop = .V6 a)
    (dst : Std.Array U8 6#usize) (out : Slice U8) :
    Link.wrap_resolved mem s now rq dst out = (do
      let s1 ← Link.wrapping6 mem s (Machines.callNow now) (core.num.U128.from_be_bytes a) out
      let k ← ether_type (.V6 a)
      let out1 ← write_header out dst s1.address k
      ok (s1, out1)) := by
  rw [wrap_resolved_eth6_nested mem eth now hop]
  cases Link.wrapping6 mem s (Machines.callNow now) (core.num.U128.from_be_bytes a) out <;> simp

theorem wrap_resolved_to_run {s : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    {rq : fictionet_interface_packets.Frame U32} {dst : Std.Array U8 6#usize} {out : Slice U8}
    {r : Link M A N O N6 R6 D6 Ow OU × Slice U8}
    (h : Link.wrap_resolved mem s now rq dst out = ok r) :
    WrapResolvedRun mem s now rq dst out r := by
  cases med : s.medium with
  | Ip =>
    rw [wrap_resolved_ip mem med] at h
    cases Result.ok_injective h
    exact .bare med
  | Ethernet =>
    cases hop : rq.next_hop with
    | V4 a =>
      rw [wrap_resolved_eth4 mem med now hop] at h
      obtain ⟨k, kind, h⟩ := Library.bind_ok_inv h
      obtain ⟨out', write, h⟩ := Library.bind_ok_inv h
      cases Result.ok_injective h
      exact .v4 med hop kind write
    | V6 a =>
      rw [wrap_resolved_eth6 mem med now hop] at h
      obtain ⟨s1, wrapped, h⟩ := Library.bind_ok_inv h
      obtain ⟨k, kind, h⟩ := Library.bind_ok_inv h
      obtain ⟨out', write, h⟩ := Library.bind_ok_inv h
      cases Result.ok_injective h
      exact .v6 med hop wrapped (by rw [hop]; exact kind) write

theorem wrap_resolved_of_run {s : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    {rq : fictionet_interface_packets.Frame U32} {dst : Std.Array U8 6#usize} {out : Slice U8}
    {r : Link M A N O N6 R6 D6 Ow OU × Slice U8}
    (run : WrapResolvedRun mem s now rq dst out r) :
    Link.wrap_resolved mem s now rq dst out = ok r := by
  cases run with
  | bare ip => exact wrap_resolved_ip mem ip now rq dst out
  | v4 eth hop kind write =>
    rw [wrap_resolved_eth4 mem eth now hop, kind, Std.bind_ok, write, Std.bind_ok]
  | v6 eth hop wrapped kind write =>
    rw [hop] at kind
    rw [wrap_resolved_eth6 mem eth now hop, wrapped, Std.bind_ok, kind, Std.bind_ok, write, Std.bind_ok]

theorem wrap_resolved_effect (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (rq : fictionet_interface_packets.Frame U32) (dst : Std.Array U8 6#usize) (out : Slice U8)
    (r : Link M A N O N6 R6 D6 Ow OU × Slice U8) :
    Link.wrap_resolved mem s now rq dst out = ok r ↔ WrapResolvedRun mem s now rq dst out r :=
  ⟨wrap_resolved_to_run mem, wrap_resolved_of_run mem⟩

end LinkEffect
