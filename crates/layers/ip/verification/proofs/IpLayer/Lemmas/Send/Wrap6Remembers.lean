import IpLayer.Lemmas.Host.StaticRouteLifetime

/-! # The next hop that IP remembers when it writes an IPv6 header -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- What IP remembers after it writes a header from `source` to `destination`: what it did, or the next hop asked for now, until the
first of the routes ends. -/
inductive Remembers6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (source destination : U128) : U128 × U128 × Option U128 → U64 → Prop
  | kept : Remembers6 mem host source destination host.last6 host.last6_until
  | asked {hop : Option U128} {until_ : U64} (route : Host.next_hop6_v6 mem host source destination = ok hop)
      (ends : host.routes6_len ≠ 0#usize → ∃ table,
        mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok table ∧
        routes.earliest_expiry6 table host.routes6_len host.now = ok until_) :
      Remembers6 mem host source destination (source, destination, hop) until_

/-- **Writing an IPv6 header** changes what IP remembers of its next hop, and nothing else. -/
theorem wrap6_remembers {tos protocol hops : U8} {s d : Array U8 16#usize} {out out' : Slice U8} {written : Bool}
    (hop : ∃ hop, Host.next_hop6_v6 mem host (core.num.U128.from_be_bytes s) (core.num.U128.from_be_bytes d) = ok hop)
    (rows : ∃ table, mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok table)
    (write : fictionet_proto_ip.ipv6.write out
      { traffic_class := tos, flow_label := 0#u32, next_header := protocol, hop_limit := hops,
        source := core.num.U128.from_be_bytes s, destination := core.num.U128.from_be_bytes d } = ok (written, out')) :
    ∃ last until_, Remembers6 mem host (core.num.U128.from_be_bytes s) (core.num.U128.from_be_bytes d) last until_ ∧
      wrap6 mem host tos protocol hops s d out = ok ({ host with last6 := last, last6_until := until_ }, out') := by
  obtain ⟨hop, route⟩ := hop
  obtain ⟨table, rows⟩ := rows
  obtain ⟨until_, expires, ends⟩ : ∃ until_, (if host.routes6_len > 0#usize then do
        let table ← mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6
        routes.earliest_expiry6 table host.routes6_len host.now
      else ok host.last6_until) = ok until_ ∧ (host.routes6_len ≠ 0#usize → ∃ table,
        mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok table ∧
        routes.earliest_expiry6 table host.routes6_len host.now = ok until_) := by
    obtain ⟨ends, expires, -⟩ := IpLayerHost.earliest_expiry6_readback table host.routes6_len host.now
    split
    · exact ⟨ends, by rw [rows, Std.bind_ok, expires], fun _ => ⟨table, rows, expires⟩⟩
    · exact ⟨_, rfl, fun some_ => absurd some_ (by scalar_tac)⟩
  have asked := Remembers6.asked route ends
  have still := Remembers6.kept (mem := mem) (host := host) (source := core.num.U128.from_be_bytes s)
    (destination := core.num.U128.from_be_bytes d)
  unfold wrap6
  simp only [lift, Std.bind_ok, route, expires]
  generalize host.last6 = last at still ⊢
  obtain ⟨from_, to_, _⟩ := last
  by_cases other : (from_ != core.num.U128.from_be_bytes s) = true <;>
    by_cases away : (to_ != core.num.U128.from_be_bytes d) = true <;>
    by_cases some_ : (host.routes6_len != 0#usize) = true <;>
    by_cases due : host.now ≥ host.last6_until <;>
    simp only [other, away, some_, due, ↓reduceIte, Bool.false_eq_true, Std.bind_ok, Std.uncurry_apply_pair, write] <;>
    first | exact ⟨_, _, asked, rfl⟩ | exact ⟨_, _, still, rfl⟩

end IpEffect
