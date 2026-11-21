import IpRustAdvise
import IpRustSizes
import IpRustEncode
import IpAddressView
import RoutesHost4

/-! # The next hop of a send

`send.Ip.next_hop` (`src/send.rs`) picks where a datagram goes and the route
cache entry the pick adds. Under `Rel` it is the spec's `NextHop`
(RFC 1122 3.3.1.1, 3.3.1.2, RFC 4861 5.2):

* `direct_spec`: the engine's test for a destination sent straight to the
  link is `IpSpec.direct`;
* `default_gateway_spec`: the engine's default is `Usable` (the first not
  judged failed, or the first when all have failed, RFC 1122 3.3.1.5), and
  there is none exactly when the family has no default;
* `next_hop_spec`: with a next hop, it and the route cache after are a
  `NextHop` choice, the added entry going at the end; with none, the
  destination is not `Routable`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section NextHop

variable {B : Type} (bytes : B → List U8)

/-! ## Multicast and direct destinations -/

theorem multicast4_spec (a : U32) : engine.multicast4 a = ok (IpSpec.multicast4 (a4 a)) := by
  obtain ⟨y, hy, hv⟩ := shr32 a 28#i32 (by decide) (by decide)
  have av : a.val < 2 ^ 32 := by scalar_tac
  unfold engine.multicast4
  simp only [hy, bind_ok, IpSpec.multicast4, byte0_a4]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [u_eq, hv, decide_eq_true_eq, beq_iff_eq]
  have : (28#i32).val.toNat = 28 := rfl
  rw [this]
  constructor <;> intro h <;> simp at h ⊢ <;> omega

theorem multicast6_spec (a : U128) : engine.multicast6 a = ok (IpSpec.multicast6 (a16 a)) := by
  obtain ⟨y120, h120, v120⟩ := shift120 a
  unfold engine.multicast6
  simp only [h120, bind_ok, IpSpec.multicast6, byte0_a16]
  congr 1
  rw [Bool.eq_iff_iff]
  simp [u_eq, v120]

/-- An address whose octets are as long as its family's is of that family. -/
theorem isV6_of_length (a : fictionet_core.net.header.Address) (v : Bool)
    (h : (addr a).length = if v then 16 else 4) : isV6 a = v := by
  cases a <;> cases v <;> simp_all [addr, isV6, length_a4, length_a16]

theorem limited4_a4 (d : U32) : IpSpec.limited4 (a4 d) = decide (d = core.num.U32.MAX) := by
  unfold IpSpec.limited4
  rw [← a4_max, a4_beq]
  by_cases e : d = core.num.U32.MAX
  · simp [e]
  · simp only [e, decide_false, beq_eq_false_iff_ne]
    exact Ne.symm e

/-- Reading the octets of a Rust IPv4 address recovers its bits. -/
theorem addr4_a4 (a : U32) : IpSpec.Interface.addr4 (a4 a) = a.bv := by
  exact IpSpec.AddressView.addr4_natBytes a.bv

/-- The link-local test of `rfc/ip` on two Rust addresses is the shared one. -/
theorem linkLocal4_a4 (a b : U32) :
    (FictionetSpec.Ip.Host.linkLocal4 (a4 a) || FictionetSpec.Ip.Host.linkLocal4 (a4 b)) =
      AddressesRoutes.MustSendDirect4 a.bv b.bv := by
  rw [← IpSpec.mustSendDirect4_addr4, addr4_a4, addr4_a4]

/-- The strict-route first hop may be connected or required to stay on the link. -/
theorem reachable4_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (src dst : U32) :
    send.Ip.reachable4 inst s src dst =
      ok (IpSpec.reachable4 (conf s.config Q S F H) (a4 src) (a4 dst)) := by
  unfold send.Ip.reachable4
  simp only [RoutesHost4.must_send_direct4_spec, connected4_spec s.config Q S F H,
    bind_ok, IpSpec.reachable4, linkLocal4_a4]

/-- The engine's direct test is the spec's, for a source and destination of
one family (every send's). -/
theorem direct_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (src dst : fictionet_core.net.header.Address) (fam : isV6 src = isV6 dst) :
    send.Ip.direct inst s src dst =
      ok (IpSpec.direct (conf s.config Q S F H) (isV6 dst) (addr src) (addr dst)) := by
  cases src <;> cases dst <;> simp only [isV6, Bool.false_eq_true, Bool.true_eq_false] at fam
  · rename_i x d
    unfold send.Ip.direct
    simp only [RoutesHost4.must_send_direct4_spec, multicast4_spec,
      connected4_spec s.config Q S F H, bind_ok, IpSpec.direct, isV6,
      Bool.false_eq_true, ↓reduceIte, IpSpec.direct4, addr, limited4_a4, linkLocal4_a4]
  · rename_i x d
    unfold send.Ip.direct
    simp only [multicast6_spec, on_link_to6_spec s.config Q S F H, bind_ok, IpSpec.direct, isV6,
      ↓reduceIte, IpSpec.direct6, addr]

/-! ## The default gateway -/

/-- The first default from position `i` not judged failed. -/
theorem working_gateway_loop_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (v : Bool)
    (nn : Usize) (hn : nn.val = (gatewayList s.config v).length) :
    ∀ k (i : Usize), (gatewayList s.config v).length - i.val = k →
      i.val ≤ (gatewayList s.config v).length →
      send.Ip.working_gateway_loop inst s.now s.storage s.ttl s.hop_limit s.ids s.error_credit
          s.error_send_credit s.received s.outputs s.transmitted s.icmp s.delivered s.delivered_chain
          s.serials s.charges s.next_serial s.handed s.parked s.slots s.slot_chain s.fragments s.recent s.id_stamps s.sent s.paths
          s.routes s.failed s.config v nn i =
        ok (((gatewayList s.config v).drop i.val).find?
          (fun a => !m.failedGateway (isV6 a) (addr a)))
  | k, i, hk, hi => by
    rw [send.Ip.working_gateway_loop]
    by_cases lt : i < nn
    · have lt' : i.val < (gatewayList s.config v).length := by
        have := (UScalar.lt_equiv _ _).mp lt; omega
      have drop : (gatewayList s.config v).drop i.val =
          (gatewayList s.config v)[i.val] :: (gatewayList s.config v).drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons lt']
      have fg := failed_gateway_spec bytes inst s m rel (gatewayList s.config v)[i.val]
      simp only [lt, ↓reduceIte, gateway_spec s.config v i lt', bind_ok]
      rw [fg, bind_ok, drop, List.find?_cons]
      by_cases hit : m.failedGateway (isV6 (gatewayList s.config v)[i.val])
          (addr (gatewayList s.config v)[i.val]) = true
      · obtain ⟨i2, hi2, hv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        simp at hv
        have rest := working_gateway_loop_spec inst s m rel v nn hn (k - 1) i2
          (by omega) (by omega)
        rw [hv] at rest
        rw [hit]
        simp only [↓reduceIte, Bool.not_true, hi2, bind_ok, rest]
      · have hf : m.failedGateway (isV6 (gatewayList s.config v)[i.val])
            (addr (gatewayList s.config v)[i.val]) = false := by simpa using hit
        rw [hf]
        simp
    · have ge : (gatewayList s.config v).length ≤ i.val := by
        have : ¬ nn.val > i.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [lt, ↓reduceIte, List.drop_eq_nil_of_le ge, List.find?_nil]
  termination_by k => k
  decreasing_by omega

/-- The engine's default gateway for a family: none exactly when the family
has no default, else a `Usable` one of that family. -/
theorem default_gateway_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (v : Bool) :
    ∃ o, send.Ip.default_gateway inst s v = ok o ∧
      (o = none ↔ IpSpec.gateways (conf s.config Q S F H) v = []) ∧
      ∀ g, o = some g → isV6 g = v ∧ IpSpec.Usable (conf s.config Q S F H) m v (addr g) := by
  have fam := gatewayList_family s.config v
  have gws := gatewayList_addr s.config Q S F H v
  obtain ⟨n, hn, hv⟩ := gateway_count_spec s.config v
  unfold send.Ip.default_gateway
  rw [hn, bind_ok]
  by_cases zero : n = 0#usize
  · have empty : gatewayList s.config v = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [← hv, zero]; rfl
    simp only [zero, ↓reduceIte]
    refine ⟨none, rfl, ?_, fun g h => by cases h⟩
    simp [← gws, empty]
  · have pos : 0 < (gatewayList s.config v).length := by
      have : n.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq (by simpa using h))
      omega
    have ne : IpSpec.gateways (conf s.config Q S F H) v ≠ [] := by
      rw [← gws, ne_eq, List.map_eq_nil_iff]
      intro e
      rw [e] at pos
      simp at pos
    simp only [zero, ↓reduceIte]
    unfold send.Ip.working_gateway
    rw [hn, bind_ok, working_gateway_loop_spec bytes inst s m rel v n hv _ 0#usize rfl
      (by simp)]
    simp only [show (0#usize).val = 0 from rfl, List.drop_zero]
    rcases hw : (gatewayList s.config v).find? (fun a => !m.failedGateway (isV6 a) (addr a))
      with _ | g
    · -- Every default has failed: the first is tried.
      have z : (0#usize).val < (gatewayList s.config v).length := pos
      refine ⟨some (gatewayList s.config v)[0], by simp [gateway_spec s.config v 0#usize z],
        by simp [ne], ?_⟩
      rintro g ⟨⟩
      have mem : (gatewayList s.config v)[0] ∈ gatewayList s.config v := List.getElem_mem _
      refine ⟨fam _ mem, by rw [← gws]; exact List.mem_map_of_mem mem, .inr ?_⟩
      intro g' mem'
      rw [← gws] at mem'
      obtain ⟨c, cmem, rfl⟩ := List.mem_map.mp mem'
      have := List.find?_eq_none.mp hw c cmem
      rw [fam c cmem] at this
      simpa using this
    · have hmem := List.mem_of_find?_eq_some hw
      have ok_ := List.find?_some hw
      refine ⟨some g, by simp, by simp [ne], ?_⟩
      rintro g' ⟨⟩
      refine ⟨fam g hmem, by rw [← gws]; exact List.mem_map_of_mem hmem, .inl ?_⟩
      rw [← fam g hmem]
      simpa using ok_

/-! ## The next hop -/

/-- The route cache's gateway for a destination is of the destination's
family (`Rel.routeFamily`). -/
theorem route_gateway_isV6 {Q S F H : Usize} {s : engine.Ip B Q S F H} {m : IpSpec.Machine}
    (rel : Rel bytes s m) (v : Bool) (d : List UInt8) (t : Nat) (g : fictionet_core.net.header.Address)
    (h : m.route v d t = some (addr g)) : isV6 g = v := by
  unfold IpSpec.Machine.route at h
  obtain ⟨r, hr, hg⟩ := Option.map_eq_some_iff.mp h
  have mem := List.mem_of_find?_eq_some hr
  have on := List.find?_some hr
  have len := rel.routeFamily r mem
  have rv : r.ipv6 = v := by
    simp only [IpSpec.Route.on, Bool.and_eq_true, beq_iff_eq] at on
    exact on.1.1
  rw [hg, rv] at len
  exact isV6_of_length g v len

/-- Under `Rel`, `next_hop` for a source and destination of one family: a
next hop and the added entry are a `NextHop` choice, with the entry (if any)
for the destination through a gateway of its family; none means the
destination is not `Routable`. -/
theorem next_hop_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (src dst : fictionet_core.net.header.Address) (t : U8) (fam : isV6 src = isV6 dst) :
    ∃ o, send.Ip.next_hop inst s src dst t = ok o ∧
      match o with
      | none => ¬ IpSpec.Routable (conf s.config Q S F H) m (isV6 dst) (addr src) (addr dst) t.val
      | some h =>
        IpSpec.NextHop (conf s.config Q S F H) m (isV6 dst) (addr src) (addr dst) t.val
          (addr h.next) (m.routes ++ (h.added.map route).toList) ∧
        isV6 h.next = isV6 dst ∧
        ∀ r, h.added = some r → r.destination = dst ∧ r.gateway = h.next := by
  unfold send.Ip.next_hop
  rw [direct_spec inst s src dst fam, bind_ok]
  by_cases dir : IpSpec.direct (conf s.config Q S F H) (isV6 dst) (addr src) (addr dst) = true
  · simp only [dir, ↓reduceIte]
    refine ⟨_, rfl, ?_, rfl, fun r h => by cases h⟩
    simpa using IpSpec.NextHop.direct dir
  · have dir' : IpSpec.direct (conf s.config Q S F H) (isV6 dst) (addr src) (addr dst) = false := by
      simpa using dir
    simp only [dir', Bool.false_eq_true, ↓reduceIte]
    obtain ⟨o, ho, hm⟩ := route_spec inst bytes s m rel dst t
    rw [ho, bind_ok]
    rcases o with _ | g
    · simp only [Option.map_none] at hm
      simp only [is_v6_spec, bind_ok]
      obtain ⟨og, hog, empty, usable⟩ := default_gateway_spec bytes inst s m rel (isV6 dst)
      rw [hog, bind_ok]
      rcases og with _ | g
      · refine ⟨none, rfl, ?_⟩
        rintro (d | r | gw)
        · exact dir d
        · exact r hm.symm
        · exact gw (empty.mp rfl)
      · obtain ⟨gv, use⟩ := usable g rfl
        simp only [route_tos_spec, bind_ok]
        refine ⟨_, rfl, ?_, gv, fun r h => ?_⟩
        · have nh := IpSpec.NextHop.default (s := m) (tos := t.val) (addr g) dir' hm.symm use
          convert nh using 2
          simp only [Option.map_some, Option.toList_some, route]
          congr 1
          simp only [IpSpec.routeTos]
          cases isV6 dst <;> simp
        · cases h; exact ⟨rfl, rfl⟩
    · simp only [Option.map_some] at hm
      refine ⟨_, rfl, ?_, route_gateway_isV6 bytes rel _ _ _ g hm.symm, fun r h => by cases h⟩
      simpa using IpSpec.NextHop.cached (addr g) dir' hm.symm

end NextHop

end IpRust

#print axioms IpRust.multicast4_spec
#print axioms IpRust.multicast6_spec
#print axioms IpRust.addr4_a4
#print axioms IpRust.reachable4_spec
#print axioms IpRust.direct_spec
#print axioms IpRust.working_gateway_loop_spec
#print axioms IpRust.default_gateway_spec
#print axioms IpRust.next_hop_spec
