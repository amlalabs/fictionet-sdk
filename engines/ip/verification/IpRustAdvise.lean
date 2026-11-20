import IpRustRoutes
import IpRustProbe
import IpReroute

/-! # The lookups of a gateway failure

`advise` and `link_failure` (`src/engine.rs`) call `gateway_failed`, which
reads before it writes: whether a gateway is marked failed
(`failed_gateway`), how many marks it has (`marks`), and the gateway a
route through the failed one moves to (`replacement`, through
`other_gateway` and `others_failed`). Under `Rel` these are the spec's
`Machine.failedGateway`, the storage of the old marks `failedOver_cost`
subtracts, and a gateway `Rerouted` allows: one other than `g` that is
`Usable` once `g` is marked, which exists exactly when another default is
known (RFC 1122 3.3.1.4, 3.3.1.5): `replacement_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

namespace IpRust

section Advise

variable {B : Type} (bytes : B → List U8)

/-! ## The default gateways of a family -/

/-- The configured default gateways of a family, as addresses. -/
def gatewayList (c : config.Config) (v : Bool) : List fictionet_core.net.header.Address :=
  if v then (listed c.gateways6).map .V6 else (listed c.gateways4).map .V4

theorem gatewayList_addr (c : config.Config) (Q S F H : Usize) (v : Bool) :
    (gatewayList c v).map addr = IpSpec.gateways (conf c Q S F H) v := by
  cases v <;> simp [gatewayList, IpSpec.gateways, conf, addr, Function.comp_def]

theorem gatewayList_family (c : config.Config) (v : Bool) :
    ∀ a ∈ gatewayList c v, isV6 a = v := by
  cases v <;> simp [gatewayList, isV6]

theorem gateway_count_spec (c : config.Config) (v : Bool) :
    ∃ n : Usize, engine.Config.gateway_count c v = ok n ∧ n.val = (gatewayList c v).length := by
  cases v
  · obtain ⟨n, hn, hv⟩ := count_spec core.marker.CopyU32 c.gateways4
    refine ⟨n, by simp [engine.Config.gateway_count, hn], ?_⟩
    have hl := items_length c.gateways4
    simp only [gatewayList, Bool.false_eq_true, ↓reduceIte, List.length_map, listed_eq,
      List.length_take, hv]
    omega
  · obtain ⟨n, hn, hv⟩ := count_spec core.marker.CopyU128 c.gateways6
    refine ⟨n, by simp [engine.Config.gateway_count, hn], ?_⟩
    have hl := items_length c.gateways6
    simp only [gatewayList, ↓reduceIte, List.length_map, listed_eq, List.length_take, hv]
    omega

theorem gateway_spec (c : config.Config) (v : Bool) (i : Usize)
    (h : i.val < (gatewayList c v).length) :
    engine.Config.gateway c v i = ok ((gatewayList c v)[i.val]) := by
  cases v
  · have hl := items_length c.gateways4
    simp only [gatewayList, Bool.false_eq_true, ↓reduceIte, List.length_map, listed_eq,
      List.length_take] at h
    obtain ⟨x, hx, hxv⟩ := index_ok c.gateways4.items i (by simp; omega)
    simp only [engine.Config.gateway, Bool.false_eq_true, ↓reduceIte, hx, bind_ok]
    simp only [gatewayList, Bool.false_eq_true, ↓reduceIte, listed_eq, List.getElem_map,
      List.getElem_take, ok.injEq, fictionet_core.net.header.Address.V4.injEq]
    exact (List.getElem?_eq_some_iff.mp hxv).2.symm
  · have hl := items_length c.gateways6
    simp only [gatewayList, ↓reduceIte, List.length_map, listed_eq, List.length_take] at h
    obtain ⟨x, hx, hxv⟩ := index_ok c.gateways6.items i (by simp; omega)
    simp only [engine.Config.gateway, ↓reduceIte, hx, bind_ok]
    simp only [gatewayList, ↓reduceIte, listed_eq, List.getElem_map, List.getElem_take, ok.injEq,
      fictionet_core.net.header.Address.V6.injEq]
    exact (List.getElem?_eq_some_iff.mp hxv).2.symm

/-! ## Failed marks -/

/-- The engine's address equality (`same_spec`, `same_eq`). -/
def sameAs (g a : fictionet_core.net.header.Address) : Bool := isV6 a == isV6 g && addr a == addr g

theorem sameAs_iff (g a : fictionet_core.net.header.Address) : sameAs g a = true ↔ a = g := by
  constructor
  · intro h
    simp only [sameAs, Bool.and_eq_true, beq_iff_eq] at h
    cases a <;> cases g <;> simp_all [isV6, addr]
    · exact a4_inj h
    · exact a16_inj h
  · rintro rfl
    simp [sameAs]

theorem failed_gateway_loop_spec {Q S F H : Usize} (s : engine.Ip B Q S F H)
    {xs : List fictionet_core.net.header.Address} (h : RowsHolds s.failed xs) (g : fictionet_core.net.header.Address) :
    ∀ n (i : Usize), xs.length - i.val = n → i.val ≤ xs.length →
      engine.Ip.failed_gateway_loop s g i = ok ((xs.drop i.val).any (sameAs g))
  | n, i, hn, hi => by
    rw [engine.Ip.failed_gateway_loop]
    have hl := h.1
    by_cases lt : i < s.failed.len
    · have lt' : i.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      have get := rows_get_spec h i
      rw [List.getElem?_eq_getElem lt'] at get
      have drop : xs.drop i.val = xs[i.val] :: xs.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons lt']
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, get, same_spec, drop,
        List.any_cons]
      by_cases hit : sameAs g xs[i.val] = true
      · have hit' : (isV6 xs[i.val] == isV6 g && addr xs[i.val] == addr g) = true := hit
        simp [hit', hit]
      · have hit' : (isV6 xs[i.val] == isV6 g && addr xs[i.val] == addr g) = false := by
          simpa [sameAs] using hit
        have hf : sameAs g xs[i.val] = false := by simpa using hit
        obtain ⟨i2, hi2, hv⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        simp at hv
        have rest := failed_gateway_loop_spec s h g (n - 1) i2 (by omega) (by omega)
        rw [hv] at rest
        simp only [hit', Bool.false_eq_true, ↓reduceIte, hi2, bind_ok, rest, hf, Bool.false_or]
    · have ge : xs.length ≤ i.val := by
        have : ¬ s.failed.len.val > i.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, List.drop_eq_nil_of_le ge,
        List.any_nil]
  termination_by n => n
  decreasing_by omega

/-- Under `Rel`, `failed_gateway` is the spec's `failedGateway` for the
gateway's own family. -/
theorem failed_gateway_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (g : fictionet_core.net.header.Address) :
    engine.Ip.failed_gateway inst s g = ok (m.failedGateway (isV6 g) (addr g)) := by
  obtain ⟨xs, h, hm⟩ := rel.failed
  rw [engine.Ip.failed_gateway, failed_gateway_loop_spec s h g _ 0#usize rfl (by simp)]
  have z : (0#usize).val = 0 := by simp
  simp only [IpSpec.Machine.failedGateway, hm, z, List.drop_zero]
  congr 1
  rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨a, mem, hit⟩
    rw [(sameAs_iff g a).mp hit] at mem
    exact ⟨g, mem, rfl⟩
  · rintro ⟨a, mem, e⟩
    refine ⟨a, mem, ?_⟩
    simp only [Prod.mk.injEq] at e
    simp [sameAs, e.1, e.2]

theorem marks_loop_spec {Q S F H : Usize} (s : engine.Ip B Q S F H)
    {xs : List fictionet_core.net.header.Address} (h : RowsHolds s.failed xs) (g : fictionet_core.net.header.Address) :
    ∀ k (n i : Usize), xs.length - i.val = k → i.val ≤ xs.length →
      n.val + ((xs.drop i.val).filter (sameAs g)).length ≤ xs.length →
      ∃ c, engine.Ip.marks_loop s g n i = ok c ∧
        c.val = n.val + ((xs.drop i.val).filter (sameAs g)).length
  | k, n, i, hk, hi, hb => by
    rw [engine.Ip.marks_loop]
    have hl := h.1
    have bound := h.2.1
    by_cases lt : i < s.failed.len
    · have lt' : i.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      have get := rows_get_spec h i
      rw [List.getElem?_eq_getElem lt'] at get
      have drop : xs.drop i.val = xs[i.val] :: xs.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons lt']
      rw [drop] at hb ⊢
      obtain ⟨i2, hi2, hv⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      simp at hv
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, get, same_spec]
      by_cases hit : sameAs g xs[i.val] = true
      · have hit' : (isV6 xs[i.val] == isV6 g && addr xs[i.val] == addr g) = true := hit
        simp only [List.filter_cons, hit, ↓reduceIte, List.length_cons] at hb ⊢
        obtain ⟨n1, hn1, hv1⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := n) (y := 1#usize)
          (by scalar_tac))
        simp at hv1
        obtain ⟨c, hc, cv⟩ := marks_loop_spec s h g (k - 1) n1 i2 (by omega) (by omega)
          (by rw [hv, hv1]; omega)
        refine ⟨c, ?_, by rw [cv, hv, hv1]; omega⟩
        simp only [hit', ↓reduceIte, hn1, bind_ok, hi2, hc]
      · have hit' : (isV6 xs[i.val] == isV6 g && addr xs[i.val] == addr g) = false := by
          simpa [sameAs] using hit
        simp only [List.filter_cons, hit, Bool.false_eq_true, ↓reduceIte] at hb ⊢
        obtain ⟨c, hc, cv⟩ := marks_loop_spec s h g (k - 1) n i2 (by omega) (by omega)
          (by rw [hv]; omega)
        refine ⟨c, ?_, by rw [cv, hv]⟩
        simp only [hit', Bool.false_eq_true, ↓reduceIte, bind_ok, hi2, hc]
    · have ge : xs.length ≤ i.val := by
        have : ¬ s.failed.len.val > i.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, List.drop_eq_nil_of_le ge,
        List.filter_nil, List.length_nil, Nat.add_zero]
      exact ⟨n, rfl, rfl⟩
  termination_by k => k
  decreasing_by all_goals omega

/-- Under `Rel` a gateway has at most one failed mark, and `marks` counts
it: 0 or 1, as the spec's failed list holds `g`'s pair or not. -/
theorem marks_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (g : fictionet_core.net.header.Address) :
    ∃ c, engine.Ip.marks inst s g = ok c ∧
      c.val = (m.failed.filter (· == (isV6 g, addr g))).length ∧ c.val ≤ 1 := by
  obtain ⟨xs, h, hm⟩ := rel.failed
  have z : (0#usize).val = 0 := by simp
  have nd := rel.oneFailed
  have count : ((xs.drop 0).filter (sameAs g)).length =
      (m.failed.filter (· == (isV6 g, addr g))).length := by
    rw [hm, List.drop_zero, List.filter_map, List.length_map]
    congr 2
  obtain ⟨c, hc, cv⟩ := marks_loop_spec s h g _ 0#usize 0#usize rfl (by simp)
    (by simp only [z, Nat.zero_add, List.drop_zero]
        exact (List.length_filter_le _ _).trans (le_refl _))
  refine ⟨c, hc, by rw [cv]; simpa using count, ?_⟩
  rw [cv]
  simp only [z, Nat.zero_add]
  rw [count]
  have nd' : (m.failed.filter (· == (isV6 g, addr g))).Nodup := nd.filter _
  have all : ∀ x ∈ m.failed.filter (· == (isV6 g, addr g)), x = (isV6 g, addr g) := by
    intro x hx
    simpa using (List.mem_filter.mp hx).2
  rcases hf : m.failed.filter (· == (isV6 g, addr g)) with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp
  · simp
  · rw [hf] at nd' all
    have ea := all a (by simp)
    have eb := all b (by simp)
    simp [ea, eb] at nd'

/-! ## The replacement gateway -/

/-- The test `other_gateway` makes of a default `c`: not `g`, and, when only
working gateways are wanted, not judged failed. -/
def otherOk (m : IpSpec.Machine) (g : fictionet_core.net.header.Address) (working : Bool) (c : fictionet_core.net.header.Address) :
    Bool :=
  !sameAs g c && (!working || !m.failedGateway (isV6 c) (addr c))

/-- The test `others_failed` makes of a default `c`: it is `g` or judged
failed. -/
def otherDown (m : IpSpec.Machine) (g : fictionet_core.net.header.Address) (c : fictionet_core.net.header.Address) : Bool :=
  sameAs g c || m.failedGateway (isV6 c) (addr c)

theorem other_gateway_loop_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (v : Bool)
    (g : fictionet_core.net.header.Address) (working : Bool) (nn : Usize)
    (hn : nn.val = (gatewayList s.config v).length) :
    ∀ k (i : Usize), (gatewayList s.config v).length - i.val = k →
      i.val ≤ (gatewayList s.config v).length →
      engine.Ip.other_gateway_loop inst s.now s.storage s.ttl s.hop_limit s.ids s.error_credit
          s.error_send_credit s.received s.outputs s.transmitted s.icmp s.delivered s.delivered_chain
          s.serials s.charges s.next_serial s.handed s.parked s.slots s.slot_chain s.fragments s.recent s.id_stamps s.sent s.paths
          s.routes s.failed s.config v g working nn i =
        ok (((gatewayList s.config v).drop i.val).find? (otherOk m g working))
  | k, i, hk, hi => by
    rw [engine.Ip.other_gateway_loop]
    by_cases lt : i < nn
    · have lt' : i.val < (gatewayList s.config v).length := by
        have := (UScalar.lt_equiv _ _).mp lt; omega
      have drop : (gatewayList s.config v).drop i.val =
          (gatewayList s.config v)[i.val] :: (gatewayList s.config v).drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons lt']
      have fg := failed_gateway_spec bytes inst s m rel (gatewayList s.config v)[i.val]
      simp only [lt, ↓reduceIte, gateway_spec s.config v i lt', bind_ok, same_spec]
      rw [fg, bind_ok, drop, List.find?_cons]
      by_cases hit : otherOk m g working (gatewayList s.config v)[i.val] = true
      · rw [ite_yes (by simpa [otherOk, sameAs] using hit), hit]
      · have hf : otherOk m g working (gatewayList s.config v)[i.val] = false := by simpa using hit
        obtain ⟨i2, hi2, hv⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        simp at hv
        have rest := other_gateway_loop_spec inst s m rel v g working nn hn (k - 1) i2
          (by omega) (by omega)
        rw [hv] at rest
        rw [ite_no (by simpa [otherOk, sameAs] using hf), hf, hi2, bind_ok, rest]
    · have ge : (gatewayList s.config v).length ≤ i.val := by
        have : ¬ nn.val > i.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [lt, ↓reduceIte, List.drop_eq_nil_of_le ge, List.find?_nil]
  termination_by k => k
  decreasing_by omega

theorem other_gateway_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (v : Bool)
    (g : fictionet_core.net.header.Address) (working : Bool) :
    engine.Ip.other_gateway inst s v g working =
      ok ((gatewayList s.config v).find? (otherOk m g working)) := by
  obtain ⟨n, hn, hv⟩ := gateway_count_spec s.config v
  unfold engine.Ip.other_gateway
  rw [hn, bind_ok, other_gateway_loop_spec bytes inst s m rel v g working n hv _ 0#usize rfl
    (by simp)]
  simp

theorem others_failed_loop_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (v : Bool)
    (g : fictionet_core.net.header.Address) (nn : Usize) (hn : nn.val = (gatewayList s.config v).length) :
    ∀ k (i : Usize), (gatewayList s.config v).length - i.val = k →
      i.val ≤ (gatewayList s.config v).length →
      engine.Ip.others_failed_loop inst s.now s.storage s.ttl s.hop_limit s.ids s.error_credit
          s.error_send_credit s.received s.outputs s.transmitted s.icmp s.delivered s.delivered_chain
          s.serials s.charges s.next_serial s.handed s.parked s.slots s.slot_chain s.fragments s.recent s.id_stamps s.sent s.paths
          s.routes s.failed s.config v g nn i =
        ok (((gatewayList s.config v).drop i.val).all (otherDown m g))
  | k, i, hk, hi => by
    rw [engine.Ip.others_failed_loop]
    by_cases lt : i < nn
    · have lt' : i.val < (gatewayList s.config v).length := by
        have := (UScalar.lt_equiv _ _).mp lt; omega
      have drop : (gatewayList s.config v).drop i.val =
          (gatewayList s.config v)[i.val] :: (gatewayList s.config v).drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons lt']
      have fg := failed_gateway_spec bytes inst s m rel (gatewayList s.config v)[i.val]
      simp only [lt, ↓reduceIte, gateway_spec s.config v i lt', bind_ok, same_spec]
      rw [fg, bind_ok, drop, List.all_cons]
      by_cases hit : otherDown m g (gatewayList s.config v)[i.val] = true
      · obtain ⟨i2, hi2, hv⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        simp at hv
        have rest := others_failed_loop_spec inst s m rel v g nn hn (k - 1) i2
          (by omega) (by omega)
        rw [hv] at rest
        rw [ite_no (by
            revert hit; simp only [otherDown, sameAs]
            cases (isV6 (gatewayList s.config v)[i.val] == isV6 g) <;>
              cases (addr (gatewayList s.config v)[i.val] == addr g) <;>
              cases m.failedGateway (isV6 (gatewayList s.config v)[i.val])
                (addr (gatewayList s.config v)[i.val]) <;> simp),
          hit, hi2, bind_ok, rest, Bool.true_and]
      · have hf : otherDown m g (gatewayList s.config v)[i.val] = false := by simpa using hit
        rw [ite_yes (by
            revert hf; simp only [otherDown, sameAs]
            cases (isV6 (gatewayList s.config v)[i.val] == isV6 g) <;>
              cases (addr (gatewayList s.config v)[i.val] == addr g) <;>
              cases m.failedGateway (isV6 (gatewayList s.config v)[i.val])
                (addr (gatewayList s.config v)[i.val]) <;> simp),
          hf, Bool.false_and]
    · have ge : (gatewayList s.config v).length ≤ i.val := by
        have : ¬ nn.val > i.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [lt, ↓reduceIte, List.drop_eq_nil_of_le ge, List.all_nil]
  termination_by k => k
  decreasing_by omega

theorem others_failed_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (v : Bool)
    (g : fictionet_core.net.header.Address) :
    engine.Ip.others_failed inst s v g = ok ((gatewayList s.config v).all (otherDown m g)) := by
  obtain ⟨n, hn, hv⟩ := gateway_count_spec s.config v
  unfold engine.Ip.others_failed
  rw [hn, bind_ok, others_failed_loop_spec bytes inst s m rel v g n hv _ 0#usize rfl (by simp)]
  simp


/-- A default of `g`'s family is `g` (by `same`) exactly when its octets are. -/
theorem sameAs_family {c g : fictionet_core.net.header.Address} (hc : isV6 c = isV6 g) :
    sameAs g c = true ↔ addr c = addr g := by
  simp [sameAs, hc]

/-- A default of `g`'s family is not `g` (by `same`) exactly when its octets
differ. -/
theorem sameAs_false {c g : fictionet_core.net.header.Address} (hc : isV6 c = isV6 g) :
    sameAs g c = false ↔ addr c ≠ addr g := by
  simp [sameAs, hc]

/-- The marked state's failed test, for `g`'s family. -/
theorem markFailed_failedGateway (m : IpSpec.Machine) (v : Bool) (g a : List UInt8) :
    (m.markFailed v g).failedGateway v a = (a == g || m.failedGateway v a) := by
  simp only [IpSpec.Machine.failedGateway, IpSpec.Machine.markFailed]
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, List.mem_append, List.mem_filter, List.mem_singleton,
    Prod.mk.injEq, true_and, Bool.or_eq_true, beq_iff_eq]
  by_cases e : a = g
  · simp [e]
  · simp [e]

/-- Under `Rel`, `replacement` picks a gateway `Rerouted` allows: another
default of `g`'s family, `Usable` once `g` is marked failed; and it picks
one exactly when another default is known (RFC 1122 3.3.1.5). -/
theorem replacement_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (g : fictionet_core.net.header.Address) :
    ∃ o, engine.Ip.replacement inst s (isV6 g) g = ok o ∧
      (o.isSome ↔ ∃ g' ∈ IpSpec.gateways (conf s.config Q S F H) (isV6 g), g' ≠ addr g) ∧
      ∀ n, o = some n → addr n ≠ addr g ∧
        IpSpec.Usable (conf s.config Q S F H) (m.markFailed (isV6 g) (addr g)) (isV6 g)
          (addr n) ∧ isV6 n = isV6 g := by
  have fam := gatewayList_family s.config (isV6 g)
  have gws := gatewayList_addr s.config Q S F H (isV6 g)
  -- The defaults other than `g`, as the spec's addresses.
  have others : (∃ g' ∈ IpSpec.gateways (conf s.config Q S F H) (isV6 g), g' ≠ addr g) ↔
      ∃ c ∈ gatewayList s.config (isV6 g), sameAs g c = false := by
    rw [← gws]
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨c, mem, rfl⟩, ne⟩
      exact ⟨c, mem, (sameAs_false (fam c mem)).mpr ne⟩
    · rintro ⟨c, mem, ne⟩
      exact ⟨addr c, ⟨c, mem, rfl⟩, (sameAs_false (fam c mem)).mp ne⟩
  -- A default other than `g` is a gateway `Rerouted` allows when it is not
  -- judged failed, or when every default other than `g` is.
  have usable : ∀ c ∈ gatewayList s.config (isV6 g), sameAs g c = false →
      (m.failedGateway (isV6 g) (addr c) = false ∨
        (gatewayList s.config (isV6 g)).all (otherDown m g) = true) →
      addr c ≠ addr g ∧
        IpSpec.Usable (conf s.config Q S F H) (m.markFailed (isV6 g) (addr g)) (isV6 g)
          (addr c) ∧ isV6 c = isV6 g := by
    intro c mem ne either
    have ne' : addr c ≠ addr g := (sameAs_false (fam c mem)).mp ne
    refine ⟨ne', ⟨by rw [← gws]; exact List.mem_map_of_mem mem, ?_⟩, fam c mem⟩
    rcases either with ok_ | all
    · left
      rw [markFailed_failedGateway]
      simp [ne', ok_]
    · right
      intro g' mem'
      rw [← gws] at mem'
      obtain ⟨c', cmem, rfl⟩ := List.mem_map.mp mem'
      rw [markFailed_failedGateway]
      have d := List.all_eq_true.mp all c' cmem
      simp only [otherDown, Bool.or_eq_true] at d
      rcases d with same | down
      · simp [(sameAs_family (fam c' cmem)).mp same]
      · rw [fam c' cmem] at down
        simp [down]
  unfold engine.Ip.replacement
  rw [other_gateway_spec bytes inst s m rel, bind_ok]
  rcases hw : (gatewayList s.config (isV6 g)).find? (otherOk m g true) with _ | c
  · -- No working default other than `g`: every other one has failed.
    have all : (gatewayList s.config (isV6 g)).all (otherDown m g) = true := by
      rw [List.all_eq_true]
      intro c mem
      have none_ := List.find?_eq_none.mp hw c mem
      revert none_
      simp only [otherOk, otherDown]
      cases sameAs g c <;> cases m.failedGateway (isV6 c) (addr c) <;> simp
    simp only [others_failed_spec bytes inst s m rel, bind_ok, all, ↓reduceIte,
      other_gateway_spec bytes inst s m rel]
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [others, Option.isSome_iff_exists]
      constructor
      · rintro ⟨c, hc⟩
        have hmem := List.mem_of_find?_eq_some hc
        have ok_ := List.find?_some hc
        exact ⟨c, hmem, by simpa [otherOk] using ok_⟩
      · rintro ⟨c, mem, ne⟩
        cases hf : (gatewayList s.config (isV6 g)).find? (otherOk m g false) with
        | none =>
          have := List.find?_eq_none.mp hf c mem
          simp [otherOk, ne] at this
        | some c' => exact ⟨c', rfl⟩
    · intro c hc
      have hmem := List.mem_of_find?_eq_some hc
      have ok_ := List.find?_some hc
      exact usable c hmem (by simpa [otherOk] using ok_) (.inr all)
  · have hmem := List.mem_of_find?_eq_some hw
    have ok_ := List.find?_some hw
    have ne : sameAs g c = false := by
      revert ok_; simp only [otherOk]; cases sameAs g c <;> simp
    have up : m.failedGateway (isV6 g) (addr c) = false := by
      rw [← fam c hmem]
      revert ok_; simp only [otherOk]
      cases m.failedGateway (isV6 c) (addr c) <;> simp
    refine ⟨some c, rfl, ?_, ?_⟩
    · simp only [Option.isSome_some, true_iff]
      exact others.mpr ⟨c, hmem, ne⟩
    · rintro n ⟨⟩
      exact usable c hmem ne (.inl up)

end Advise

end IpRust

#print axioms IpRust.gatewayList_addr
#print axioms IpRust.gateway_count_spec
#print axioms IpRust.gateway_spec
#print axioms IpRust.failed_gateway_spec
#print axioms IpRust.marks_spec
#print axioms IpRust.other_gateway_spec
#print axioms IpRust.others_failed_spec
#print axioms IpRust.replacement_spec
