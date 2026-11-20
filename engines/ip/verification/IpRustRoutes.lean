import IpRustView
import IpRustStarts
import IpRustValid
import IpRustLinks

/-! # The route cache lookup

`engine.Ip.route` (`src/engine.rs` `route`) scans the route cache rows in
order and returns the gateway of the first entry for the destination and
TOS. Under `Rel` it is the spec's `Machine.route`: the first entry of
`m.routes` that is `on` the destination's family, address and TOS
(RFC 1122 3.3.1.2). `advise`, `link_failure` and the next hop of every
send read it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

namespace IpRust

/-- A row of a table that holds `xs`. -/
theorem rows_get_spec {T : Type} {N : Usize} {r : types.Rows T N} {xs : List T}
    (h : RowsHolds r xs) (i : Usize) : types.Rows.get r i = ok xs[i.val]? := by
  obtain ⟨hl, hn, hk⟩ := h
  unfold types.Rows.get
  by_cases past : i ≥ r.len
  · have : xs.length ≤ i.val := by have := (UScalar.le_equiv _ _).mp past; omega
    simp only [past, ↓reduceIte, List.getElem?_eq_none this]
  · have lt : i.val < xs.length := by
      have : ¬ r.len.val ≤ i.val := fun e => past ((UScalar.le_equiv _ _).mpr e)
      omega
    have inN : ¬ i ≥ N := fun e => by have := (UScalar.le_equiv _ _).mp e; omega
    obtain ⟨x, hx, e⟩ := index_ok r.rows i (by omega)
    have at_ := hk i.val (by omega)
    rw [e, List.getElem?_eq_getElem lt] at at_
    cases at_
    simp only [past, inN, ↓reduceIte, hx, bind_ok, List.getElem?_eq_getElem lt]

theorem is_v6_spec (a : fictionet_core.net.header.Address) : fictionet_core.endpoints.Address.is_v6 a = ok (isV6 a) := by
  cases a <;> rfl

theorem a4_ne_a16 (x : U32) (y : U128) : (a4 x == a16 y) = false := by
  have h1 := length_a4 x
  have h2 := length_a16 y
  rw [beq_eq_false_iff_ne]
  intro e
  rw [e] at h1
  omega

/-- `same` compares family and octets: the spec's address equality. -/
theorem same_spec (a b : fictionet_core.net.header.Address) :
    fictionet_core.endpoints.Address.same a b = ok (isV6 a == isV6 b && addr a == addr b) := by
  cases a <;> cases b <;> rename_i x y <;>
    simp only [fictionet_core.endpoints.Address.same, isV6, addr, ok.injEq, a4_ne_a16, Bool.and_false,
      beq_self_eq_true, Bool.true_and]
  · by_cases e : x = y
    · subst e; simp
    · have : a4 x ≠ a4 y := fun h => e (a4_inj h)
      simp [e, this]
  · simp
  · by_cases e : x = y
    · subst e; simp
    · have : a16 x ≠ a16 y := fun h => e (a16_inj h)
      simp [e, this]

/-- `route_on` is the spec's `Route.on` of the entry's view. -/
theorem route_on_spec (r : engine.Route) (d : fictionet_core.net.header.Address) (t : U8) :
    engine.route_on r d t = ok ((route r).on (isV6 d) (addr d) t.val) := by
  unfold engine.route_on
  simp only [same_spec, is_v6_spec, bind_ok, engine.route_tos]
  simp only [route, IpSpec.Route.on, IpSpec.routeTos]
  cases isV6 d
  · by_cases e : r.tos.val = t.val <;> simp [UScalar.eq_equiv, Bool.and_assoc, e]
  · by_cases e : r.tos.val = 0 <;> simp [UScalar.eq_equiv, Bool.and_assoc, e]

/-- The loop from row `i`: the first entry of the rows from `i` on that is
for the destination and TOS. -/
theorem route_loop_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) {xs : List engine.Route} (h : RowsHolds s.routes xs)
    (d : fictionet_core.net.header.Address) (t : U8) :
    ∀ n (i : Usize), xs.length - i.val = n → i.val ≤ xs.length →
      ∃ o, engine.Ip.route_loop inst s d t i = ok o ∧
        o.map addr = (((xs.drop i.val).map route).find?
          (·.on (isV6 d) (addr d) t.val)).map (·.gateway)
  | n, i, hn, hi => by
    rw [engine.Ip.route_loop]
    have hl := h.1
    by_cases lt : i < s.routes.len
    · have lt' : i.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      have get := rows_get_spec h i
      rw [List.getElem?_eq_getElem lt'] at get
      have drop : xs.drop i.val = xs[i.val] :: xs.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons lt']
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, engine.Ip.route_at, get,
        engine.copy_route, route_on_spec, drop, List.map_cons, List.find?_cons]
      by_cases hit : (route xs[i.val]).on (isV6 d) (addr d) t.val = true
      · simp_all [route]
      · obtain ⟨i2, hi2, hv⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        simp at hv
        obtain ⟨o, ho, out⟩ := route_loop_spec inst s h d t (n - 1) i2 (by omega) (by omega)
        rw [hv] at out
        simp_all [route]
    · have ge : xs.length ≤ i.val := by
        have : ¬ s.routes.len.val > i.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte]
      exact ⟨none, rfl, by simp [List.drop_eq_nil_of_le ge]⟩
  termination_by n => n
  decreasing_by omega

/-- The route cache lookup is the spec's `Machine.route`. -/
theorem route_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (d : fictionet_core.net.header.Address) (t : U8) :
    ∃ o, engine.Ip.route inst s d t = ok o ∧
      o.map addr = m.route (isV6 d) (addr d) t.val := by
  obtain ⟨xs, h, hm⟩ := rel.routes
  obtain ⟨o, ho, out⟩ := route_loop_spec inst s h d t _ 0#usize rfl (by simp)
  refine ⟨o, ho, ?_⟩
  rw [out, IpSpec.Machine.route, hm]
  simp

end IpRust
