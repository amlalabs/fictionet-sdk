import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::fresh`, the one place proofs read it

`fresh` (RFC 5452 section 9.2, RFC 7766 section 6.2.1, `FreshAttempt`) says
whether no transmission in flight on `route` has ID `id`: it asks the lookup
table (`Slots::any` with the transmission as the test) and answers the
opposite. `fresh_effect` states a run as `FreshRun`; it is the only proof
that unfolds `tick.Dns.fresh`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- What `fresh` answered: the opposite of whether a lookup has a
transmission `t` with route `route` and ID `id`. -/
inductive FreshRun (s : Dns L S A C Q P X) (route : Route) (id : U16) : Bool → Prop
  | run {t : table.Transmission} {found : Bool}
      (onRoute : t.route = route) (withId : t.id = id)
      (any : slots.Slots.any (Pending.Insts.CoreMarkerCopy S A)
        (table.Transmission.Insts.Fictionet_engine_dnsTableTestPending S A) s.lookups t =
          ok found) :
      FreshRun s route id (!found)

private theorem fresh_of_run {s : Dns L S A C Q P X} {route : Route} {id : U16} {b : Bool}
    (run : FreshRun s route id b) : tick.Dns.fresh s route id = ok b := by
  cases run with
  | @run t found onRoute withId any =>
    obtain ⟨r, i⟩ := t
    simp only at onRoute withId
    subst onRoute withId
    unfold tick.Dns.fresh
    simp only [any, bind_ok, bind_tc_ok]
    cases found <;> rfl

private theorem run_of_fresh {s : Dns L S A C Q P X} {route : Route} {id : U16} {b : Bool}
    (h : tick.Dns.fresh s route id = ok b) : FreshRun s route id b := by
  unfold tick.Dns.fresh at h
  obtain ⟨found, any, h⟩ := bind_ok_inv h
  have hb : b = !found := by rw [← ok_inj h]; cases found <;> rfl
  rw [hb]
  exact .run rfl rfl any

/-- The effect lemma of `Dns::fresh`. -/
theorem fresh_effect (s : Dns L S A C Q P X) (route : Route) (id : U16) (b : Bool) :
    tick.Dns.fresh s route id = ok b ↔ FreshRun s route id b :=
  ⟨run_of_fresh, fresh_of_run⟩

/-! ## res-rest -/

/-- `fresh` answers the opposite of what `Slots::any` answers for every
transmission key on the route with the ID: the key is the one the body builds. -/
theorem fresh_of_any {s : Dns L S A C Q P X} {route : Route} {id : U16} {found : Bool}
    (any : ∀ t : table.Transmission, t.route = route → t.id = id →
      slots.Slots.any (Pending.Insts.CoreMarkerCopy S A)
        (table.Transmission.Insts.Fictionet_engine_dnsTableTestPending S A) s.lookups t =
          ok found) :
    tick.Dns.fresh s route id = ok (!found) := by
  unfold tick.Dns.fresh
  simp only [any, bind_ok, bind_tc_ok]
  cases found <;> rfl

end DnsEffect.Tick
