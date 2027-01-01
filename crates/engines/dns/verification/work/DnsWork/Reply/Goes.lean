import DnsWork.Tables.Ending
import FictionetEngineDns.Groups.responder_resolve_Server_node_rows_loop

/-! # The runs that go on to a next name

An answer looks for the hosts that its records name only once, with the last name. So the bound of a call that looks for one name has two parts: one
for every name, and one more that a run that goes on to a next name does not need. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace Counted

/-- All runs, or those that go on to a next name. -/
def Goes {S : Type} (all : Bool) (out : core.result.Result responder.resolve.Step responder.resolve.Full × S × responder.write.Reply) : Prop :=
  all = true ∨ ∃ at_ len, out.1 = .Ok (.Next at_ len)

/-- A call that never goes on may need the second part. -/
theorem Bounded.stops {S : Type} {t : C (core.result.Result responder.resolve.Step responder.resolve.Full × S × responder.write.Reply)} {K : Nat}
    (all : Bool) (bound : Bounded t K) (never : ∀ r c, t.run = ok (r, c) → ∀ at_ len, r.1 ≠ .Ok (.Next at_ len)) :
    Bounded (Counted.ending (Goes all) t) (if all then K else 0) := by
  cases all with
  | true => exact bound.ending
  | false =>
    refine Bounded.never _ fun r c run => ?_
    obtain ⟨run, goes⟩ := ending_run.mp run
    obtain ⟨_, _, next⟩ := goes.resolve_left Bool.false_ne_true
    exact never r c run _ _ next

/-- A call that may go on, and what comes after it. `last` is paid once: by the call when it is the last, or by what comes after it. -/
theorem Bounded.goes_on {S α : Type} {t : C (core.result.Result responder.resolve.Step responder.resolve.Full × S × responder.write.Reply)}
    {k : _ → C α} {K rest last : Nat} (bound : ∀ all, Bounded (Counted.ending (Goes all) t) (K + if all then last else 0))
    (next : ∀ at_ len state c, t.run = ok ((.Ok (.Next at_ len), state), c) → Bounded (k (.Ok (.Next at_ len), state)) (rest + last))
    (stop : ∀ out, (∀ at_ len, out.1 ≠ .Ok (.Next at_ len)) → Bounded (k out) 0) : Bounded (C.bind t k) (K + (rest + last)) := by
  simp only [Bounded] at *
  intro r c run
  obtain ⟨⟨step, state⟩, c₁, c₂, ran, after, rfl⟩ := run_bind_inv_explicit run
  by_cases goes : ∃ at_ len, step = .Ok (.Next at_ len)
  · have first := bound false _ _ (ending_run.mpr ⟨ran, .inr goes⟩)
    obtain ⟨_, _, rfl⟩ := goes
    have := next _ _ _ _ ran _ _ after
    simp only [Bool.false_eq_true, ite_false] at first
    omega
  · have first := bound true _ _ (ending_run.mpr ⟨ran, .inl rfl⟩)
    have := stop _ (fun at_ len is => goes ⟨at_, len, is⟩) _ _ after
    simp only [ite_true] at first
    omega

end Counted
