import DnsEngine.Effect.Lib.Returns
import DnsEngine.Effect.Resolver.Own
import DnsEngine.Lemmas.Resolver.AttemptAnswered

/-! # The search for the query that a reply answers returns -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P} {t : Tables} {octets : Slice U8}
  {msg : message.Message} {m : Dns.Message}

private theorem lookup_answered_returns (read : ReadFrom octets msg m)
    (response : m.header.qr = true) (standard : m.header.opcode = 0) {question : Question}
    (named : ∃ n, Dns.Name.Valid n ∧ DnsQueryWire.nameOf question = Dns.Name.flat n)
    (attempts : Slice lookup.Attempt) (route : fictionet_engine_dns.Route) (i : Usize) :
    lookup.answered_loop attempts route msg.octets msg.records msg.question_at msg.question_end
      msg.answers msg.authorities msg.additionals question i
      ⦃ found => ∀ place, found = some place → place.val < attempts.val.length ⦄ := by
  unfold lookup.answered_loop
  dsimp only
  split
  · next below =>
    have inside : i.val < attempts.val.length := by simpa using below
    obtain ⟨b, run, -⟩ := attempt_answered_ok read response standard named attempts.val[i.val] route
    rw [index_eq attempts i inside, bind_ok]
    refine after_run run ?_
    split
    · exact (WP.spec_ok _).2 fun place same => by cases same; exact inside
    · obtain ⟨next, step, isNext⟩ := Loop.loopIndex_next i (Slice.len attempts) below
      rw [step, bind_ok]
      exact lookup_answered_returns read response standard named attempts route next
  · exact (WP.spec_ok _).2 nofun
termination_by attempts.val.length - i.val
decreasing_by omega

/-- The place `found` is that of a query in flight. -/
def InFlight (r : resolver.Resolver M L S T C R D P) (t : Tables) (found : Usize × Usize) : Prop :=
  ∃ row a, t.lookups.val[found.1.val]? = some row ∧ row.state = .Live ∧
    (t.attemptsOf r.settings found.1 row)[found.2.val]? = some a

private theorem answered_loop_returns (tables : TablesOf mem r t) (shape : Shape r t)
    (read : ReadFrom octets msg m) (response : m.header.qr = true)
    (standard : m.header.opcode = 0) (route : fictionet_engine_dns.Route) (slot : Usize) :
    resolver.Resolver.answered_loop mem r.opened r.now r.draw r.oldest r.settings r.lookups
      r.servers r.attempts r.connections r.round_trips r.addresses r.ports route msg.octets
      msg.records msg.question_at msg.question_end msg.answers msg.authorities msg.additionals
      t.lookups slot ⦃ found => ∀ at_, found = some at_ → InFlight r t at_ ⦄ := by
  unfold resolver.Resolver.answered_loop
  dsimp only
  split
  · next below =>
    have inside : slot.val < t.lookups.val.length := by simpa using below
    obtain ⟨next, step, isNext⟩ := Loop.loopIndex_next slot (Slice.len t.lookups) below
    obtain ⟨row, at_⟩ : ∃ row, t.lookups.val[slot.val]? = some row :=
      ⟨_, List.getElem?_eq_getElem inside⟩
    simp only [(slice_index_iff _ _ _).2 at_, step, bind_ok]
    refine WP.spec_bind (Pₘ := fun b => b = true → row.state = .Live)
      (by cases row.state <;> simp) fun live live_ => ?_
    split
    · next goes =>
      have live := live_ goes
      step with attempts_of_returns tables shape at_ as ⟨attempts, attempts_⟩
      step with lookup_answered_returns read response standard
        ((shape.rows slot row at_).named (by simp [live])) attempts route 0#usize as ⟨found, found_⟩
      cases found with
      | none =>
        exact answered_loop_returns tables shape read response standard route next
      | some place =>
        refine (WP.spec_ok _).2 fun _ same => ?_
        cases same
        exact ⟨row, _, at_, live, by
          rw [← attempts_]; exact List.getElem?_eq_getElem (found_ place rfl)⟩
    · exact answered_loop_returns tables shape read response standard route next
  · exact (WP.spec_ok _).2 nofun
termination_by t.lookups.val.length - slot.val
decreasing_by all_goals omega

theorem answered_returns (tables : TablesOf mem r t) (shape : Shape r t)
    (read : ReadFrom octets msg m) (route : fictionet_engine_dns.Route) :
    resolver.Resolver.answered mem r route msg
      ⦃ found => ∀ at_, found = some at_ → InFlight r t at_ ⦄ := by
  obtain ⟨code, codes, code_⟩ := opcode_ok read
  simp only [resolver.Resolver.answered, response_ok read, codes, tables.lookups, bind_ok]
  split
  · exact (WP.spec_ok _).2 nofun
  · next standard =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_not] at standard
    exact answered_loop_returns tables shape read standard.1
      (Fin.ext (by rw [← code_, standard.2]; rfl)) route 0#usize

end DnsResolver
