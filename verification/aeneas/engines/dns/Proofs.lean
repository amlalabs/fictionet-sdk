import Spec

open Aeneas Aeneas.Std Result fictionet_dns dns.state DnsSpec

namespace DnsProofs

noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSimpArgs false

private theorem byteLists (a b : List U8) (lengths : a.length = b.length) :
    List.allM (fun pair => do
      let different ← liftFun2 core.cmp.impls.PartialEqU8.ne pair.1 pair.2
      ok (decide (¬ different = true))) (a.zip b) = ok (decide (a = b)) := by
  induction a generalizing b with
  | nil =>
      cases b <;> simp_all [List.allM, pure]
  | cons x xs ih =>
      cases b with
      | nil => simp at lengths
      | cons y ys =>
          have tail : xs.length = ys.length := by simpa using lengths
          by_cases equal : x = y
          · subst y
            simpa [List.allM, core.cmp.PartialEq.ne, core.cmp.PartialEqU8,
              core.cmp.PartialEq.ne.default, core.cmp.impls.PartialEqU8.eq,
              lift, pure, bind_ok] using ih ys tail
          · have unequal : x.val ≠ y.val := fun h => equal (UScalar.eq_of_val_eq h)
            simp [List.allM, core.cmp.PartialEq.ne, core.cmp.PartialEqU8,
              core.cmp.PartialEq.ne.default, core.cmp.impls.PartialEqU8.eq,
              equal, unequal, lift, pure, bind_ok]

private theorem byteArrays {n : Usize} (a b : Aeneas.Std.Array U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      ok (decide (a = b)) := by
  simp only [core.array.equality.PartialEqArray.eq, Array.length_eq, ↓reduceIte]
  have lists := byteLists a.val b.val (by simp)
  simpa [core.cmp.impls.PartialEqU8.ne, lift, Array.eq_iff] using lists

theorem name_equality (a b : Name) :
    Name.Insts.CoreCmpPartialEqName.eq a b = ok (decide (a = b)) := by
  simp only [Name.Insts.CoreCmpPartialEqName.eq, byteArrays, bind_ok]
  cases a
  cases b
  simp only [Name.mk.injEq]
  split <;> simp_all

theorem address_equality (a b : Address) :
    Address.Insts.CoreCmpPartialEqAddress.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [Address.Insts.CoreCmpPartialEqAddress.eq, Address.read_discriminant, byteArrays]

theorem endpoint_equality (a b : Endpoint) :
    Endpoint.Insts.CoreCmpPartialEqEndpoint.eq a b = ok (decide (a = b)) := by
  simp only [Endpoint.Insts.CoreCmpPartialEqEndpoint.eq, address_equality]
  cases a
  cases b
  simp only [Endpoint.mk.injEq]
  split <;> simp_all

theorem matching_refines_question_and_endpoints (q : Query) (r : Reply) :
    Query.matches q r = ok (decide (Matches q r)) := by
  simp only [Query.matches, name_equality, endpoint_equality, bind_ok]
  unfold Matches
  repeat' split <;> simp_all

theorem receive_refines_spec (s : State) (now : U64) (r : Reply) :
    ∃ next, State.receive s now r = ok next ∧
      Receive now r (observe s) (observe next) := by
  cases s with
  | Idle => exact ⟨_, rfl, .idle⟩
  | Complete value => exact ⟨_, rfl, .complete value⟩
  | Waiting q =>
      by_cases expired : now ≥ q.deadline
      · exact ⟨.Complete ⟨q, .Err .Timeout⟩, by simp [State.receive, expired], .timeout q expired⟩
      · have live : now < q.deadline := by exact lt_of_not_ge expired
        by_cases matched : Matches q r
        · exact ⟨.Complete ⟨q, r.result⟩, by simp [State.receive, expired,
              matching_refines_question_and_endpoints, matched], .answer q live matched⟩
        · exact ⟨.Waiting q, by simp [State.receive, expired,
              matching_refines_question_and_endpoints, matched], .discard q live matched⟩

theorem expiration_refines_spec (s : State) (now : U64) :
    ∃ next, State.expire s now = ok next ∧ Expire now (observe s) (observe next) := by
  cases s with
  | Idle => exact ⟨_, rfl, .idle⟩
  | Complete value => exact ⟨_, rfl, .complete value⟩
  | Waiting q =>
      by_cases expired : now ≥ q.deadline
      · exact ⟨.Complete ⟨q, .Err .Timeout⟩, by simp [State.expire, expired], .timeout q expired⟩
      · exact ⟨.Waiting q, by simp [State.expire, expired], .wait q (lt_of_not_ge expired)⟩

theorem accepted_address_matches_query : ReplyMatchingObligation := by
  intro q r now address live answer accepted
  have notExpired : ¬ now ≥ q.deadline := not_le_of_gt live
  by_contra mismatch
  simp [State.receive, notExpired, matching_refines_question_and_endpoints,
    mismatch] at accepted

theorem id_alone_does_not_authorize_an_answer (q : Query) (r : Reply) (now : U64)
    (live : now < q.deadline) (mismatch : ¬ Matches q r) :
    State.receive (.Waiting q) now r = ok (.Waiting q) := by
  simp [State.receive, not_le_of_gt live,
    matching_refines_question_and_endpoints, mismatch]

theorem expired_lookup_cannot_accept_an_address (q : Query) (r : Reply) (now : U64)
    (expired : now ≥ q.deadline) :
    State.receive (.Waiting q) now r = ok (.Complete ⟨q, .Err .Timeout⟩) := by
  simp [State.receive, expired]

#print axioms receive_refines_spec
#print axioms expiration_refines_spec
#print axioms accepted_address_matches_query
#print axioms id_alone_does_not_authorize_an_answer
#print axioms expired_lookup_cannot_accept_an_address

end
end DnsProofs
