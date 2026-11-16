import Spec

open Aeneas Aeneas.Std Result fictionet_engines dns.state DnsSpec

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

theorem authority_address_kind (a : Address) :
    Address.kind a = ok (addressKind a) := by
  cases a <;> rfl

theorem authority_announcement_refines_spec (s : Slot) :
    ∃ next event, Slot.announce s = ok (next, event) ∧
      AuthorityAnnounce (observeSlot s) event (observeSlot next) := by
  cases s with
  | Empty => exact ⟨_, _, rfl, .quiet _ (by simp [observeSlot])⟩
  | Answer q rd a ttl => exact ⟨_, _, rfl, .quiet _ (by simp [observeSlot])⟩
  | Question id q rd shown =>
      cases shown with
      | false => exact ⟨_, _, rfl, .question id q rd⟩
      | true => exact ⟨_, _, rfl, .quiet _ (by simp [observeSlot])⟩

theorem authority_answer_refines_spec (s : Slot) (id : U64) (a : Option Address)
    (ttl : U32) :
    ∃ next, Slot.answer s id a ttl = ok next ∧
      AuthorityAnswer id a ttl (observeSlot s) (observeSlot next) := by
  cases s with
  | Empty => exact ⟨_, rfl, .discard _ (by simp [observeSlot])⟩
  | Answer q rd value lifetime => exact ⟨_, rfl, .discard _ (by simp [observeSlot])⟩
  | Question questionName q rd shown =>
      cases shown with
      | false => exact ⟨_, rfl, .discard _ (by simp [observeSlot])⟩
      | true =>
          by_cases same : questionName = id
          · subst id
            cases a with
            | none =>
                exact ⟨.Answer q rd none ttl, by simp [Slot.answer], .answer q rd trivial⟩
            | some value =>
                by_cases valid : addressKind value = q.kind
                · exact ⟨.Answer q rd (some value) ttl,
                    by simp [Slot.answer, authority_address_kind, valid],
                    .answer q rd valid⟩
                · have values : (addressKind value).val ≠ q.kind.val :=
                    fun equal => valid (UScalar.eq_of_val_eq equal)
                  refine ⟨.Question questionName q rd true,
                    by simp [Slot.answer, authority_address_kind, values], .discard _ ?_⟩
                  intro other otherRd equal
                  cases equal
                  exact valid
          · refine ⟨.Question questionName q rd true,
                by simp [Slot.answer, same], .discard _ ?_⟩
            intro other otherRd equal
            cases equal
            contradiction

theorem authority_expiration_refines_spec (s : Slot) (now : U64) :
    ∃ next, Slot.expire s now = ok next ∧
      AuthorityExpire now (observeSlot s) (observeSlot next) := by
  cases s with
  | Empty => exact ⟨_, rfl, .empty⟩
  | Question id q rd shown =>
      by_cases expired : now ≥ q.deadline
      · exact ⟨.Empty, by simp [Slot.expire, expired], .question id q rd shown expired⟩
      · exact ⟨.Question id q rd shown, by simp [Slot.expire, expired],
          .waiting id q rd shown (lt_of_not_ge expired)⟩
  | Answer q rd a ttl =>
      by_cases expired : now ≥ q.deadline
      · exact ⟨.Empty, by simp [Slot.expire, expired], .answer q rd a ttl expired⟩
      · exact ⟨.Answer q rd a ttl, by simp [Slot.expire, expired],
          .sending q rd a ttl (lt_of_not_ge expired)⟩

theorem authority_announces_each_question_once (id : U64) (q : Query) (rd : Bool) :
    Slot.announce (.Question id q rd true) = ok (.Question id q rd true, none) := by
  rfl

theorem authority_accepts_at_most_one_answer (q : Query) (rd : Bool)
    (first second : Option Address) (firstTtl secondTtl : U32) (id : U64) :
    Slot.answer (.Answer q rd first firstTtl) id second secondTtl =
      ok (.Answer q rd first firstTtl) := by
  rfl

theorem dead_question_cannot_be_answered (id : U64) (a : Option Address) (ttl : U32) :
    Slot.answer .Empty id a ttl = ok .Empty := by
  rfl

theorem expired_question_cannot_be_answered (id questionName : U64) (q : Query) (rd shown : Bool)
    (now : U64) (a : Option Address) (ttl : U32) (expired : now ≥ q.deadline) :
    (do let s ← Slot.expire (.Question questionName q rd shown) now
        Slot.answer s id a ttl) = ok .Empty := by
  simp [Slot.expire, expired, Slot.answer]

theorem authority_pending_is_bounded (capacity : Usize) (engine : dns.Authority capacity) :
    occupied (engine.slots.val.map observeSlot) ≤ capacity.val := by
  calc
    _ ≤ (engine.slots.val.map observeSlot).length := List.length_filter_le _ _
    _ = capacity.val := by simp

#print axioms receive_refines_spec
#print axioms expiration_refines_spec
#print axioms accepted_address_matches_query
#print axioms id_alone_does_not_authorize_an_answer
#print axioms expired_lookup_cannot_accept_an_address
#print axioms authority_announcement_refines_spec
#print axioms authority_answer_refines_spec
#print axioms authority_expiration_refines_spec
#print axioms authority_pending_is_bounded

end
end DnsProofs
