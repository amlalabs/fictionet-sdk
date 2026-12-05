module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.IndexedChildMeaning

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std fictionet_proto_json

/-- Resource bounds for the unparsed children of an open container. Object
names are constrained across both the stored children and the pending suffix. -/
def PendingChildren (limits : JsonProtoSpec.Limits) (canonical : Bool) (kind : ContainerKind)
    (depth : Nat) (previous : List ChildEntry) (pending : List NamedValue) (count : Nat) : Prop :=
  match kind with
  | .array => FitsItems limits canonical depth (pending.map Prod.snd) count
  | .object =>
    FitsMembers limits canonical depth pending count ∧
    previous.length + pending.length ≤ limits.objectMembersMax ∧
    (previous.map Prod.snd ++ pending.map Prod.fst).Nodup ∧
    (canonical = true → (previous.map Prod.snd ++ pending.map Prod.fst).Pairwise NameBefore)

theorem PendingChildren.init {limits : JsonProtoSpec.Limits} {canonical : Bool}
    {kind : ContainerKind} {depth count : Nat} {pending : List NamedValue}
    (fits : Fits limits canonical depth (containerValue kind pending) count) :
    depth < limits.depthMax ∧ ∃ childCount, count = childCount + 1 ∧
      PendingChildren limits canonical kind (depth + 1) [] pending childCount := by
  cases kind with
  | array =>
    change Fits limits canonical depth (.array (pending.map Prod.snd)) count at fits
    cases fits with
    | array room children => exact ⟨room, _, rfl, children⟩
  | object =>
    change Fits limits canonical depth (.object pending) count at fits
    cases fits with
    | object room size distinct ordered children =>
      exact ⟨room, _, rfl, by simpa [PendingChildren] using And.intro children ⟨size, distinct, ordered⟩⟩

theorem PendingChildren.split {limits : JsonProtoSpec.Limits} {canonical : Bool}
    {kind : ContainerKind} {depth count : Nat} {previous : List ChildEntry}
    {childName : List Char} {value : Value} {pending : List NamedValue}
    (budget : PendingChildren limits canonical kind depth previous ((childName, value) :: pending) count) :
    ∃ nextCount laterCount, count = nextCount + laterCount ∧
      Fits limits canonical depth value nextCount ∧
      (kind = .object → FitsString limits childName ∧ previous.length < limits.objectMembersMax ∧
        childName ∉ previous.map Prod.snd ∧
        (canonical = true → ∀ old ∈ previous.map Prod.snd, NameBefore old childName)) ∧
      (∀ {mode slot label stored}, (canonical = true → mode = .Canonical) →
        (kind = .object → label = childName) →
        ChildOrder mode kind (previous ++ [(slot, label)]) stored →
        PendingChildren limits canonical kind depth stored pending laterCount) := by
  cases kind with
  | array =>
    change FitsItems limits canonical depth (value :: pending.map Prod.snd) count at budget
    cases budget with
    | cons child tail =>
      refine ⟨_, _, rfl, child, ?_, fun _ _ _ => tail⟩
      intro same
      cases same
  | object =>
    obtain ⟨members, size, distinct, ordered⟩ := budget
    cases members with
    | cons nameFits child tail =>
      refine ⟨_, _, rfl, child, ?_, ?_⟩
      · intro _
        simp only [List.length_cons] at size
        refine ⟨nameFits, by omega, ?_, ?_⟩
        · intro present
          have different := (List.pairwise_append.mp distinct).2.2 childName present childName (by simp)
          exact different rfl
        · intro isCanonical old present
          exact (List.pairwise_append.mp (ordered isCanonical)).2.2 old present childName (by simp)
      · intro mode slot label stored canonicalMode nameMatches order
        have sameName := nameMatches rfl
        subst label
        have sizeEq := order.perm.length_eq
        have names := (order.perm.map Prod.snd).append_right (pending.map Prod.fst)
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append] at names
        refine ⟨tail, ?_, names.nodup_iff.mp distinct, ?_⟩
        · simp only [List.length_append, List.length_cons, List.length_nil] at sizeEq size
          omega
        · intro isCanonical
          have same := order.exactOrder (.inl (canonicalMode isCanonical))
          rw [← same]
          simpa [List.map_append, List.append_assoc] using ordered isCanonical

theorem PendingChildren.empty {limits : JsonProtoSpec.Limits} {canonical : Bool}
    {kind : ContainerKind} {depth count : Nat} {previous : List ChildEntry}
    (budget : PendingChildren limits canonical kind depth previous [] count) : count = 0 := by
  cases kind with
  | array =>
    change FitsItems limits canonical depth [] count at budget
    cases budget
    rfl
  | object =>
    have members : FitsMembers limits canonical depth [] count := budget.1
    cases members
    rfl

end JsonProtoSpec.Runtime
