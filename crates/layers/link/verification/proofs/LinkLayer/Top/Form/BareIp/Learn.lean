import LinkLayer.Effect.Learn
import LinkLayer.Effect.Merge
import LinkLayer.Lemmas.Arp.ForgetFailure
import LinkLayer.Lemmas.PlacesKeeper
import LinkLayer.Top.Form.BareIp.Rel

/-! # An IPv4 neighbour taught to a link on bare IP

The call writes a row as on Ethernet. The row is no open lookup, no other call reads the table, and the
rule's state stays as it was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp LinkLayerBareIp
open LinkLayerTop (RowsIdle SameButNeighbours next_arp_idle)

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {ahead : Prop}

/-- A row that forgets a failure stays as idle as it was. -/
private theorem _root_.LinkLayerArp.FailureForgotten.idle {s s₁ : lm.State} {address : U32}
    (forgotten : FailureForgotten s address s₁) (idle : RowsIdle s) : RowsIdle s₁ := by
  intro n member
  rw [forgotten.rows] at member
  obtain ⟨old, there, rfl⟩ := List.mem_map.mp member
  exact idle old there

theorem idle_after_learn {s out : lm.State} {address : U32} {mac : Std.Array U8 6#usize} {now : U64}
    {insert : Insert} {announced : Announced} {merged : Bool} (idle : RowsIdle s)
    (used : s.neighbours_used.val ≤ s.neighbours.val.length)
    (ran : Link.learn lm.mem s address mac now insert announced = ok (merged, out)) :
    RowsIdle out ∧ out.neighbours_used.val ≤ out.neighbours.val.length := by
  cases (merge_effect lm.mem _ _ _ _ _ _ _ _).mp (merge_of_learn ran) with
  | group | refused | locked => exact ⟨idle, used⟩
  | full _ _ _ _ _ forget _ _ =>
    have forgotten := FailureForgotten.of_run forget
    exact ⟨forgotten.idle idle, by rw [forgotten.size, forgotten.rest]; exact used⟩
  | merged _ _ _ _ _ _ _ asMut write remember =>
    rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨_, read, put⟩ := nb_index_mut_bounds _ _ _ _ write
    rw [((remember_neighbour_effect lm.mem _ _ _).mp remember).frame]
    refine ⟨fun n member => ?_, used.trans_eq ((congrArg List.length (put _)).trans List.length_set).symm⟩
    have member : n ∈ (s.neighbours.back _).val := member
    rw [put] at member
    rcases List.mem_or_eq_of_mem_set member with old | rfl
    · exact idle n old
    · have row := idle _ (List.mem_of_getElem? read)
      exact row
  | @added _ _ at1 used1 before _ _ _ _ s₁ _ _ _ _ _ _ forget kept _ _ next asMut write remember =>
    have forgotten := FailureForgotten.of_run forget
    have idle₁ : RowsIdle s₁ := forgotten.idle idle
    rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨inside, _, put⟩ := nb_index_mut_bounds _ _ _ _ write
    rw [((remember_neighbour_effect lm.mem _ _ _).mp remember).frame]
    constructor
    · intro n member
      have member : n ∈ (s₁.neighbours.back _).val := member
      rw [put] at member
      rcases List.mem_or_eq_of_mem_set member with old | rfl
      · exact idle₁ n old
      · refine ⟨by simp [mergedRow], rfl, ?_⟩
        cases kept with
        | none => rfl
        | own _ asRef read =>
          rw [mem_nb_ref, ok.injEq] at asRef
          subst asRef
          exact (idle₁ _ (List.mem_of_getElem? (nb_index_bounds _ _ _ read).2)).2.2
    · have sum := UScalar.add_equiv at1 1#usize
      rw [next] at sum
      have value : used1.val = at1.val + 1 := sum.2.1
      show (grownUsed s₁.neighbours_used used1).val ≤ (s₁.neighbours.back _).val.length
      rw [put, List.length_set, forgotten.size, show s₁.neighbours_used = s.neighbours_used by rw [forgotten.rest]]
      rw [forgotten.size] at inside
      unfold grownUsed
      split <;> omega

/-- With no lookup open no ARP work is due sooner: a pair taught moves no timer. -/
private theorem arp_due_after_learn {s out : lm.State} {address : U32} {mac : Std.Array U8 6#usize} {now : U64}
    {insert : Insert} {announced : Announced} {merged : Bool} (idle : RowsIdle s)
    (ran : Link.learn lm.mem s address mac now insert announced = ok (merged, out)) : out.arp_due = s.arp_due := by
  have forgets {s₁ : lm.State} (forget : Link.forget_failure lm.mem s address = ok s₁) : s₁.arp_due = s.arp_due := by
    have left := (FailureForgotten.of_run forget).idle idle
    cases (forget_failure_effect lm.mem s s₁ address).mp forget with
    | ran _ _ next =>
      cases Result.ok_injective ((next_arp_idle (s := { s with neighbours := _ }) left).symm.trans next)
      exact ite_eq_right (Nat.not_lt.mpr (by rw [u64_max_val]; scalar_tac))
  cases (merge_effect lm.mem _ _ _ _ _ _ _ _).mp (merge_of_learn ran) with
  | full _ _ _ _ _ forget _ _ => exact forgets forget
  | merged _ _ _ _ _ _ _ _ _ remember => rw [((remember_neighbour_effect lm.mem _ _ _).mp remember).frame]
  | added _ _ _ _ _ forget _ _ _ _ _ _ remember =>
    rw [((remember_neighbour_effect lm.mem _ _ _).mp remember).frame]
    exact (forgets forget :)
  | _ => rfl

/-- With no lookup open a pair taught changes the ARP table alone. -/
theorem learn_same_but_neighbours {s out : lm.State} {address : U32} {mac : Std.Array U8 6#usize} {now : U64}
    {insert : Insert} {announced : Announced} {merged : Bool} (idle : RowsIdle s)
    (ran : Link.learn lm.mem s address mac now insert announced = ok (merged, out)) : SameButNeighbours s out := by
  have frame := ((merge_effect lm.mem _ _ _ _ _ _ _ _).mp (merge_of_learn ran)).frame
  rwa [arp_due_after_learn idle ran] at frame

/-- The relation goes on with the same history. The two links differ in the ARP table alone. -/
theorem BareIpLogRel.learn_step {c₀ : _root_.Link.Calls.Config} {s out : lm.State} {l : List LinkConfigEv}
    {h : LinkCrossed} {address : U32} {mac : Std.Array U8 6#usize} {now : U64} {insert : Insert}
    {announced : Announced} {merged : Bool} (rel : BareIpLogRel ahead c₀ s l h)
    (ran : Link.learn lm.mem s address mac now insert announced = ok (merged, out)) :
    SameButNeighbours s out ∧ RowsIdle s ∧ RowsIdle out ∧ BareIpLogRel ahead c₀ out l h := by
  obtain ⟨cs, body⟩ := rel
  obtain ⟨idle, room⟩ := idle_after_learn body.inv.nb_idle body.used_le ran
  have same := learn_same_but_neighbours body.inv.nb_idle ran
  have inv : BareIpInv (ahead := ahead) (effectiveConfig c₀ cs) out cs.state := by
    unfold SameButNeighbours at same
    rw [same]
    exact { body.inv with
      nb_idle := idle
      enough_places := body.inv.enough_places.same
        (tablePlaces_eq.mpr ⟨(tablePlaces_eq.mp (learn_places ran)).1, rfl, rfl⟩) }
  exact ⟨same, body.inv.nb_idle, idle, cs, body.runs, body.kept, inv, room⟩

theorem BareIpConfigRel.learn_step {c₀ : _root_.Link.Calls.Config} {s out : lm.State} {l : List LinkConfigEv}
    {h : LinkCrossed} {address : U32} {mac : Std.Array U8 6#usize} {now : U64} {insert : Insert}
    {announced : Announced} {merged : Bool} (rel : BareIpConfigRel c₀ s l h)
    (ran : Link.learn lm.mem s address mac now insert announced = ok (merged, out)) :
    SameButNeighbours s out ∧ RowsIdle s ∧ RowsIdle out ∧ BareIpConfigRel c₀ out l h :=
  BareIpLogRel.learn_step rel ran

end LinkLayerForm
