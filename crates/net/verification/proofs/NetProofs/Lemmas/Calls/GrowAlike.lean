import NetProofs.Acceptance.CloneOwned
import StackProofs.Lemmas.SameVec

/-! # On heaps that answer alike, the table of UDP sockets grows alike -/

open Aeneas Aeneas.Std Result fictionet_stack
open NetAccept NetClone SameVec
open fictionet_block.table (Table)
open fictionet_net.iface.heap (OnHeap)

set_option autoImplicit false

namespace NetCalls

/-- What `run` answers, `run'` answers too, up to `R`. -/
private def Follows {X : Type} (R : X → X → Prop) (run run' : Result X) : Prop :=
  ∀ x, run = ok x → ∃ x', run' = ok x' ∧ R x x'

variable {A G X Y T : Type} {R : X → X → Prop} {S : Y → Y → Prop}

private theorem Follows.bind {run run' : Result X} {f f' : X → Result Y} (first : Follows R run run')
    (rest : ∀ x x', R x x' → Follows S (f x) (f' x')) :
    Follows S (do let x ← run; f x) (do let x ← run'; f' x) := by
  intro y ran
  obtain ⟨x, is, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨x', is', alike⟩ := first x is
  obtain ⟨y', ran', alike'⟩ := rest x x' alike y ran
  exact ⟨y', thenOk is' ran', alike'⟩

/-- A step that asks no heap. -/
private theorem Follows.after {run : Result X} {f f' : X → Result Y} (rest : ∀ x, Follows S (f x) (f' x)) :
    Follows S (do let x ← run; f x) (do let x ← run; f' x) :=
  Follows.bind (R := Eq) (fun x is => ⟨x, is, rfl⟩) fun x _ is => is ▸ rest x

private theorem Follows.done {x x' : X} (alike : R x x') : Follows R (ok x) (ok x') :=
  fun _ is => ⟨x', rfl, Library.ok_inj is ▸ alike⟩

/-- The same answer, on heaps that are the same. -/
private def Same (same : G → G → Prop) (x x' : X × G) : Prop := x.1 = x'.1 ∧ same x.2 x'.2

/-- The same answer and the same table. -/
private def SameTable (same : G → G → Prop) (x x' : Bool × G × Table T A) : Prop :=
  x.1 = x'.1 ∧ same x.2.1 x'.2.1 ∧ x.2.2 = x'.2.2

variable {heap : fictionet_net.iface.heap.Heap G A} {same : G → G → Prop} {g g' : G}

private theorem places_alike (alike : AnswerAlike heap same) (is : same g g') (clone : core.clone.Clone X) (n : Usize)
    (value : X) : Follows (Same same) (heap.places clone g n value) (heap.places clone g' n value) := by
  rintro ⟨_, _⟩ ran
  obtain ⟨h', ran', is'⟩ := alike.places is ran
  exact ⟨_, ran', rfl, is'⟩

private theorem grow_alike (alike : AnswerAlike heap same) (is : same g g') (table : Table T A) (places : Usize) :
    Follows (SameTable same) (heap.grow g table places) (heap.grow g' table places) := by
  rintro ⟨_, _, _⟩ ran
  obtain ⟨h', ran', is'⟩ := alike.grow is ran
  exact ⟨_, ran', rfl, is', rfl⟩

private theorem with_alike (alike : AnswerAlike heap same) (is : same g g') (first : X) (second : Option Y) :
    Follows (Same same) (fictionet_net.iface.heap.with heap g first second)
      (fictionet_net.iface.heap.with heap g' first second) := by
  unfold fictionet_net.iface.heap.with
  cases second with
  | none => exact .bind (fun _ ran => alike.give_back is ran) fun _ _ is => .done ⟨rfl, is⟩
  | some _ => exact .done ⟨rfl, is⟩

private theorem more_alike (alike : AnswerAlike heap same) (is : same g g') (table : Table T A) :
    Follows (SameTable same) (fictionet_net.iface.heap.more heap g table) (fictionet_net.iface.heap.more heap g' table) := by
  unfold fictionet_net.iface.heap.more
  refine .after fun full => ?_
  split
  · refine .after fun _ => .after fun one => ?_
    split
    · exact .done ⟨rfl, is, rfl⟩
    · refine .after fun _ => .bind (grow_alike alike is _ _) ?_
      rintro ⟨grown, h, now⟩ ⟨_, h', _⟩ ⟨rfl, is, rfl⟩
      cases grown
      · exact grow_alike alike is _ _
      · exact .done ⟨rfl, is, rfl⟩
  · exact .done ⟨rfl, is, rfl⟩

private theorem queue_alike (alike : AnswerAlike heap same) (is : same g g') (cfg : fictionet_layer_udp.memory.Config) :
    Follows (Same same) (fictionet_net.iface.owned.queue heap g cfg) (fictionet_net.iface.owned.queue heap g' cfg) := by
  unfold fictionet_net.iface.owned.queue
  refine .bind (places_alike alike is _ _ _) ?_
  rintro ⟨_ | _, _⟩ ⟨_, _⟩ ⟨rfl, is⟩
  · exact .done ⟨rfl, is⟩
  refine .bind (places_alike alike is _ _ _) ?_
  rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, is⟩
  refine .bind (with_alike alike is _ _) ?_
  rintro ⟨_ | ⟨_, _⟩, _⟩ ⟨_, _⟩ ⟨rfl, is⟩
  · exact .done ⟨rfl, is⟩
  · exact .after fun _ => .done ⟨rfl, is⟩

private theorem udp_row_alike (alike : AnswerAlike heap same) (is : same g g') (cfg : fictionet_layer_udp.memory.Config) :
    Follows (Same same) (fictionet_net.iface.owned.udp_row heap g cfg) (fictionet_net.iface.owned.udp_row heap g' cfg) := by
  unfold fictionet_net.iface.owned.udp_row
  refine .bind (queue_alike alike is cfg) ?_
  rintro ⟨_ | _, _⟩ ⟨_, _⟩ ⟨rfl, is⟩
  · exact .done ⟨rfl, is⟩
  refine .bind (queue_alike alike is cfg) ?_
  rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, is⟩
  refine .bind (with_alike alike is _ _) ?_
  rintro ⟨_ | ⟨_, _⟩, _⟩ ⟨_, _⟩ ⟨rfl, is⟩
  · exact .done ⟨rfl, is⟩
  · exact .after fun _ => .done ⟨rfl, is⟩

/-- **The tables of UDP grow alike on heaps that answer alike**: the same answer, and the same tables. -/
theorem grow_udp_alike (alike : AnswerAlike heap same) {rows rows' : OnHeap HeapUdpRow A G}
    {entries entries' : Table sockets.UdpEntry A} {cfg : fictionet_layer_udp.memory.Config} {more : Bool}
    (is : same rows.heap g') (run : fictionet_net.iface.owned.grow_udp heap rows entries cfg = ok (more, rows', entries')) :
    ∃ h, fictionet_net.iface.owned.grow_udp heap { rows with heap := g' } entries cfg =
      ok (more, { rows' with heap := h }, entries') ∧ same rows'.heap h := by
  suffices alike : Follows (fun x x' => ∃ h, x' = (x.1, { x.2.1 with heap := h }, x.2.2) ∧ same x.2.1.heap h)
      (fictionet_net.iface.owned.grow_udp heap rows entries cfg)
      (fictionet_net.iface.owned.grow_udp heap { rows with heap := g' } entries cfg) by
    obtain ⟨_, ran, h, rfl, is⟩ := alike _ run
    exact ⟨h, ran, is⟩
  unfold fictionet_net.iface.owned.grow_udp
  refine .bind (more_alike alike is _) ?_
  rintro ⟨_ | _, _, _⟩ ⟨_, _, _⟩ ⟨rfl, is, rfl⟩
  · exact .done ⟨_, rfl, is⟩
  refine .bind (more_alike alike is _) ?_
  rintro ⟨_ | _, _, _⟩ ⟨_, _, _⟩ ⟨rfl, is, rfl⟩
  · exact .done ⟨_, rfl, is⟩
  refine .bind (udp_row_alike alike is _) ?_
  rintro ⟨_ | _, _⟩ ⟨_, _⟩ ⟨rfl, is⟩
  · exact .done ⟨_, rfl, is⟩
  refine .after fun _ => .after fun pushed => ?_
  cases pushed
  · exact .done ⟨_, rfl, is⟩
  · exact .after fun _ => .after fun _ => .done ⟨_, rfl, is⟩

#print axioms grow_udp_alike

end NetCalls
