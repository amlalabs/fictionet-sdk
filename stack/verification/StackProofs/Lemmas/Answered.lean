import StackProofs.Acceptance.Answered
import StackProofs.Lemmas.OneCall
import StackProofs.Lemmas.TookMem
import LayerRfc.Calls

/-! # The answer each unit handed down got, kept by a layer's calls

What passed neither a request nor a refusal is `Answered`, and so is a list and then another. The log has a unit as
refused exactly when it is a request (`RefusedOnRecord`): one call passes a request with its refusal, or neither
(`OneCall`), and its events took from below just what it passed. -/

open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

variable {E B U W D Bl Ab Rq Ur Rd Rf Q A N : Type}

@[simp] theorem Answered.nil : Answered ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) := trivial

theorem Answered.append {a b : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (first : Answered a) (next : Answered b) :
    Answered (a ++ b) := by
  fun_induction Answered a with
  | case1 _ _ _ ih => exact ih first
  | case2 | case3 => exact first.elim
  | case4 e later _ _ _ ih =>
    rw [List.cons_append]
    unfold Answered
    split <;> grind
  | case5 => exact next

/-- What passed no request and no refusal. -/
theorem Answered.of_none {a : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (asked : ∀ rq, .down (.request rq) ∉ a)
    (refused : ∀ why, .unsent why ∉ a) : Answered a := by
  induction a with
  | nil => trivial
  | cons e later ih =>
    have later_ := ih (fun rq there => asked rq (List.mem_cons_of_mem _ there))
      fun why there => refused why (List.mem_cons_of_mem _ there)
    unfold Answered
    split <;> grind

theorem Answered.of_plain {a : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (each : ∀ e ∈ a, PlainItem e) : Answered a :=
  .of_none (fun _ => each _) fun _ => each _

theorem Answered.of_silent {a : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (came_ : came a = []) (down : downs a = []) :
    Answered a :=
  .of_none (fun rq here => by
    have : Item.request rq ∈ downs a := List.mem_filterMap.mpr ⟨_, here, rfl⟩
    simp [down] at this) fun why here => by
    have := mem_came_never.mpr here
    simp [came_] at this

/-- A request in it was refused. -/
theorem Answered.refused {a : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (each : Answered a) :
    ∀ rq, .down (.request rq) ∈ a → ∃ why, .unsent why ∈ a := by
  fun_induction Answered a <;> grind

/-- A refusal in it is that of a request. -/
theorem Answered.asked {a : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (each : Answered a) :
    ∀ why, .unsent why ∈ a → ∃ rq, .down (.request rq) ∈ a := by
  fun_induction Answered a <;> grind

/-- The log has as many units as were handed down, and has as refused those that are requests, in order. `refusal` tells
the refusals among what comes from below. -/
def RefusedOnRecord (r : Rfc E B U W D) (refusal : B → Bool) (log : List E)
    (events : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop :=
  (downs events).map isRequest = log.flatMap fun e => (r.down e).map fun _ => (r.below e).any refusal

/-- `refusal` holds of the refusals that come from below and of nothing else, and an event that takes one makes one
output down. -/
structure RefusesAlone (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) (refusal : B → Bool) : Prop where
  never : ∀ done why, refusal (rd.below done (.never why)) = true
  record : ∀ done b, refusal (rd.below done (.record b)) = false
  deferred : ∀ t, ∀ b ∈ rd.deferred t, refusal b = false
  failed : ∀ t, ∀ b ∈ rd.failed t, refusal b = false
  waiting : ∀ t, ∀ b ∈ rd.waiting t, refusal b = false
  one : ∀ e, (r.below e).any refusal = true → (r.down e).length = 1

variable {r : Rfc E B U W D} {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
  {refusal : B → Bool}

private theorem plain_took (alone : RefusesAlone r rd refusal) {hs : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (each : ∀ e ∈ hs, PlainItem e) : ∀ done, ∀ b ∈ tookBelow rd done hs, refusal b = false := by
  induction hs with
  | nil => simp [tookBelow]
  | cons e es ih =>
    intro done b inside
    simp only [tookBelow, List.mem_append] at inside
    rcases inside with here | later
    · cases e <;> simp only [List.mem_singleton, List.not_mem_nil, Option.mem_toList] at here
      · exact here ▸ alone.record _ _
      · exact (each _ List.mem_cons_self).elim
      · exact alone.deferred _ _ here
      · exact alone.failed _ _ here
      · exact alone.waiting _ _ here
    · exact ih (fun e there => each e (List.mem_cons_of_mem _ there)) _ b later

/-- Whatever one call adds, the log has it as refused exactly when it is. -/
theorem RefusedOnRecord.grows (alone : RefusesAlone r rd refusal) {l es : List E}
    {h hs : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (before : Kept r rd l h) (after : Kept r rd (l ++ es) (h ++ hs))
    (call : OneCall hs) (told : RefusedOnRecord r refusal l h) : RefusedOnRecord r refusal (l ++ es) (h ++ hs) := by
  obtain ⟨below, -, -, down⟩ := before.step after
  suffices added : RefusedOnRecord r refusal es hs by
    simpa only [RefusedOnRecord, downs_append, List.map_append, List.flatMap_append] using congrArg₂ (· ++ ·) told added
  unfold RefusedOnRecord
  have long : (downs hs).length = (es.flatMap fun e => (r.down e).map fun _ => (r.below e).any refusal).length := by
    simpa [List.length_flatMap] using down.length_eq
  have one (asked : Rd) (handed : downs hs = [.request asked]) (took : ∃ b ∈ tookBelow rd h hs, refusal b = true) :
      (downs hs).map isRequest = es.flatMap fun e => (r.down e).map fun _ => (r.below e).any refusal := by
    obtain ⟨b, here, is⟩ := took
    obtain ⟨e, inside, here⟩ := List.mem_flatMap.mp (below ▸ here)
    have refused : (r.below e).any refusal = true := List.any_eq_true.mpr ⟨b, here, is⟩
    obtain ⟨d, made⟩ := List.length_eq_one_iff.mp (alone.one e refused)
    have there : true ∈ es.flatMap fun e => (r.down e).map fun _ => (r.below e).any refusal :=
      List.mem_flatMap.mpr ⟨e, inside, by simp [made, refused]⟩
    rw [handed] at long ⊢
    obtain ⟨x, alone_⟩ := List.length_eq_one_iff.mp long.symm
    rw [alone_] at there ⊢
    rw [← List.mem_singleton.mp there]; rfl
  cases call with
  | plain each =>
    have none_ : ∀ x ∈ (downs hs).map isRequest, x = false := fun x here => by
      obtain ⟨item, down, rfl⟩ := List.mem_map.mp here
      obtain ⟨e, there, is⟩ := List.mem_filterMap.mp down
      have := each e there
      cases e <;> cases is
      cases item <;> first | rfl | exact this.elim
    have untold : ∀ x ∈ es.flatMap fun e => (r.down e).map fun _ => (r.below e).any refusal,
        x = false := fun x here => by
      obtain ⟨e, inside, there⟩ := List.mem_flatMap.mp here
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp there
      exact List.any_eq_false.mpr fun b took => by
        simp [plain_took alone each h b (below ▸ List.mem_flatMap.mpr ⟨e, inside, took⟩)]
    rw [List.eq_replicate_of_mem none_, List.eq_replicate_of_mem untold, List.length_map, long]
  | refused asked why => exact one asked rfl (by simp [tookBelow, alone.never])
  | handedOn above asked why told => exact one asked rfl (by simp [tookBelow, alone.never])

/-- A packet left alone tells nothing of a unit. -/
theorem RefusedOnRecord.left_alone (alone : RefusesAlone r rd refusal) {l es : List E}
    {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (before : Kept r rd l h) (after : Kept r rd (l ++ es) h)
    (told : RefusedOnRecord r refusal l h) (b : Bl) : RefusedOnRecord r refusal (l ++ es) (h ++ [.offered b]) := by
  have still := told.grows alone (hs := []) before (by simpa using after) (.plain nofun)
  simpa [RefusedOnRecord, downs, Ev.asDown, List.filterMap_cons] using still

end StackAccept
