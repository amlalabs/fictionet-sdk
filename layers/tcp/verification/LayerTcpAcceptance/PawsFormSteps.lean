import LayerTcpAcceptance.PawsForm
import TcpLayer.Lemmas.Refusals.Rest

/-! # A step on time for `settleForm` is on time for `pawsForm`

A step at the clock keeps the answers due then (`paws_onTime`). A `prepare` that sends nothing has none
due any more at its clock (`paws_onTime_rest`), and a host that asks for no wake has answered them all
(`paws_finished_of_rest`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop TcpLayerTopRefusals

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {c : TcpInit M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv}
  {h h' : List LayerEvSettle} {t : Nat} {now : U64}

theorem GivesRel.dated (given : GivesOf mem laws c s l h) : ArrivalsDated (project l) := by
  obtain ⟨_, rel⟩ := given.base
  exact rel.clock_inv.arrivals_dated

/-- Entries at `t` take segments at `t` or later. -/
private theorem arrivalsFrom_of_at (at_ : (settleFormOf c).At t es) (dated : ArrivalsDated (project es)) :
    ArrivalsFrom t (project es) := by
  induction es with
  | nil => exact fun _ _ _ inside => nomatch inside
  | cons e rest ih =>
    rw [← List.singleton_append, project_append] at dated ⊢
    have later := ih (fun e inside => at_ e (List.mem_cons_of_mem _ inside))
      fun t nm pair x m tx more inside => dated t nm pair x m tx more (List.mem_append_right _ inside)
    have here : ArrivalsFrom t (project [e]) := by
      cases e with
      | base e =>
        refine .of_dated (fun t nm pair x m tx more inside => dated t nm pair x m tx more
          (List.mem_append_left _ inside)) fun e' inside ta time => ?_
        obtain rfl := List.mem_singleton.mp inside
        exact Nat.le_of_eq (at_ (.base e') List.mem_cons_self ta time).symm
      | _ => exact fun _ _ _ inside => nomatch inside
    intro nm y x inside
    rw [toHostLog_append] at inside
    exact (List.mem_append.mp inside).elim (here nm y x) (later nm y x)

private theorem latest_at (at_ : (settleFormOf c).At ((settleFormOf c).clock l now) es) :
    (settleFormOf c).latest (l ++ es) ≤ (settleFormOf c).clock l now := by
  rw [latest_append]
  exact Nat.max_le.mpr ⟨Nat.le_max_right _ _, latest_le_at at_⟩

/-- What is due at the clock after a step at the clock. -/
theorem answersDue_append (given : GivesOf mem laws c s l h) (given' : GivesOf mem laws c s' (l ++ es) h')
    (at_ : (settleFormOf c).At t es) (due : AnswersDue c l t) : AnswersDue c (l ++ es) t := by
  obtain ⟨_, rel⟩ := given.base
  obtain ⟨_, reads, rows, -⟩ := rel.witness
  have dated := given'.dated
  unfold AnswersDue
  rw [project_append] at dated ⊢
  exact due.append reads (cleanStarts rows) (arrivalsFrom_of_at at_ fun t nm pair x m tx more inside =>
    dated t nm pair x m tx more (List.mem_append_right _ inside))

theorem paws_onTime (given : GivesOf mem laws c s l h) (given' : GivesOf mem laws c s' (l ++ es) h')
    (at_ : (settleFormOf c).At ((settleFormOf c).clock l now) es)
    (onTime : OnTime (settleFormOf c) l es ((settleFormOf c).clock l now) ((settleFormOf c).clock l now)) :
    OnTime (pawsForm c) l es ((settleFormOf c).clock l now) ((settleFormOf c).clock l now) := fun before => by
  obtain ⟨settled, due⟩ := (paws_recoverable_iff given (Nat.le_max_right _ _)).mp before
  exact (paws_recoverable_iff given' (latest_at at_)).mpr
    ⟨onTime settled, answersDue_append given given' at_ due⟩

section Rest

variable (given : GivesOf mem laws c s l h) (given' : GivesOf mem laws c s' (l ++ es) h')
  (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))

include given given' prepared

theorem paws_onTime_rest (at_ : (settleFormOf c).At ((settleFormOf c).clock l now) es)
    (onTime : OnTime (settleFormOf c) l es ((settleFormOf c).clock l now + 1) ((settleFormOf c).clock l now)) :
    OnTime (pawsForm c) l es ((settleFormOf c).clock l now + 1) ((settleFormOf c).clock l now) :=
  fun before => by
  obtain ⟨settled, due⟩ := (paws_recoverable_iff given (Nat.le_max_right _ _)).mp before
  refine (paws_recoverable_iff given' (Nat.le_succ_of_le (latest_at at_))).mpr ⟨onTime settled, ?_⟩
  have after := (answersDue_append given given' at_ due).earlier
    (show s'.clock.val ≤ _ by rw [clock_of_given given']; exact latest_at at_)
  obtain ⟨_, rel⟩ := given.base
  obtain ⟨_, rel'⟩ := given'.base
  have clock : (settleFormOf c).clock l now = max s.clock.val (callTime now) := by
    rw [clock_of_given given]; exact Nat.max_comm _ _
  unfold AnswersDue at after ⊢
  rw [project_append] at rel' after ⊢
  rw [clock]
  exact refusalsDue_of_prepared rel prepared rel' after

theorem paws_finished_of_rest {w : U64} (wake : (tcpTakes mem).LayerInst.wake s' = ok w)
    (none_ : w.val = U64.max) (finished : (settleFormOf c).Finished (l ++ es))
    (due : AnswersDue c (l ++ es) ((settleFormOf c).latest (l ++ es))) :
    (pawsForm c).Finished (l ++ es) := by
  refine paws_finished_iff.mpr ⟨finished, ?_⟩
  obtain ⟨_, rel⟩ := given.base
  obtain ⟨_, rel'⟩ := given'.base
  rw [← clock_of_given given'] at due
  unfold AnswersDue at due
  unfold AllAnswered
  rw [project_append] at rel' due ⊢
  exact refusalsAnswered_of_rest rel prepared rel' wake none_ due

end Rest

/-- The host wakes before it is too late to finish the log with every answer. -/
theorem paws_wake (given : GivesOf mem laws c s l h) {w : U64}
    (wake : (tcpTakes mem).LayerInst.wake s = ok w)
    (before : (settleFormOf c).Recoverable l ((settleFormOf c).latest l) → ∀ t,
      ¬ (settleFormOf c).Recoverable l t → w.val ≠ U64.max ∧ w.val < t)
    (recovered : (pawsForm c).Recoverable l ((settleFormOf c).latest l)) (t : Nat)
    (late : ¬ (pawsForm c).Recoverable l t) : w.val ≠ U64.max ∧ w.val < t := by
  by_cases le : (settleFormOf c).latest l ≤ t
  · obtain ⟨settled, due⟩ := (paws_recoverable_iff given (Nat.le_refl _)).mp recovered
    by_cases still : (settleFormOf c).Recoverable l t
    · obtain ⟨_, rel⟩ := given.base
      rw [← clock_of_given given] at due
      exact wake_before_refusals rel wake due fun more =>
        late ((paws_recoverable_iff given le).mpr ⟨still, more⟩)
    · exact before settled t still
  · exact absurd (recovered.mono (Nat.le_of_not_le le)) late

end TcpLayerAcceptance
