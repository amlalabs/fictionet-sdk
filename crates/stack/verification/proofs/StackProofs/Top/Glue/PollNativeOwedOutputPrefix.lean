import StackProofs.Top.Glue.PollNativeOwedOutputContract
import StackProofs.Top.Glue.PollNativeRouteCacheCleanRel
import StackProofs.Top.Glue.PollUdpColdWildcardManyIngressLower

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerTop FictionetSpec.Ip.Host Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}
variable {cfg : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
variable {six : StartSix} {ctor : Whole.State → Prop}

private theorem forall₂_suffix {X Y : Type} {rel : X → Y → Prop}
    {left right : List X} {left' right' : List Y}
    (earlier : List.Forall₂ rel left left') (run : List.Forall₂ rel (left ++ right) (left' ++ right')) :
    List.Forall₂ rel right right' := by
  induction earlier with
  | nil => exact run
  | cons _ _ ih =>
    cases run with
    | cons _ tail => exact ih tail

private theorem forall₂_get_right {X Y : Type} {rel : X → Y → Prop}
    {left : List X} {right : List Y} {y : Y}
    (run : List.Forall₂ rel left right) (member : y ∈ right) :
    ∃ x ∈ left, rel x y := by
  induction run with
  | nil => cases member
  | cons head _ ih =>
    rcases List.mem_cons.mp member with rfl | inTail
    · exact ⟨_, List.mem_cons_self .., head⟩
    · obtain ⟨x, found, relation⟩ := ih inTail
      exact ⟨x, List.mem_cons_of_mem _ found, relation⟩

theorem IpNativeOwedOutputsValid.append_without_output
    {log extra : List IpNativeRoutedEv}
    (prior : IpNativeOwedOutputsValid cfg e4 g4 g6 six log)
    (quiet : ∀ clock frame, .evolved (.configuredOut clock frame) ∉ extra) :
    IpNativeOwedOutputsValid cfg e4 g4 g6 six (log ++ extra) := by
  induction extra using List.reverseRecOn with
  | nil => simpa using prior
  | append_singleton earlier event ih =>
    have first := ih fun clock frame found => quiet clock frame (List.mem_append_left _ found)
    rw [← List.append_assoc]
    exact first.snoc fun clock frame eq =>
      (quiet clock frame (List.mem_append_right _ (by simpa only [List.mem_singleton] using eq.symm))).elim

/-- A native extension with no lower packet units cannot extend the native
IP log with an owed output. Both kept projections identify the same suffix. -/
theorem IpNativeOwedOutputsValid.append_of_no_unit
    {before after : StackDriven.IpState im} {log extra : List IpNativeRoutedEv} {h delta : List IpEv}
    (prior : IpNativeOwedOutputsValid cfg e4 g4 g6 six log)
    (early : IpNativeUnifiedRel cfg e4 g4 g6 six ctor before log h)
    (late : IpNativeUnifiedRel cfg e4 g4 g6 six ctor after (log ++ extra) (h ++ delta))
    (quiet : IpEvDeltaNoUnit delta) :
    IpNativeOwedOutputsValid cfg e4 g4 g6 six (log ++ extra) := by
  apply prior.append_without_output
  intro clock frame occurred
  have beforeDown := early.kept.down
  have afterDown := late.kept.down
  change List.Forall₂ RfcFormIpReading.ipReading.down (downs h) (log.flatMap (ipNativeRoutedDown cfg)) at beforeDown
  change List.Forall₂ RfcFormIpReading.ipReading.down (downs (h ++ delta))
    ((log ++ extra).flatMap (ipNativeRoutedDown cfg)) at afterDown
  rw [downs_append, List.flatMap_append] at afterDown
  have observed := forall₂_suffix beforeDown afterDown
  have frameInSuffix : Whole.Down.frame frame ∈ extra.flatMap (ipNativeRoutedDown cfg) :=
    List.mem_flatMap.mpr ⟨_, occurred, by simp [ipNativeRoutedDown, ipEvolvedDown]⟩
  obtain ⟨native, read, exactFrame⟩ := forall₂_get_right observed frameInSuffix
  exact ipReading_down_no_frame_of_delta quiet native read _ exactFrame ⟨frame, rfl⟩

theorem IpEvDeltaNoUnit.append {first next : List IpEv}
    (a : IpEvDeltaNoUnit first) (b : IpEvDeltaNoUnit next) : IpEvDeltaNoUnit (first ++ next) := by
  intro event found
  exact (List.mem_append.mp found).elim (a event) (b event)

end StackGlue.Poll
