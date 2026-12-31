import UdpLayer.Top.Join.ReportPullForm

/-! # The addressed report pull read back as the pinned form

A log of `udpPullForm` without its request markers is one of `Udp.Host.formWithResolution`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

private def projSumInl {α β : Type} : Sum α β → Option α
  | .inl a => some a
  | .inr _ => none

private theorem projectUdpHistory_singleton (ev : UdpPullHistoryItem) :
    projectUdpHistory [ev] = (projectUdpHistoryItem ev).toList := by
  cases ev with
  | up t | lost t => cases t with | record _ | never _ => rfl | answer a => cases a with | inl _ => rfl | inr p => rcases p with (_ | _ | _) | _ <;> rfl
  | above w => cases w with | call q => cases q <;> rfl | unit | request | refusal => rfl
  | below | offered | unsent | down | deferred | released | failedUp | failed | resolving | waiting => rfl

private theorem tookBelow_project_udp (past rest : List UdpPullHistoryItem) :
    tookBelow Udp.Host.udpResolutionReading (projectUdpHistory past) (projectUdpHistory rest) =
      tookBelow udpPullReading past rest := by
  induction rest generalizing past with
  | nil => rfl
  | cons ev tl ih =>
    have hstep : projectUdpHistory (past ++ [ev]) = projectUdpHistory past ++ (projectUdpHistoryItem ev).toList := by
      rw [projectUdpHistory_append, projectUdpHistory_singleton]
    rw [show ev :: tl = [ev] ++ tl from rfl, projectUdpHistory_append, projectUdpHistory_singleton]
    cases ev with
    | below _ | unsent _ =>
      dsimp only [projectUdpHistoryItem, Option.toList, List.singleton_append, tookBelow] at hstep ⊢
      rw [(projectUdpHistory_projects _).downs, ← hstep, ih]; rfl
    | deferred _ | failed _ | waiting _ =>
      dsimp only [projectUdpHistoryItem, Option.toList, List.singleton_append, tookBelow] at hstep ⊢; rw [← hstep, ih]; rfl
    | up t => cases hpt : projectUdpTold t with
      | none => dsimp only [projectUdpHistoryItem] at hstep ⊢; rw [hpt] at hstep ⊢; dsimp only [Option.map, Option.toList, List.nil_append, tookBelow] at hstep ⊢; rw [List.append_nil] at hstep; rw [← hstep]; exact ih _
      | some _ => dsimp only [projectUdpHistoryItem] at hstep ⊢; rw [hpt] at hstep ⊢; dsimp only [Option.map, Option.toList, List.singleton_append, tookBelow] at hstep ⊢; rw [← hstep]; exact ih _
    | lost t => cases hpt : projectUdpTold t with
      | none => dsimp only [projectUdpHistoryItem] at hstep ⊢; rw [hpt] at hstep ⊢; dsimp only [Option.map, Option.toList, List.nil_append, tookBelow] at hstep ⊢; rw [List.append_nil] at hstep; rw [← hstep]; exact ih _
      | some _ => dsimp only [projectUdpHistoryItem] at hstep ⊢; rw [hpt] at hstep ⊢; dsimp only [Option.map, Option.toList, List.singleton_append, tookBelow] at hstep ⊢; rw [← hstep]; exact ih _
    | above w => cases w with
      | call q => cases q with
        | inl _ => dsimp only [projectUdpHistoryItem, Option.toList, List.singleton_append, tookBelow] at hstep ⊢; rw [← hstep]; exact ih _
        | inr _ => dsimp only [projectUdpHistoryItem, Option.toList, List.nil_append, tookBelow] at hstep ⊢; rw [List.append_nil] at hstep; rw [← hstep]; exact ih _
      | unit _ _ | request _ | refusal _ => dsimp only [projectUdpHistoryItem, Option.toList, List.singleton_append, tookBelow] at hstep ⊢; rw [← hstep]; exact ih _
    | offered _ | down _ | released | failedUp _ | resolving _ =>
      dsimp only [projectUdpHistoryItem, Option.toList, List.singleton_append, tookBelow] at hstep ⊢; rw [← hstep]; exact ih _

private theorem tookAbove_project_udp (past rest : List UdpPullHistoryItem) :
    (tookAbove udpPullReading past rest).filterMap projSumInl =
      tookAbove Udp.Host.udpResolutionReading (projectUdpHistory past) (projectUdpHistory rest) := by
  induction rest generalizing past with
  | nil => rfl
  | cons ev tl ih =>
    have hstep : projectUdpHistory (past ++ [ev]) = projectUdpHistory past ++ (projectUdpHistoryItem ev).toList := by
      rw [projectUdpHistory_append, projectUdpHistory_singleton]
    rw [show ev :: tl = [ev] ++ tl from rfl, projectUdpHistory_append, projectUdpHistory_singleton]
    cases ev with
    | above w => cases w with
      | unit rq _ | request rq => cases rq
      | call q => cases q with
        | inl _ =>
          dsimp only [projectUdpHistoryItem, Option.toList, List.singleton_append, tookAbove, List.filterMap_cons, udpPullReading, projSumInl] at hstep ⊢
          congr 1
          · congr 1
            exact (projectUdpHistory_projects past).ups.symm
          · rw [← hstep]; exact ih _
        | inr _ => dsimp only [projectUdpHistoryItem, Option.toList, List.nil_append, tookAbove, List.filterMap_cons, udpPullReading, projSumInl] at hstep ⊢; rw [List.append_nil] at hstep; rw [← hstep]; exact ih _
      | refusal _ =>
        dsimp only [projectUdpHistoryItem, Option.toList, List.singleton_append, tookAbove, List.filterMap_cons, udpPullReading, projSumInl] at hstep ⊢
        refine congrArg₂ List.cons (congrArg (fun u => Udp.Host.udpResolutionReading.above u _) ?_) (by rw [← hstep]; exact ih _)
        exact (projectUdpHistory_projects past).ups.symm
    | up t => cases hpt : projectUdpTold t with
      | none => dsimp only [projectUdpHistoryItem] at hstep ⊢; rw [hpt] at hstep ⊢; dsimp only [Option.map, Option.toList, List.nil_append, tookAbove] at hstep ⊢; rw [List.append_nil] at hstep; rw [← hstep]; exact ih _
      | some _ => dsimp only [projectUdpHistoryItem] at hstep ⊢; rw [hpt] at hstep ⊢; dsimp only [Option.map, Option.toList, List.singleton_append, tookAbove] at hstep ⊢; rw [← hstep]; exact ih _
    | lost t => cases hpt : projectUdpTold t with
      | none => dsimp only [projectUdpHistoryItem] at hstep ⊢; rw [hpt] at hstep ⊢; dsimp only [Option.map, Option.toList, List.nil_append, tookAbove] at hstep ⊢; rw [List.append_nil] at hstep; rw [← hstep]; exact ih _
      | some _ => dsimp only [projectUdpHistoryItem] at hstep ⊢; rw [hpt] at hstep ⊢; dsimp only [Option.map, Option.toList, List.singleton_append, tookAbove] at hstep ⊢; rw [← hstep]; exact ih _
    | below _ | offered _ | unsent _ | down _ | deferred _ | released | failedUp _ | failed _ | resolving _ | waiting _ =>
      dsimp only [projectUdpHistoryItem, Option.toList, List.singleton_append, tookAbove] at hstep ⊢; rw [← hstep]; exact ih _

private theorem forall₂_project_udp_up :
    ∀ {xs : List (Told Ab UdpPullAnswer Nr)} {ys : List (Sum (Udp.Host.Up Msg) UdpSaid)},
      List.Forall₂ udpPullReading.up xs ys →
      List.Forall₂ Udp.Host.udpResolutionReading.up (xs.filterMap projectUdpTold) (ys.filterMap projSumInl)
  | [], [], .nil => .nil
  | x :: xs, y :: ys, .cons hxy hrest => by
    cases y with
    | inl u => cases x with
      | record _ | never _ => exact .cons hxy (forall₂_project_udp_up hrest)
      | answer a => cases a with
        | inl _ => exact .cons hxy (forall₂_project_udp_up hrest)
        | inr p => rcases p with (_ | _ | _) | _ <;> first | exact .cons hxy (forall₂_project_udp_up hrest) | cases hxy
    | inr b => cases x with
      | record _ | never _ => cases hxy
      | answer a => cases a with
        | inl _ => cases hxy
        | inr p =>
          rcases p with (_ | _ | _) | _ <;> first
          | cases hxy; done
          | simp only [List.filterMap_cons, projectUdpTold, projSumInl]; exact forall₂_project_udp_up hrest

/-- Project `Kept (udpPullForm facts)` down to `Kept (formWithResolution Msg facts)`. -/
theorem kept_project_udp_pull {facts : Udp.Host.Facts}
    {l₀ : List UdpPullEvent} {h : List UdpPullHistoryItem}
    (hKept : Kept (udpPullForm facts) udpPullReading l₀ h) :
    Kept (Udp.Host.formWithResolution Msg facts) Udp.Host.udpResolutionReading
      (udpPullLog l₀) (projectUdpHistory h) := by
  have hBelow : ∀ ls : List UdpPullEvent, (udpPullLog ls).flatMap (Udp.Host.formWithResolution Msg facts).below =
      ls.flatMap (udpPullForm facts).below := fun ls => by
    induction ls with
    | nil => rfl
    | cons e tl ih => cases e with
      | base ev => rw [show udpPullLog (.base ev :: tl) = ev :: udpPullLog tl from rfl, List.flatMap_cons, List.flatMap_cons, ih]; rfl
      | reportPull o => rw [show udpPullLog (.reportPull o :: tl) = udpPullLog tl from rfl, List.flatMap_cons, show (udpPullForm facts).below (.reportPull o) = [] from rfl, List.nil_append, ih]
  have hAbove : ∀ ls : List UdpPullEvent, (ls.flatMap (udpPullForm facts).above).filterMap projSumInl =
      (udpPullLog ls).flatMap (Udp.Host.formWithResolution Msg facts).above := fun ls => by
    induction ls with
    | nil => rfl
    | cons e tl ih => cases e with
      | base ev =>
        rw [show udpPullLog (.base ev :: tl) = ev :: udpPullLog tl from rfl, List.flatMap_cons, List.flatMap_cons,
            List.filterMap_append, ih, show (udpPullForm facts).above (.base ev) = ((Udp.Host.formWithResolution Msg facts).above ev).map Sum.inl from rfl,
            List.filterMap_map]
        have hf : (@projSumInl Udp.Host.Call UdpAsk) ∘ Sum.inl = some := rfl
        rw [hf, List.filterMap_some]
      | reportPull o =>
        rw [show udpPullLog (.reportPull o :: tl) = udpPullLog tl from rfl, List.flatMap_cons,
            show (udpPullForm facts).above (.reportPull o) = [.inr .report] from rfl, List.singleton_append,
            List.filterMap_cons, show projSumInl (.inr .report : Sum Udp.Host.Call UdpAsk) = none from rfl, ih]
  have hUp : ∀ ls : List UdpPullEvent, ((udpPullForm facts).madeUp ls).filterMap projSumInl =
      (Udp.Host.formWithResolution Msg facts).madeUp (udpPullLog ls) := fun ls => by
    induction ls with
    | nil => rfl
    | cons e tl ih => cases e with
      | base ev =>
        change (((udpPullForm facts).up (.base ev) ++ (udpPullForm facts).madeUp tl).filterMap projSumInl) = _
        rw [show udpPullLog (.base ev :: tl) = ev :: udpPullLog tl from rfl, List.filterMap_append, ih]
        change ((((Udp.Host.formWithResolution Msg facts).up ev).map Sum.inl).filterMap projSumInl) ++ _ = _
        rw [List.filterMap_map]; have hf : (@projSumInl (Udp.Host.Up Msg) UdpSaid) ∘ Sum.inl = some := rfl; rw [hf, List.filterMap_some]; rfl
      | reportPull o =>
        change (((udpPullForm facts).up (.reportPull o) ++ (udpPullForm facts).madeUp tl).filterMap projSumInl) = _
        rw [show udpPullLog (.reportPull o :: tl) = udpPullLog tl from rfl]
        cases o with
        | none => rw [show (udpPullForm facts).up (.reportPull none) = [] from rfl, List.nil_append, ih]
        | some b => rw [show (udpPullForm facts).up (.reportPull (some b)) = [.inr (.noReport b)] from rfl, List.singleton_append, List.filterMap_cons, show projSumInl (.inr (.noReport b) : Sum (Udp.Host.Up Msg) UdpSaid) = none from rfl, ih]
  have hDown : ∀ ls : List UdpPullEvent, (udpPullLog ls).flatMap (Udp.Host.formWithResolution Msg facts).down =
      ls.flatMap (udpPullForm facts).down := fun ls => by
    induction ls with
    | nil => rfl
    | cons e tl ih => cases e with
      | base ev => rw [show udpPullLog (.base ev :: tl) = ev :: udpPullLog tl from rfl, List.flatMap_cons, List.flatMap_cons, ih]; rfl
      | reportPull o => rw [show udpPullLog (.reportPull o :: tl) = udpPullLog tl from rfl, List.flatMap_cons, show (udpPullForm facts).down (.reportPull o) = [] from rfl, List.nil_append, ih]
  refine ⟨hKept.allowed, ?_, ?_, ?_, ?_⟩
  · rw [hBelow, hKept.below, ← tookBelow_project_udp [] h]; rfl
  · rw [← hAbove, hKept.above, tookAbove_project_udp [] h]; rfl
  · rw [(projectUdpHistory_projects _).ups, ← hUp]; exact forall₂_project_udp_up hKept.up
  · rw [(projectUdpHistory_projects _).downs]; change List.Forall₂ Udp.Host.udpResolutionReading.down (downs h)
      ((udpPullLog l₀).flatMap (Udp.Host.formWithResolution Msg facts).down); rw [hDown]; exact hKept.down

end UdpLayerTop
