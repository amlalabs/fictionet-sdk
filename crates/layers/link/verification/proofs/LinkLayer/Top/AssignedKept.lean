import LinkLayer.Lemmas.Progress.OwnTold
import LinkLayer.Top.Form.StartTick
import LinkLayer.Top.StateReads

/-! # An address that Link told IP is assigned stays assigned

While no event of the log asks for the IPv6 address `a` or gives it up (`Spares a`), an assigned `a` stays assigned, and
Link hands up that `a` is assigned only when it is (`assigned_of_runs`). What the caller has to know of the first state is
that no report of `a` still waits for IP there (`EthernetReads.reported` reads that off Link's fields). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerProgress
open _root_.Link.Calls (NdState Up Step)
open _root_.Link.Nd (Ip6)

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l more : List LinkConfigEv} {cs cs' : LinkConfigState} {a : Ip6}

/-- The request for an IPv6 address that an event of the log is, if it is one. -/
def LinkConfigEv.request6 : LinkConfigEv → Option StackBoundary.AddressRequest
  | .normal (.request _ asked _ _) | .directRequest6 _ asked _ _ => some asked
  | _ => none

/-- The event is no request about `a`, and asks for no address that has a lifetime. -/
def Spares (a : Ip6) (e : LinkConfigEv) : Prop :=
  ∀ asked, e.request6 = some asked → match asked with
    | .install b _ _ valid => b ≠ a.toList ∧ valid = none
    | .withdraw b => b ≠ a.toList

/-- The report that `a` is assigned. -/
abbrev toldAssigned (a : Ip6) : Up := .report (.assigned a.toList)

/-- A state in which `a` is assigned if Link has still to tell so. -/
private structure Told (a : Ip6) (n : NdState) : Prop where
  once : OwnNodup n
  untimed : Untimed n
  owed : toldAssigned a ∈ n.owedUp → n.assigned a = true

private theorem notice_assigned {n : NdState} (notice : Notice n (toldAssigned a)) : n.assigned a = true := by
  obtain ⟨b, same, assigned⟩ := notice
  exact Vector.toList_inj.mp same ▸ assigned

private theorem step_told {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (step : Step c q e q') (spares : Spares a (.normal e)) (told : Told a q.nd) :
    Told a q'.nd ∧ (q.nd.assigned a = true → q'.nd.assigned a = true) := by
  by_cases request : ∃ t rq own reports, e = .request t rq own reports
  · obtain ⟨_, asked, _, _, rfl⟩ := request
    have spares := spares asked rfl
    have kept := request_keeps_assigned (a := a) step (fun _ _ _ _ is => by subst is; exact spares.1)
      (fun _ is => by subst is; exact spares)
    exact ⟨⟨step_ownNodup step told.once, request_untimed step (fun _ _ _ _ is => by subst is; exact spares.2) told.untimed,
      fun here => (request_owed step _ here).elim (kept ∘ told.owed) notice_assigned⟩, kept⟩
  · have tells := tells_of_step step fun t rq own reports is => request ⟨t, rq, own, reports, is⟩
    have kept := tells.kept told.once told.untimed a
    exact ⟨⟨step_ownNodup step told.once, tells.untimed told.untimed,
      fun here => (tells.owed _ here).elim (kept ∘ told.owed) notice_assigned⟩, kept⟩

/-- Link hands up only a report that waited. -/
theorem up_owed {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    {report : StackBoundary.AddressReport} (step : Step c q e q') (up : .report report ∈ (_root_.Link.Calls.rfc c₀).up e) :
    .report report ∈ q.nd.owedUp := by
  cases e with
  | station se => cases se <;> simp_all [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
  | up u selected =>
    obtain ⟨_, _, owed, -⟩ := step
    obtain rfl := List.mem_singleton.mp up
    simp [owed]
  | _ => simp_all [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]

private theorem config_step_told {ev : LinkConfigEv} (step : LinkConfigStep c₀ cs ev cs') (spares : Spares a ev)
    (told : Told a cs.state.nd) : Told a cs'.state.nd ∧
      (cs.state.nd.assigned a = true ∨ toldAssigned a ∈ (linkConfigRfc c₀).up ev → cs'.state.nd.assigned a = true) := by
  cases ev with
  | normal e =>
    have ⟨told', kept⟩ := step_told step.1 spares told
    exact ⟨told', fun known => kept (known.elim id fun up => told.owed (up_owed (c₀ := c₀) step.1 up))⟩
  | directAddress4 _ | directRequest6 _ _ _ _ =>
    have ⟨told', kept⟩ := step_told step.1 spares told
    exact ⟨told', fun known => kept (known.resolve_right List.not_mem_nil)⟩
  | directSetIpv4Broadcasts _ | directSetAddress _ => rw [step]; exact ⟨told, (·.resolve_right List.not_mem_nil)⟩
  | directLearn4 _ _ _ => rw [step.2]; exact ⟨told, (·.resolve_right List.not_mem_nil)⟩

/-- **An address assigned before the events `more`, or told assigned in them, is assigned after them**, when none of them is
a request about it. -/
theorem assigned_of_runs (runs : Machines.Rfc.Runs (· = cs) (LinkConfigStep c₀) more cs')
    (once : OwnNodup cs.state.nd) (untimed : Untimed cs.state.nd)
    (owed : toldAssigned a ∈ cs.state.nd.owedUp → cs.state.nd.assigned a = true) (spares : ∀ e ∈ more, Spares a e)
    (known : cs.state.nd.assigned a = true ∨ toldAssigned a ∈ more.flatMap (linkConfigRfc c₀).up) :
    cs'.state.nd.assigned a = true := by
  suffices Told a cs'.state.nd ∧
      (cs.state.nd.assigned a = true ∨ toldAssigned a ∈ more.flatMap (linkConfigRfc c₀).up → cs'.state.nd.assigned a = true)
    from this.2 known
  clear known
  induction runs with
  | nil same => subst same; exact ⟨⟨once, untimed, owed⟩, (·.resolve_right List.not_mem_nil)⟩
  | snoc _ step ih =>
    have ⟨told, kept⟩ := ih fun e here => spares e (List.mem_append_left _ here)
    have ⟨told', kept'⟩ := config_step_told step (spares _ (by simp)) told
    refine ⟨told', fun known => kept' ?_⟩
    rw [List.flatMap_append, List.mem_append, ← or_assoc] at known
    exact known.imp kept (by simp)

/-- A link that only saw time pass owes IP nothing. -/
theorem owedUp_of_only_ticks (ticks : OnlyTicks l)
    (runs : Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) l cs) : cs.state.nd.owedUp = [] := by
  induction runs with
  | nil same => subst same; rfl
  | @snoc _ _ _ e _ step ih =>
    obtain ⟨_, rfl⟩ := ticks e (by simp)
    obtain ⟨⟨-, _, -, after⟩, -⟩ := step
    rw [after]
    exact ih fun e here => ticks e (List.mem_append_left _ here)

end LinkLayerForm
