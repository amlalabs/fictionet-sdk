import LinkLayer.Top.Mtu.Ipv6Up
import LinkLayer.Top.Form.Rule

/-! # Link hands a packet up only after a frame came

What Link holds back for IP (`owedUp`) are reports, parameters and failed next hops, never a packet: no event
adds one. So a packet goes up in the event that takes its frame. -/

open Machines Machines.Calls Aeneas.Std

set_option autoImplicit false

namespace LinkLayerForm

open _root_.Link.Calls

/-- No packet waits for IP. -/
def NoPacketOwed (n : NdState) : Prop := ∀ x, Up.ip x ∉ n.owedUp

variable {n n' : NdState} {c : Config}

@[local grind =] private theorem push_mem (cap : Option Nat) (reports : List StackBoundary.AddressReport) (owed : List Up) (x) :
    Up.ip x ∈ pushOwedUp cap owed (reports.map Up.report) ↔ Up.ip x ∈ owed := by
  unfold pushOwedUp; split <;> simp

@[local simp, local grind =] private theorem setEntry_owed (t a e confirmed) : (n.setEntry t a e confirmed).owedUp = n.owedUp := rfl

@[local simp, local grind =] private theorem setObservedEntry_owed (t a e confirmed) :
    (n.setObservedEntry t a e confirmed).owedUp = n.owedUp := rfl

@[local simp, local grind =] private theorem act_mem (a acts cap x) : Up.ip x ∈ (n.act a acts cap).owedUp ↔ Up.ip x ∈ n.owedUp := by
  unfold NdState.act pushOwedUp; split_ifs <;> simp

@[local grind =] private theorem tell_mem (cap d x) : Up.ip x ∈ (n.tell cap d).owedUp ↔ Up.ip x ∈ n.owedUp := by
  unfold NdState.tell; split <;> simp

@[local grind =] private theorem afterNud_mem (t a ev router x) :
    Up.ip x ∈ (n.afterNud c t a ev router).owedUp ↔ Up.ip x ∈ n.owedUp := by
  unfold NdState.afterNud NdState.passedNud NdState.applyNud
  grind

private theorem changed_mem {cap d} (changed : n.RoutersChanged cap d n') (x) :
    Up.ip x ∈ n'.owedUp ↔ Up.ip x ∈ n.owedUp := by
  grind [NdState.RoutersChanged]
local grind_pattern changed_mem => n.RoutersChanged cap d n', Up.ip x ∈ n'.owedUp

private theorem ends_mem {a v} (ends : n.Ends c a v n') (x) : Up.ip x ∈ n'.owedUp ↔ Up.ip x ∈ n.owedUp := by
  obtain ⟨_, _, _, rfl⟩ := ends; exact push_mem ..
local grind_pattern ends_mem => n.Ends c a v n', Up.ip x ∈ n'.owedUp

@[local grind =] private theorem observe_mem (t a e declined) : (n.observe t a e declined).owedUp = n.owedUp := by
  cases declined <;> rfl

private theorem accepts_mem {t ip icmp body os declined selected} (accepts : Accepts c n t ip icmp body os n' declined selected)
    (x) : Up.ip x ∈ n'.owedUp ↔ Up.ip x ∈ n.owedUp := by
  unfold Accepts NdState.WithObservation at accepts
  cases body with
  | ns target =>
    dsimp only at accepts
    repeat' split at accepts
    all_goals grind [NdState.setTest]
  | na router solicited override target =>
    dsimp only at accepts
    repeat' split at accepts
    all_goals grind
  | ra hop managed other lifetime reachable retrans =>
    obtain ⟨_, _, -, -, -, accepts⟩ := accepts
    dsimp only at accepts
    grind
  | redirect target destination => obtain ⟨-, rfl⟩ := accepts; simp [observe_mem]
  | rs => split at accepts <;> grind

/-- No event has a packet wait for IP. -/
theorem step_no_packet_owed {q q' : State} {e : Ev} (step : Step c q e q') (none_ : NoPacketOwed q.nd) :
    NoPacketOwed q'.nd := by
  intro x here
  refine none_ x ?_
  cases e with
  | nd b f t ip icmp out disables declined router =>
    obtain ⟨-, -, -, -, -, m, -, step⟩ := step
    cases out with
    | accept body os =>
      obtain ⟨_, accepts, -, rfl⟩ := step
      exact (accepts_mem accepts x).1 here
    | _ => grind [State.at]
  | arpResolutionFailed => obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := step; simpa using here
  | dadEnd => obtain ⟨-, _, -, -, _, _, ends, -, rfl⟩ := step; exact (ends_mem ends x).1 here
  | nud => obtain ⟨-, -, -, _, -, -, rfl⟩ := step; exact (afterNud_mem ..).1 here
  | resolve => obtain ⟨-, -, -, -, -, -, -, -, -, _, -, rfl⟩ := step; simpa using here
  | send6 =>
    obtain ⟨-, -, -, -, -, -, -, -, _, -, step⟩ := step
    dsimp only at step
    split_ifs at step <;> first
      | (subst step; exact here)
      | (obtain ⟨_, _, -, -, -, -, rfl⟩ := step; simpa using here)
  | evict t claim =>
    obtain ⟨-, -, -, -, _, -, step⟩ := step
    cases claim with
    | peer => obtain ⟨_, -, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ := step <;> exact here
    | send => obtain ⟨_, -, -, -, -, rfl⟩ | ⟨_, -, -, -, rfl⟩ := step <;> simpa using here
    | router => obtain ⟨_, -, -, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨-, -, rfl⟩ := step <;> simpa using here
  | collectRouter => obtain ⟨-, -, _, -, _, changed, rfl⟩ := step; exact (changed_mem changed x).1 here
  | routerExpires => obtain ⟨-, _, -, -, _, -, _, changed, rfl⟩ := step; exact (changed_mem changed x).1 here
  | age => obtain ⟨-, -, _, -, rfl⟩ := step; exact (push_mem ..).1 here
  | request =>
    obtain ⟨-, _, -, ⟨-, -, -, rfl⟩ | ⟨-, -, _, -, -, rfl⟩⟩ := step
    · exact here
    · dsimp only at here; split_ifs at here <;> simpa using here
  | confirm =>
    obtain ⟨-, _, -, ⟨_, -, rfl⟩ | ⟨-, rfl⟩⟩ := step
    · simpa using here
    · exact here
  | up =>
    obtain ⟨pre, post, owed, step⟩ := step
    have kept : Up.ip x ∈ pre ++ post → Up.ip x ∈ q.nd.owedUp := by rw [owed]; simp only [List.mem_append]; grind
    dsimp only at step
    split_ifs at step
    · obtain ⟨-, rfl⟩ := step; exact kept here
    · obtain ⟨-, rfl⟩ := step; exact kept ((tell_mem ..).1 here)
    · subst step; exact kept here
  | address4 rq => cases rq <;> simp only [Step] at step <;> grind
  | deviceRefusedOwn f dropped =>
    cases dropped <;> simp only [Step, StepOwn] at step <;> (try casesm* _ ∧ _, ∃ _, _) <;> subst_vars <;> exact here
  | _ => simp only [Step] at step; try casesm* _ ∧ _, ∃ _, _
         subst_vars; exact here

/-- A packet goes up in the event that takes its frame. -/
theorem packet_up_takes_frame {q q' : State} {e : Ev} (step : Step c q e q') (none_ : NoPacketOwed q.nd)
    {x} (up : Up.ip x ∈ (rfc c).up e) : ∃ frame, .frame frame ∈ (rfc c).below e := by
  cases e with
  | station se => cases se <;> simp_all [rfc, Rfc.ofSteps]
  | up u selected =>
    obtain ⟨_, _, owed, -⟩ := step
    obtain rfl := List.mem_singleton.mp up
    exact (none_ x (by simp [owed])).elim
  | _ => simp_all [rfc, Rfc.ofSteps]

private theorem runs_no_packet_owed {log : List LinkConfigEv} {cs : LinkConfigState}
    (run : Machines.Rfc.Runs (fun x => x = linkConfigInit c) (LinkConfigStep c) log cs) : NoPacketOwed cs.state.nd := by
  induction run with
  | nil start => subst start; exact fun _ here => nomatch here
  | @snoc _ _ _ e _ step ih =>
    cases e with
    | normal _ | directAddress4 _ | directRequest6 _ _ _ _ => exact step_no_packet_owed step.1 ih
    | directSetIpv4Broadcasts _ | directSetAddress _ => rw [step]; exact ih
    | directLearn4 _ _ _ => rw [step.2]; exact ih

private theorem frame_came {b : _root_.Link.Bytes} {crossed : LinkMtu.Crossed} : ∀ {done},
    .frame b ∈ tookBelow linkReading done crossed → ∃ w, .below w ∈ crossed := by
  induction crossed with
  | nil => intro _ took; cases took
  | cons e _ ih =>
    intro done took
    rcases List.mem_append.mp took with first | later
    · cases e with
      | below w => exact ⟨w, List.mem_cons_self⟩
      | _ => simp [linkReading] at first
    · obtain ⟨w, inside⟩ := ih later
      exact ⟨w, List.mem_cons_of_mem _ inside⟩

/-- Link handed a packet up, so a frame came. -/
theorem packet_up_frame_came {log : List LinkConfigEv} {crossed : LinkMtu.Crossed}
    (kept : Kept (linkConfigRfc c) linkReading log crossed) {packet}
    (up : .up (.record (.Packet packet)) ∈ crossed) : ∃ w, .below w ∈ crossed := by
  obtain ⟨_, run⟩ := kept.allowed
  obtain ⟨_, made, is⟩ := LinkMtu.forall₂_mem_left kept.up (List.mem_filterMap.mpr ⟨_, up, rfl⟩)
  cases is
  obtain ⟨e, inside, made⟩ := List.mem_flatMap.mp made
  obtain ⟨_, _, _, before, step⟩ := LinkMtu.runs_mem run inside
  cases e with
  | normal e =>
    have made : ∃ x, Up.ip x ∈ (rfc c).up e := by cases packet <;> exact ⟨_, made⟩
    obtain ⟨b, came⟩ := packet_up_takes_frame step.1 (runs_no_packet_owed before) made.choose_spec
    exact frame_came (kept.below ▸ List.mem_flatMap.mpr ⟨_, inside, came⟩)
  | _ => cases made

#print axioms packet_up_frame_came

end LinkLayerForm
