import IpLayer.Top.Inside.SameHost
import IpLayer.Top.Runs.OneRoute4
import RfcFormLinkWorth.Runs
import StackProofs.Acceptance.Inside
import StackProofs.Top.Glue.PollNetTraceStepQuietEventCore

/-! # `StaysInside` along a growing log

What the events of one step must satisfy at the state the step starts from, so that a log goes on meeting `StaysInside`. An event
that is about no datagram for the link and is not inside the host has nothing to show. A datagram for the link is judged by the
host's own addresses, which no event before it in the step may have changed, and an event inside the host by the loopback setting.
-/

open Aeneas Aeneas.Std
open Machines IpLayerTop IpLayerHost StackAccept
open fictionet_layer_ip (Cidr4)
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : fictionet_layer_ip.Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {ctor : Whole.State → Prop} {bareIp : Prop} {T : Nat} {log es : List IpNativeRoutedEv} {st : IpEvolvedState}

/-- An event of a grown log is one of the new ones, or was there before. -/
private theorem grown {pre post : List IpNativeRoutedEv} {e : IpNativeRoutedEv} (whole : log ++ es = pre ++ e :: post) :
    (∃ made, pre = log ++ made ∧ es = made ++ e :: post) ∨ ∃ rest, log = pre ++ e :: rest := by
  rcases List.append_eq_append_iff.mp whole with later | ⟨rest, rfl, split⟩
  · exact .inl later
  · cases rest with
    | nil => exact .inl ⟨[], by simp, split.symm⟩
    | cons => obtain ⟨rfl, -⟩ := List.cons.inj split; exact .inr ⟨_, rfl⟩

/-- The event gives the link no datagram and is not inside the host. -/
def GivesNothing (c₀ : fictionet_layer_ip.Config) : IpNativeRoutedEv → Prop
  | .inHost .. => False
  | .evolved ev => linkDestinations c₀ ev = []
  | _ => True

/-- The log goes on meeting `StaysInside` by events that say nothing of a datagram, whatever they set. -/
theorem StaysInside.quiet {start : IpEvolvedState → Prop} (was : StaysInside c₀ start bareIp log)
    (quiet : ∀ e ∈ es, GivesNothing c₀ e) : StaysInside c₀ start bareIp (log ++ es) := by
  intro pre e post st' whole ran
  rcases grown whole with ⟨made, -, rfl⟩ | ⟨rest, is⟩
  · have none_ := quiet e (List.mem_append_right _ List.mem_cons_self)
    cases e with
    | inHost => exact none_.elim
    | evolved ev =>
      intro address named
      rw [show linkDestinations c₀ ev = [] from none_] at named
      cases named
    | _ => trivial
  · exact was pre e rest st' is ran

/-- The host keeps its addresses, or the event sets nothing of the stack and is no call that sets whether the link loops back. -/
def KeepsLoopback (c₀ : fictionet_layer_ip.Config) (e : IpNativeRoutedEv) : Prop :=
  movesHost e = false ∨ IpEvSetsNothing e ∧ ∀ on, .setLoopback on ∉ ipNativeRoutedAbove c₀ e

/-- The host after some events of a step at `T` that change no address. -/
private structure Stood (c₀ : fictionet_layer_ip.Config) (T : Nat) (st st' : IpEvolvedState) : Prop where
  loopback : st'.q.loopback = st.q.loopback
  self : ∀ now address, st'.ToSelf c₀ now address ↔ st.ToSelf c₀ now address
  clock : st'.q.aged = st.q.aged ∨ st'.q.aged = T

private theorem Stood.after {before : IpEvolvedState} (same : Stood c₀ T st before) {st' : IpEvolvedState}
    (run : Rfc.Runs (· = before) (IpNativeRoutedStep c₀) es st') (quiet : ∀ e ∈ es, movesHost e = false)
    (at_ : ∀ e ∈ es, ∀ t, ipNativeRoutedTime c₀ e = some t → t = T) : Stood c₀ T st st' := by
  induction run with
  | nil is => exact is ▸ same
  | @snoc log _ _ e _ step ih =>
    have last : e ∈ log ++ [e] := List.mem_append_right log (List.mem_singleton_self e)
    have was := ih (fun e inside => quiet e (List.mem_append_left _ inside)) fun e inside => at_ e (List.mem_append_left _ inside)
    have next := step.same_host (quiet e last)
    exact ⟨next.loopback.trans was.loopback, fun now address => (next.self now address).trans (was.self now address),
      next.clock.elim (fun stands => stands ▸ was.clock) fun time => .inr (at_ e last _ time)⟩

private theorem loopback_stays {before : IpEvolvedState} {st' : IpEvolvedState}
    (run : Rfc.Runs (· = before) (IpNativeRoutedStep c₀) es st') (still : ∀ e ∈ es, KeepsLoopback c₀ e) :
    st'.q.loopback = before.q.loopback := by
  induction run with
  | nil is => rw [is]
  | @snoc log _ _ e _ step ih =>
    have last := still e (List.mem_append_right log (List.mem_singleton_self e))
    exact (last.elim (fun quiet => (step.same_host quiet).loopback) fun last => step.same_loopback last.1.1 last.1.2 last.2).trans
        (ih fun e inside => still e (List.mem_append_left _ inside))

/-- **The log goes on meeting `StaysInside` by a step.** A datagram for the link goes to no address of the host's own, whether the
host's clock is still where it was or is at `T` (`leaves`), and the device brings no packet back where one stays inside (`inside`).
-/
theorem StaysInside.grow (was : StaysInside c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ fun _ => True) bareIp log)
    (run : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st)
    (at_ : ∀ e ∈ es, ∀ t, ipNativeRoutedTime c₀ e = some t → t = T)
    (inside : ∀ e ∈ es, insideOnly e = true → ¬ (bareIp ∧ st.q.loopback = true) ∧ ∀ e' ∈ es, KeepsLoopback c₀ e')
    (leaves : ∀ pre ev post, es = pre ++ .evolved ev :: post → ∀ address ∈ linkDestinations c₀ ev,
      (∀ e' ∈ pre, movesHost e' = false) ∧ ∀ t, t = st.q.aged ∨ t = T → ¬ st.Keeps c₀ bareIp t address) :
    StaysInside c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ fun _ => True) bareIp (log ++ es) := by
  intro pre e post st' whole ran
  rcases grown whole with ⟨made, rfl, rfl⟩ | ⟨rest, is⟩
  · obtain ⟨before, first, then_⟩ := Link.Calls.Logs.runs_split ran
    obtain ⟨loopback, self⟩ := same_inside run first
    cases e with
    | inHost =>
      obtain ⟨apart, still⟩ := inside _ (List.mem_append_right _ List.mem_cons_self) rfl
      rwa [loopback_stays then_ fun e here => still e (List.mem_append_left _ here), ← loopback]
    | evolved ev =>
      rintro address named ⟨apart, keeps⟩
      obtain ⟨quiet, goes⟩ := leaves made ev post rfl address named
      have stood : Stood c₀ T st st' := Stood.after
        ⟨loopback.symm, fun now address => (self now address).symm, .inl (ipNativeRoutedRuns_places_det first run).aged⟩ then_ quiet
        fun e inside => at_ e (List.mem_append_left _ inside)
      refine goes _ ?_ ⟨stood.loopback ▸ apart, (stood.self _ _).mp keeps⟩
      cases time : ipEvolvedTime c₀ ev with
      | none => exact stood.clock
      | some t => exact .inr (at_ (.evolved ev) (List.mem_append_right _ List.mem_cons_self) t time)
    | _ => trivial
  · exact was pre e rest st' is ran

#print axioms StaysInside.quiet
#print axioms StaysInside.grow

end StackGlue.Poll
