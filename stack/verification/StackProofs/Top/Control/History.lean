import StackProofs.Top.Control.Judged6

/-! # A record in which every event about a covered IPv6 packet is explained

`Controlled c₀ start l st`: when every event of the record `l` is covered (`CoveredEvent`), the record is a
`ControlRun` to `st`. `Covered6` names the IPv6 packets that are not covered. -/

open Aeneas.Std
open fictionet_layer_ip
open FictionetSpec.Ip.Host
open IpLayerTop StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {start : IpEvolvedState → Prop} {l es : List IpNativeRoutedEv} {st st' : IpEvolvedState}

/-- An event that reads a request of the transport's is about no packet to be judged. -/
theorem unjudged_of_request {e : IpNativeRoutedEv} {rq : Whole.SendRequest}
    (above : ipNativeRoutedAbove c₀ e = [.request rq]) : [e].all unjudged = true := by
  rw [List.all_cons, List.all_nil, Bool.and_true]
  cases e with
  | evolved e =>
    cases e with
    | normal ev | routed ev | taken ev | routedWrap4 ev | routedWrap6 ev | configuredReconfig6 ev =>
      cases ev <;> first | rfl | cases above
    | _ => rfl
  | _ => rfl

/-- A record in which every event is explained stays one behind events about no packet to be judged. -/
theorem controlRun_unjudged (before : ControlRun c₀ start l st)
    (more : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st') (about : es.all unjudged = true) :
    ControlRun c₀ start (l ++ es) st' :=
  controlRun_append before more fun done e later a b split _ step =>
    controlled_plain step (plain_of_unjudged (List.all_eq_true.mp about e (by
      rw [split]; exact List.mem_append_right _ List.mem_cons_self)))

/-- When every event of the record is covered, every event of it is explained. -/
def Controlled (c₀ : Config) (start : IpEvolvedState → Prop) (l : List IpNativeRoutedEv) (st : IpEvolvedState) : Prop :=
  (∀ e ∈ l, CoveredEvent c₀ e) → ControlRun c₀ start l st

/-- The record grows by events that a record in which every event is explained may grow by. -/
theorem Controlled.longer (before : Controlled c₀ start l st)
    (grows : ControlRun c₀ start l st → ControlRun c₀ start (l ++ es) st') : Controlled c₀ start (l ++ es) st' :=
  fun covered => grows (before fun e inside => covered e (List.mem_append_left _ inside))

/-- The record grows by a run of the rules about no packet to be judged. -/
theorem Controlled.after (before : Controlled c₀ start l st)
    (more : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st') (about : es.all unjudged = true := by rfl) :
    Controlled c₀ start (l ++ es) st' :=
  before.longer fun run => controlRun_unjudged run more about

/-- The record grows by one step of the rules about no packet to be judged. -/
theorem Controlled.step {e : IpNativeRoutedEv} (before : Controlled c₀ start l st)
    (step : IpNativeRoutedStep c₀ st e st') (about : [e].all unjudged = true := by rfl) :
    Controlled c₀ start (l ++ [e]) st' :=
  before.after (.snoc (log := []) (.nil rfl) step) about

/-- The record grows by a run of judged steps. -/
theorem Controlled.covered (before : Controlled c₀ start l st)
    (more : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es st') : Controlled c₀ start (l ++ es) st' :=
  fun covered => controlRun_covered (before fun e inside => covered e (List.mem_append_left _ inside)) more
    fun e inside => covered e (List.mem_append_right _ inside)

/-- The record grows by a run of judged steps from the state with another IPv6 table, which the run leaves
alone. -/
theorem Controlled.judged {last : IpEvolvedState} {other : Whole.Six} (before : Controlled c₀ start l st)
    (more : Machines.Rfc.Runs (· = { st with q := { st.q with six := other } }) (JudgedStep c₀) es last)
    (keeps : ∀ e ∈ es, e.PreservesSix) (held : st.q.six.held = other.held)
    (router : st.q.six.defaultRouter = other.defaultRouter) :
    Controlled c₀ start (l ++ es) { last with q := { last.q with six := st.q.six } } :=
  fun covered => (controlRun_judged more keeps (fun e inside => covered e (List.mem_append_right _ inside))
    st.q.six held router (before fun e inside => covered e (List.mem_append_left _ inside))).2

#print axioms unjudged_of_request
#print axioms Controlled.longer
#print axioms Controlled.covered
#print axioms Controlled.judged

end StackGlue.Poll
