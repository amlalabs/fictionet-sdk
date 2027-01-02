import IpLayer.Top.Runs.OwnMessage
import StackProofs.Top.Control.Judged6
import StackProofs.Top.Glue.PollNativeUnifiedIpCrossed

/-! # A record in which every event about a covered IPv6 packet is explained

`Controlled c₀ start l st`: when every event of the record `l` is covered (`CoveredEvent`), the record is an
`AccountedLog` to `st`; what is sent inside the host arrives there (`Crossed`); and before a packet came the host owes only its own
messages (`OwnUntilCame`). `Covered6` names the IPv6 packets that are not covered. -/

open Aeneas.Std
open fictionet_layer_ip
open FictionetSpec.Ip.Host
open IpLayerTop StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {start : IpEvolvedState → Prop} {l es : List IpNativeRoutedEv} {st st' : IpEvolvedState}
  {was next : Turning} {but : List UInt8 → Prop}

/-- An event that reads a request of the transport's is about no packet to be judged. -/
theorem unjudged_of_request {e : IpNativeRoutedEv} {rq : Whole.SendRequest}
    (above : ipNativeRoutedAbove c₀ e = [.request rq]) : [e].all unjudged = true := by
  rw [List.all_cons, List.all_nil, Bool.and_true]
  cases e with
  | evolved e =>
    cases e with
    | normal ev | routed ev | taken ev | routedWrap4 ev | routedWrap6 ev | configuredReconfig6 ev =>
      cases ev with
      | refused lost => cases lost <;> cases above
      | _ => first | rfl | cases above
    | commit _ => cases above
    | setting ev => cases ev <;> cases above
    | _ => rfl
  | inHost _ ev =>
    cases ev with
    | refused lost => cases lost <;> cases above
    | _ => first | rfl | cases above
  | _ => rfl

/-- A record in which every event is explained stays one behind events about no packet to be judged. -/
theorem controlRun_unjudged (before : AccountedLog c₀ start l st)
    (more : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st') (about : es.all unjudged = true) :
    AccountedLog c₀ start (l ++ es) st' :=
  controlRun_append before more fun done e later a b split _ step =>
    have here := List.all_eq_true.mp about e (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
    controlled_plain step (plain_of_unjudged here) (quiet_of_unjudged here)

/-- A datagram that is handed back was judged. -/
private theorem judged_of_returned {ev : Whole.Ev} {p link why} (shown : .handBack p link why ∈ ipEvolvedAbove c₀ (.normal ev)) :
    plainEvent ev = false := by
  cases ev <;> first | rfl | (cases shown with | tail _ no => cases no) | cases shown

/-- An event about no packet to be judged hands no datagram back. -/
theorem handsNone_of_unjudged {e : IpNativeRoutedEv} (about : unjudged e = true) : HandsNoneBack c₀ e := by
  intro p link why shown
  have plain := plain_of_unjudged about
  cases e with
  | evolved e =>
    cases e with
    | normal | routed | taken | routedWrap4 | routedWrap6 =>
      exact absurd (plain _ rfl) (Bool.eq_false_iff.mp (judged_of_returned shown))
    | setting call =>
      cases call with
      | timeout => cases shown with | tail _ no => cases no
      | _ => cases shown
    | _ => cases shown
  | inHost => exact absurd (plain _ rfl) (Bool.eq_false_iff.mp (judged_of_returned shown))
  | _ => cases shown

/-- When every event of the record is covered, every event of it is explained. What was sent inside the host arrives next. Before a
packet came from the link, the host owes only its own messages and those with the octets `but`. -/
structure Controlled (c₀ : Config) (start : IpEvolvedState → Prop) (l : List IpNativeRoutedEv) (st : IpEvolvedState)
    (was : Turning := .none) (but : List UInt8 → Prop := fun _ => False) : Prop where
  crossed : Crossed c₀ l was
  reasons : (∀ e ∈ l, CoveredEvent c₀ e) → AccountedLog c₀ start l st
  own : OwnUntilCame c₀ l st.q but

/-- The record grows by events outside the host that a record in which every event is explained may grow by. `back`: no datagram is
handed back before a packet came. -/
theorem Controlled.longer (before : Controlled c₀ start l st) (run : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st')
    (back : (∀ e ∈ es, HandsNoneBack c₀ e) ∨ Came c₀ (l ++ es))
    (grows : AccountedLog c₀ start l st → AccountedLog c₀ start (l ++ es) st')
    (outside : es.any insideOnly = false := by rfl) : Controlled c₀ start (l ++ es) st' :=
  ⟨before.crossed.outside outside, fun covered => grows (before.reasons fun e inside => covered e (List.mem_append_left _ inside)),
    before.own.run run (fun _ inside _ _ _ is => by subst is; exact List.any_eq_false.mp outside _ inside rfl) back⟩

/-- The record grows by a run of the rules about no packet to be judged. -/
theorem Controlled.after (before : Controlled c₀ start l st)
    (more : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st') (about : es.all unjudged = true := by rfl)
    (outside : es.any insideOnly = false := by rfl) : Controlled c₀ start (l ++ es) st' :=
  before.longer more (.inl fun e inside => handsNone_of_unjudged (List.all_eq_true.mp about e inside))
    (fun run => controlRun_unjudged run more about) outside

/-- The record grows by one step of the rules about no packet to be judged. -/
theorem Controlled.step {e : IpNativeRoutedEv} (before : Controlled c₀ start l st)
    (step : IpNativeRoutedStep c₀ st e st') (about : [e].all unjudged = true := by rfl)
    (outside : [e].any insideOnly = false := by rfl) : Controlled c₀ start (l ++ [e]) st' :=
  before.after (.snoc (log := []) (.nil rfl) step) about outside

/-- The record grows by a change of the settings, which finds sound headers on the fragments owed. -/
theorem Controlled.set {e : IpNativeRoutedEv} (before : Controlled c₀ start l st) (step : IpNativeRoutedStep c₀ st e st')
    (clean : CleanParts st.q.owed) (none_ : wholeEvent e = none) (whole : e.partInside = false := by rfl)
    (above : ipNativeRoutedAbove c₀ e = [] := by rfl) (outside : [e].any insideOnly = false := by rfl) :
    Controlled c₀ start (l ++ [e]) st' :=
  before.longer (.snoc (log := []) (.nil rfl) step)
    (.inl fun _ inside _ _ _ shown => by rw [List.mem_singleton.mp inside, above] at shown; cases shown)
    (fun run => run.next step (controlled_plain step (fun _ is_ => nomatch none_.symm.trans is_)
      (.of_none none_ whole fun _ _ => clean))) outside

/-- The record grows by a run of judged steps. -/
theorem Controlled.covered (before : Controlled c₀ start l st was but) (crossed : Crossed c₀ (l ++ es) next)
    (own : OwnUntilCame c₀ (l ++ es) st'.q but)
    (more : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es st') : Controlled c₀ start (l ++ es) st' next but :=
  ⟨crossed, fun covered => controlRun_covered (before.reasons fun e inside => covered e (List.mem_append_left _ inside)) more
    fun e inside => covered e (List.mem_append_right _ inside), own⟩

end StackGlue.Poll
