import IpLayer.Top.Runs.OwnMessage
import StackProofs.Top.Control.Hops4
import StackProofs.Top.Glue.PollNativeUnifiedIpCrossed

/-! # A record in which every event about a covered IPv6 packet is explained

`Controlled c₀ start l st`: when every event of the record `l` is covered (`CoveredEvent`), the record is an
`AccountedLog` to `st`; what is sent inside the host arrives there (`Crossed`); and before a packet came the host owes only its own
messages (`OwnUntilCame`). `Covered6` names the IPv6 packets that are not covered. -/

open Aeneas.Std
open fictionet_layer_ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.Host.Whole (laterFragment)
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
  | routedRedirect4 => cases above
  | orderedExpire4 => rfl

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

/-- When every event of the log is covered, every event of it is explained, and the hops of the messages owed are as `Hops4`
says. What was sent inside the host arrives next. Before a packet came from the link, the host owes only its own messages and those
with the octets `but`. -/
structure Controlled (c₀ : Config) (start : IpEvolvedState → Prop) (l : List IpNativeRoutedEv) (st : IpEvolvedState)
    (was : Turning := .none) (but : List UInt8 → Prop := fun _ => False) : Prop where
  crossed : Crossed c₀ l was
  reasons : (∀ e ∈ l, CoveredEvent c₀ e) → AccountedLog c₀ start l st
  hops : (∀ e ∈ l, CoveredEvent c₀ e) → Hops4 c₀ l st but
  own : OwnUntilCame c₀ l st.q but

/-- The log grows by events that are accounted for and change no settings. -/
private theorem Controlled.grow (before : Controlled c₀ start l st was but) (crossed : Crossed c₀ (l ++ es) next)
    (own : OwnUntilCame c₀ (l ++ es) st'.q but)
    (grows : AccountedLog c₀ start l st → (∀ e ∈ es, CoveredEvent c₀ e) → AccountedMore c₀ l st es st')
    (unset : ∀ e ∈ es, e.settingClock = none) (exempt : ∀ e ∈ es, Exempt but e) :
    Controlled c₀ start (l ++ es) st' next but where
  crossed
  reasons covered :=
    have ⟨old, new⟩ := List.forall_mem_append.mp covered
    (grows (before.reasons old) new).extends (before.reasons old)
  hops covered :=
    have ⟨old, new⟩ := List.forall_mem_append.mp covered
    (grows (before.reasons old) new).hops4 (before.hops old) unset exempt
  own

/-- The log grows by such events outside the host. `back`: no datagram is handed back before a packet came. -/
theorem Controlled.longer (before : Controlled c₀ start l st) (run : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st')
    (back : (∀ e ∈ es, HandsNoneBack c₀ e) ∨ Came c₀ (l ++ es))
    (grows : AccountedLog c₀ start l st → (∀ e ∈ es, CoveredEvent c₀ e) → AccountedMore c₀ l st es st')
    (unset : ∀ e ∈ es, e.settingClock = none) (outside : es.any insideOnly = false := by rfl) : Controlled c₀ start (l ++ es) st' :=
  before.grow (before.crossed.outside outside)
    (before.own.run run (fun _ inside _ _ _ is => by subst is; exact List.any_eq_false.mp outside _ inside rfl) back)
    grows unset (exempt_of_outside outside)

/-- The record grows by a run of the rules about no packet to be judged. -/
theorem Controlled.after (before : Controlled c₀ start l st)
    (more : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st') (about : es.all unjudged = true := by rfl)
    (outside : es.any insideOnly = false := by rfl) : Controlled c₀ start (l ++ es) st' :=
  have each := fun e inside => List.all_eq_true.mp about e inside
  before.longer more (.inl fun e inside => handsNone_of_unjudged (each e inside)) (fun _ => .of_judged (runs_judged more about))
    (fun e inside => unset_of_unjudged (each e inside)) outside

/-- The record grows by one step of the rules about no packet to be judged. -/
theorem Controlled.step {e : IpNativeRoutedEv} (before : Controlled c₀ start l st)
    (step : IpNativeRoutedStep c₀ st e st') (about : [e].all unjudged = true := by rfl)
    (outside : [e].any insideOnly = false := by rfl) : Controlled c₀ start (l ++ [e]) st' :=
  before.after (.snoc (log := []) (.nil rfl) step) about outside

/-- The log grows by a change of the settings, which finds sound headers on the fragments owed, at a clock not behind the
log. -/
theorem Controlled.set {e : IpNativeRoutedEv} {clock : U64} (before : Controlled c₀ start l st)
    (step : IpNativeRoutedStep c₀ st e st') (clean : CleanParts st.q.owed) (set_ : e.settingClock = some clock)
    (last : ∀ x ∈ l, ∀ time, ipMovesTo c₀ x = some time → time ≤ clock.val) (none_ : wholeEvent e = none := by rfl)
    (whole : e.partInside = false := by rfl) (joined : e.InOrder4 st := by trivial)
    (above : ipNativeRoutedAbove c₀ e = [] := by rfl) (outside : [e].any insideOnly = false := by rfl) :
    Controlled c₀ start (l ++ [e]) st' where
  crossed := before.crossed.outside outside
  reasons covered := (before.reasons (List.forall_mem_append.mp covered).1).next step
    (controlled_plain step (fun _ is_ => nomatch none_.symm.trans is_) (.of_none none_ whole (fun _ _ => clean) joined))
  hops covered := (before.hops (List.forall_mem_append.mp covered).1).set step set_ last
  own := before.own.run (.snoc (log := []) (.nil rfl) step)
    (fun _ inside _ _ _ is => by subst is; exact List.any_eq_false.mp outside _ inside rfl)
    (.inl fun _ inside _ _ _ shown => by rw [List.mem_singleton.mp inside, above] at shown; cases shown)

/-- The record grows by a run of judged steps. -/
theorem Controlled.covered (before : Controlled c₀ start l st was but) (crossed : Crossed c₀ (l ++ es) next)
    (own : OwnUntilCame c₀ (l ++ es) st'.q but) (more : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es st')
    (exempt : ∀ e ∈ es, Exempt but e) : Controlled c₀ start (l ++ es) st' next but :=
  before.grow crossed own (fun _ => .of_judged more) (unset_of_judged more) exempt

/-- More of the messages owed may be ones that a packet inside the host asked for. -/
theorem Controlled.imp {but' : List UInt8 → Prop} (before : Controlled c₀ start l st was but)
    (more : ∀ f ∈ st.q.owed.dropWhile laterFragment, but f.bytes → but' f.bytes) : Controlled c₀ start l st was but' :=
  { before with
    hops := fun covered =>
      have here := before.hops covered
      { here with hops := fun f inside four => (here.hops f inside four).imp_left (more f inside) }
    own := before.own.imp more }

end StackGlue.Poll
