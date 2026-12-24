import StackProofs.Top.Glue.PollNativeRoutedLiftRuns
import StackProofs.Top.Glue.PollAnyIpV4ArrivalHost
import StackProofs.Top.Glue.PollAnyIpV6ArrivalEvent
import IpLayer.Lemmas.Queue.SlotPush

/-! # The IPv4 errors IP owes, and the limit on their rate

`errorTimes4 log` is when IP owed an ICMPv4 error for a datagram TCP and UDP refused.
`ErrorsCounted limit now past` says the native limit on the rate of such errors has counted
those owed at the times `past`. An event that hands no datagram back adds none
(`errorTimes4_none`), and a call that leaves the limit keeps the count (`ErrorsCounted.after`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerQueue IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- When the rule's event owed an ICMPv4 error for a refused datagram, if it did. -/
def errorOf4 : Whole.Ev → Option Nat
  | .handBack4 now _ _ _ (_ :: _) => some now
  | _ => none

/-- The same of an event of IP's record. -/
def errorTime4 : IpNativeRoutedEv → Option Nat
  | .evolved (.normal ev) | .evolved (.routed ev ..) | .evolved (.taken ev ..) | .evolved (.routedWrap4 ev ..)
  | .evolved (.routedWrap6 ev ..) | .evolved (.configuredReconfig6 ev ..) => errorOf4 ev
  | _ => none

/-- When the events of `log` owed one. -/
def errorTimes4 (log : List IpNativeRoutedEv) : List Nat := log.filterMap errorTime4

theorem errorTimes4_append (l es : List IpNativeRoutedEv) :
    errorTimes4 (l ++ es) = errorTimes4 l ++ errorTimes4 es := List.filterMap_append

/-- The limit on the rate of errors has counted those owed at the times `past`, none later than
the tick of `now`. -/
structure ErrorsCounted (limit : icmp.Limit) (now : Nat) (past : List Nat) : Prop where
  counts : LimitInv limit past
  not_later : limit.last.val / 100 ≤ now / 100

/-- A host as it is made has counted none. -/
theorem ErrorsCounted.new {limit : icmp.Limit} (made : icmp.Limit.new = ok limit) (now : Nat) :
    ErrorsCounted limit now [] := by
  obtain ⟨run, counts⟩ := limitInv_new
  cases Library.ok_inj (made.symm.trans run)
  exact ⟨counts, by simp⟩

theorem ErrorsCounted.later {limit : icmp.Limit} {now later : Nat} {past : List Nat}
    (counted : ErrorsCounted limit now past) (le : now ≤ later) : ErrorsCounted limit later past :=
  ⟨counted.counts, counted.not_later.trans (Nat.div_le_div_right le)⟩

/-- Events that owe no such error leave the count to a limit that is left as it was. -/
theorem ErrorsCounted.after {limit limit' : icmp.Limit} {now later : Nat} {l es : List IpNativeRoutedEv}
    (counted : ErrorsCounted limit now (errorTimes4 l)) (same : limit' = limit) (le : now ≤ later)
    (quiet : errorTimes4 es = []) : ErrorsCounted limit' later (errorTimes4 (l ++ es)) := by
  rw [same, errorTimes4_append, quiet, List.append_nil]
  exact counted.later le

variable {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {es : List IpNativeRoutedEv}
  {start : IpEvolvedState → Prop}

private theorem errorOf4_none {ev : Whole.Ev} {above : List Whole.FromTransport}
    (reads : ipEvolvedAbove c₀ (.normal ev) = above) (none_ : ∀ p link why, .handBack p link why ∉ above) :
    errorOf4 ev = none := by
  cases ev with
  | handBack4 now p link why owe =>
    subst reads
    exact absurd (List.mem_singleton.mpr rfl) (none_ p link why)
  | _ => rfl

/-- An event that hands no datagram back owes no error for one. -/
theorem errorTime4_none (step : IpNativeRoutedStep c₀ st e st')
    (none_ : ∀ p link why, .handBack p link why ∉ ipNativeRoutedAbove c₀ e) : errorTime4 e = none := by
  cases e with
  | evolved ev =>
    cases ev with
    | configuredReconfig6 ev =>
      obtain ⟨_, _, moved⟩ := step.1.2
      rcases moved with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
    | normal ev => exact errorOf4_none (c₀ := c₀) (ev := ev) rfl none_
    | routed ev => exact errorOf4_none (c₀ := c₀) (ev := ev) rfl none_
    | taken ev => exact errorOf4_none (c₀ := c₀) (ev := ev) rfl none_
    | routedWrap4 ev => exact errorOf4_none (c₀ := c₀) (ev := ev) rfl none_
    | routedWrap6 ev => exact errorOf4_none (c₀ := c₀) (ev := ev) rfl none_
    | _ => rfl
  | _ => rfl

/-- An event of a run is a step of it. -/
private theorem step_of_mem {l : List IpNativeRoutedEv}
    (runs : Machines.Rfc.Runs start (IpNativeRoutedStep c₀) l st') :
    ∀ e ∈ l, ∃ a b, IpNativeRoutedStep c₀ a e b := by
  induction runs with
  | nil _ => intro e no; cases no
  | snoc _ step ih =>
    intro e member
    rcases List.mem_append.mp member with old | new
    · exact ih e old
    · rw [List.mem_singleton.mp new]; exact ⟨_, _, step⟩

/-- Events of a run that hand no datagram back owe no error for one. -/
theorem errorTimes4_none {l : List IpNativeRoutedEv}
    (runs : Machines.Rfc.Runs start (IpNativeRoutedStep c₀) l st') (part : es ⊆ l)
    (none_ : ∀ p link why, .handBack p link why ∉ es.flatMap (ipNativeRoutedAbove c₀)) :
    errorTimes4 es = [] :=
  List.filterMap_eq_nil_iff.mpr fun e member =>
    let ⟨_, _, step⟩ := step_of_mem runs e (part member)
    errorTime4_none step fun p link why shown =>
      none_ p link why (List.mem_flatMap.mpr ⟨e, member, shown⟩)

/-- The same of events that show nothing of the layer above. -/
theorem errorTimes4_silent {l : List IpNativeRoutedEv}
    (runs : Machines.Rfc.Runs start (IpNativeRoutedStep c₀) l st') (part : es ⊆ l)
    (above : es.flatMap (ipNativeRoutedAbove c₀) = []) : errorTimes4 es = [] :=
  errorTimes4_none runs part fun _ _ _ member => by rw [above] at member; cases member

/-- An event that takes a request of the layer above owes none. -/
theorem errorTimes4_request {rq} (step : IpNativeRoutedStep c₀ st e st')
    (above : ipNativeRoutedAbove c₀ e = [.request rq]) : errorTimes4 [e] = [] := by
  rw [errorTimes4, List.filterMap_cons, errorTime4_none step fun p link why member => by
    rw [above] at member; cases List.mem_singleton.mp member]
  rfl

/-- An IPv4 arrival's event owes what its step owes, whatever was taken in. -/
theorem errorTime4_arrivalEv4 (ev : Whole.Ev) (t : U64) (address : TakenAddress) (sg4 : Option U32) :
    errorTime4 (arrivalEv4 ev t address sg4) = errorOf4 ev := by
  unfold arrivalEv4
  split <;> rfl

/-- The same of an IPv6 arrival's. -/
theorem errorTime4_arrivalEv6 (ev : Whole.Ev) (t : U64) (address sg6 : Option U128) :
    errorTime4 (arrivalEv6 ev t address sg6) = errorOf4 ev := by
  unfold arrivalEv6 routedEv6
  split
  · split <;> rfl
  · rfl

/-- A record's last time is no later once events follow. -/
theorem latest_le_append {E B U W D : Type} (r : Machines.Rfc E B U W D) (l es : List E) :
    r.latest l ≤ r.latest (l ++ es) := by
  rw [IpLayerTop.latest_append]; exact Nat.le_max_left _ _

#print axioms ErrorsCounted.new
#print axioms ErrorsCounted.after
#print axioms errorTimes4_none
#print axioms errorTimes4_request
#print axioms errorTime4_arrivalEv4
#print axioms errorTime4_arrivalEv6

end StackGlue.Poll
