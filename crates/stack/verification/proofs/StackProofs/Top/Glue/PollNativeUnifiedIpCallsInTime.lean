import StackProofs.Top.Glue.PollNativeConfigureRefused
import StackProofs.Top.Glue.PollNativeUnifiedIpAnyIp
import StackProofs.Top.Glue.PollNativeUnifiedIpConfigure
import StackProofs.Top.Glue.PollNativeUnifiedIpTimeoutSet

/-! The calls that set something at IP miss no deadline of its rules: `set_any_ip`,
`set_reassembly_timeout`, the four that join and leave a group, and `configure`. Each is one event
with no time of its own, or none, so this holds at whatever time the call is made: an open
reassembly keeps its deadline, and a message owed before stays owed or is dropped as the rules say. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerTop
open FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
  {six₀ : StartSix} {ctor : Whole.State → Prop} {l : List IpNativeRoutedEv} {h : List IpEv}

/-- The events `es` come next in the log of a call that leaves IP at `s` and that is made at `t`:
they are at `t`, and a deadline that could be met before the call still can be. -/
structure IpCalledInTime (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix)
    (ctor : Whole.State → Prop) (s : StackDriven.IpState im) (l es : List IpNativeRoutedEv) (h : List IpEv)
    (t : Nat) : Prop where
  rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s (l ++ es) h
  «at» : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es
  onTime : OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l es t t

/-- Events that lead from one state of IP to another at `t` miss no deadline. -/
theorem IpNativeUnifiedRel.calledInTime {s s' : StackDriven.IpState im} {es : List IpNativeRoutedEv}
    {h' : List IpEv} {t : Nat} (before : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (after : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h')
    (at_ : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es) : IpCalledInTime c₀ e4₀ g4 g6 six₀ ctor s' l es h' t := by
  refine ⟨after, at_, ?_⟩
  obtain ⟨_, _, _, _, _, _, was⟩ := before
  obtain ⟨_, _, _, _, _, _, is⟩ := after
  exact was.onTime is at_

/-- What such a call logged is on the clock of the calls at `T`. -/
theorem IpCalledInTime.stamped {s : StackDriven.IpState im} {es : List IpNativeRoutedEv} {T : U64}
    (called : IpCalledInTime c₀ e4₀ g4 g6 six₀ ctor s l es h ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l T)) :
    Stamped (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l T (l ++ es) :=
  ⟨es, rfl, called.at, called.onTime⟩

/-- One event with no time of its own is at every time. -/
theorem ipNativeRouted_at_untimed {e : IpNativeRoutedEv} (untimed : ipNativeRoutedTime c₀ e = none) (t : Nat) :
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t [e] := fun x inside t' time => by
  rw [List.mem_singleton.mp inside] at time
  exact absurd (untimed.symm.trans time) nofun

variable {before out : stackOn! lm im}

theorem set_any_ip_inTime {on : Bool} (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (run : Stack.set_any_ip lm.mem im.mem before on = ok out) (t : Nat) :
    IpCalledInTime c₀ e4₀ g4 g6 six₀ ctor out.ip l [.evolved (.setting (.anyIp on (anyIpReadingOf before)))] h t := by
  have reached := rel
  obtain ⟨_, _, _, _, _, _, at_⟩ := reached
  exact rel.calledInTime ⟨_, _, _, _, _, _, at_.any_ip_step run⟩ (ipNativeRouted_at_untimed rfl t)

theorem set_reassembly_timeout_inTime {timeout : time.Duration} {answer : Bool}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (run : Stack.set_reassembly_timeout lm.mem im.mem before timeout = ok (answer, out)) (t : Nat) :
    IpCalledInTime c₀ e4₀ g4 g6 six₀ ctor out.ip l
      [.evolved (.setting (.timeout (StackEffect.millis timeout) answer))]
      (h ++ timeoutCalls (StackEffect.millis timeout) answer) t :=
  rel.calledInTime (ipNativeUnifiedRel_timeout rel run) (ipNativeRouted_at_untimed rfl t)

theorem join_group4_inTime {group : U32} {answer : Bool}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (run : Stack.join_group4 lm.mem im.mem before group = ok (answer, out)) (t : Nat) :
    IpCalledInTime c₀ e4₀ g4 g6 six₀ ctor out.ip l
      [.evolved (.setting (.group (groupCallOf (.join4 group) before out answer)))] h t :=
  rel.calledInTime (ipNativeUnifiedRel_group (call := .join4 group) rel run) (ipNativeRouted_at_untimed rfl t)

theorem leave_group4_inTime {group : U32} {answer : Bool}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (run : Stack.leave_group4 lm.mem im.mem before group = ok (answer, out)) (t : Nat) :
    IpCalledInTime c₀ e4₀ g4 g6 six₀ ctor out.ip l
      [.evolved (.setting (.group (groupCallOf (.leave4 group) before out answer)))] h t :=
  rel.calledInTime (ipNativeUnifiedRel_group (call := .leave4 group) rel run) (ipNativeRouted_at_untimed rfl t)

theorem join_group6_inTime {group : U128} {answer : Bool}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (run : Stack.join_group6 lm.mem im.mem before group = ok (answer, out)) (t : Nat) :
    IpCalledInTime c₀ e4₀ g4 g6 six₀ ctor out.ip l
      [.evolved (.setting (.group (groupCallOf (.join6 group) before out answer)))] h t :=
  rel.calledInTime (ipNativeUnifiedRel_group (call := .join6 group) rel run) (ipNativeRouted_at_untimed rfl t)

theorem leave_group6_inTime {group : U128} {answer : Bool}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (run : Stack.leave_group6 lm.mem im.mem before group = ok (answer, out)) (t : Nat) :
    IpCalledInTime c₀ e4₀ g4 g6 six₀ ctor out.ip l
      [.evolved (.setting (.group (groupCallOf (.leave6 group) before out answer)))] h t :=
  rel.calledInTime (ipNativeUnifiedRel_group (call := .leave6 group) rel run) (ipNativeRouted_at_untimed rfl t)

/-- A configuration is on the clock of its call. A refused one is no event. -/
theorem configure_inTime {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize} {addrs6 : Array Cidr6 8#usize}
    {addrs6Len : Usize} {routing : given.Routing} {answer : Bool}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (run : Stack.configure lm.mem im.mem before addrs4 addrs4Len addrs6 addrs6Len routing = ok (answer, out)) :
    ∃ keep4 keep6, IpCalledInTime c₀ e4₀ g4 g6 six₀ ctor out.ip l
      (if answer then (commitEvents before out keep4 keep6).map .evolved else []) h
      ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l before.last_now) := by
  cases answer with
  | false =>
    cases stack_configure_false_eq run
    exact ⟨fun _ => true, fun _ => true, rel.calledInTime (by simpa using rel) fun _ inside => by cases inside⟩
  | true =>
    obtain ⟨keep4, keep6, after, -⟩ := ipNativeUnifiedRel_configure_commit rel run
    obtain ⟨_, _, _, _, _, _, at_⟩ := id rel
    refine ⟨keep4, keep6, rel.calledInTime after ?_⟩
    have clock : (clocked before).ip.host.now.val =
        (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l before.last_now := by
      rw [clocked_now, at_.now_eq, Machines.callNow_val, Nat.max_comm]; rfl
    rintro e inside t time
    rcases List.mem_cons.mp inside with rfl | inside
    · exact (Option.some.inj time).symm.trans clock
    · rw [List.mem_singleton.mp inside] at time; cases time

#print axioms set_any_ip_inTime
#print axioms set_reassembly_timeout_inTime
#print axioms join_group4_inTime
#print axioms leave_group4_inTime
#print axioms join_group6_inTime
#print axioms leave_group6_inTime
#print axioms configure_inTime

end StackGlue.Poll
