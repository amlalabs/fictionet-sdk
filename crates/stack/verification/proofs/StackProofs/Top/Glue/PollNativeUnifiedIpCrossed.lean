import IpLayer.Top.Form.InsideMove
import IpLayer.Top.Inside.FirstUnreachable
import IpLayer.Top.Inside.Written4
import IpLayer.Top.Inside.Written6
import IpLayer.Top.Runs.NoRedirect4
import IpLayer.Top.Runs.OwnClock
import IpLayer.Top.Fragment.Arrive6Shows
import StackProofs.Acceptance.Inside

/-! # What IP's record says of the packets inside the host

`Crossed c₀ l was`: in the record `l` every datagram sent inside arrives there next (`Turn`), and `was` is where the last one is on
its way. An event that crosses the link, or none, ends a datagram's way and starts none. -/

open Aeneas.Std
open fictionet_layer_ip IpLayerTop StackAccept
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- The event takes in an IPv6 packet, from the link or inside the host. -/
def routedTakesV6 (c : Config) (ev : IpNativeRoutedEv) : Prop :=
  ∃ p g, ipNativeRoutedTakes c ev = [.input (.ipv6 p g)]

/-- What the event sends inside the host has no options and no extension headers, and is no fragment. When it is an ICMP Destination
Unreachable, the packet it is about was handed back, with `told` for what the layers above told IP. -/
def SendsPlain (c : Config) (told : List Whole.FromTransport) (e : IpNativeRoutedEv) : Prop :=
  ∀ now ev taken f, e = .inHost now ev taken → ipEvolvedDown c (.normal ev) = [.frame f] →
    (Simple4 f.bytes ∨ ∃ n, Simple6 f.bytes n) ∧ UnreachableTold told f.bytes

/-- An event that takes something sends nothing. -/
theorem sendsPlain_of_below {c : Config} {told : List Whole.FromTransport} {now : Nat} {ev : Whole.Ev} {taken : TakenAddress}
    {came : Whole.Below}
    (below : ipEvolvedBelow c (.normal ev) = [came]) : SendsPlain c told (.inHost now ev taken) := by
  rintro _ _ _ _ ⟨⟩ down
  cases ev <;> first | (cases down; done) | cases below

/-- The turns of the datagrams inside, each of which is a plain packet and none of which is a Redirect, and the MTU of a host that
sent itself an IPv6 packet. -/
structure Crossed (c₀ : Config) (l : List IpNativeRoutedEv) (was : Turning := .none) : Prop where
  turned : Machines.Rfc.Runs (· = Turning.none) (Turn c₀) l was
  six : ∀ e ∈ l, insideOnly e = true → routedTakesV6 c₀ e → 1280 ≤ c₀.mtu.val
  plain : ∀ e ∈ l, insideOnly e = true → TakesNoRedirect c₀ e
  whole : ∀ e ∈ l, e.partInside = false
  sends : ∀ e ∈ l, SendsPlain c₀ (l.flatMap (ipNativeRoutedAbove c₀)) e

variable {c₀ : Config} {l es : List IpNativeRoutedEv} {e : IpNativeRoutedEv} {was is : Turning} {now : Nat}

theorem Crossed.start : Crossed c₀ [] := ⟨.nil rfl, fun _ inside => (List.not_mem_nil inside).elim,
  fun _ inside => (List.not_mem_nil inside).elim, fun _ inside => (List.not_mem_nil inside).elim,
  fun _ inside => (List.not_mem_nil inside).elim⟩

theorem Crossed.next (crossed : Crossed c₀ l was) (turn : Turn c₀ was e is)
    (six : insideOnly e = true → routedTakesV6 c₀ e → 1280 ≤ c₀.mtu.val)
    (plain : insideOnly e = true → TakesNoRedirect c₀ e := by rintro - _ _ no; cases no)
    (whole : e.partInside = false := by rfl)
    (sends : SendsPlain c₀ (l.flatMap (ipNativeRoutedAbove c₀)) e := by rintro _ _ _ _ ⟨⟩ down; cases down) :
    Crossed c₀ (l ++ [e]) is :=
  have more (x) (sends : SendsPlain c₀ (l.flatMap (ipNativeRoutedAbove c₀)) x) :
      SendsPlain c₀ ((l ++ [e]).flatMap (ipNativeRoutedAbove c₀)) x := fun now ev taken f is down =>
    (sends now ev taken f is down).imp_right (·.mono (List.flatMap_append .. ▸ List.subset_append_left ..))
  ⟨crossed.turned.snoc turn, List.forall_mem_append.mpr ⟨crossed.six, List.forall_mem_singleton.mpr six⟩,
    List.forall_mem_append.mpr ⟨crossed.plain, List.forall_mem_singleton.mpr plain⟩,
    List.forall_mem_append.mpr ⟨crossed.whole, List.forall_mem_singleton.mpr whole⟩,
    List.forall_mem_append.mpr ⟨fun e there => more e (crossed.sends e there), List.forall_mem_singleton.mpr (more _ sends)⟩⟩

theorem sendsPlain_of_outside {told : List Whole.FromTransport} (outside : insideOnly e = false) : SendsPlain c₀ told e := by
  rintro _ _ _ _ rfl; cases outside

theorem whole_of_outside (outside : insideOnly e = false) : e.partInside = false := by
  cases e with
  | inHost => cases outside
  | _ => rfl

/-- Events outside the host go behind any but a datagram on its way. -/
theorem Crossed.outside (crossed : Crossed c₀ l) (none_ : es.any insideOnly = false := by rfl) : Crossed c₀ (l ++ es) := by
  induction es using List.reverseRecOn with
  | nil => rwa [List.append_nil]
  | append_singleton es e ih =>
    rw [List.any_append, Bool.or_eq_false_iff] at none_
    have last : insideOnly e = false := by simpa using none_.2
    rw [← List.append_assoc]
    exact (ih none_.1).next (.other nofun (fun _ _ _ is_ => by subst is_; cases last) nofun nofun)
      (fun inside => by cases last.symm.trans inside) (fun inside => by cases last.symm.trans inside)
      (whole_of_outside last) (sendsPlain_of_outside last)

theorem outside_of_between (between : Between now e) : insideOnly e = false := by
  cases e with
  | inHost => exact between.elim
  | _ => rfl

/-- Only what is sent inside the host is refused there. -/
theorem taken_of_outside (outside : insideOnly e = false) : e.refusedInside = false := by
  cases e with
  | inHost => cases outside
  | _ => rfl

theorem outside_of_each (each : ∀ e ∈ es, insideOnly e = false) : es.any insideOnly = false :=
  List.any_eq_false.mpr fun e inside => by rw [each e inside]; exact Bool.false_ne_true

theorem takes_of_outside (outside : insideOnly e = false) : ipNativeRoutedTakes c₀ e = ipNativeRoutedBelow c₀ e := by
  cases e with
  | inHost => cases outside
  | _ => rfl

/-- An event outside the host is judged by the link's rules. -/
theorem seenBy_of_outside (outside : insideOnly e = false) (cfg : HostConfig) : seenBy e cfg = cfg :=
  ite_eq_right (by rw [outside]; exact Bool.false_ne_true)

/-- Events outside the host that take nothing from the link take no Redirect. -/
theorem takesNoRedirect_of_below (outside : es.any insideOnly = false) (none_ : es.flatMap (ipNativeRoutedBelow c₀) = []) :
    ∀ e ∈ es, TakesNoRedirect c₀ e := fun e member _ _ shown => by
  rw [takes_of_outside (Bool.eq_false_iff.mpr (List.any_eq_false.mp outside e member)),
    List.flatMap_eq_nil_iff.mp none_ e member] at shown
  exact (List.not_mem_nil shown).elim

/-- While what came from the link was no Redirect, no event took one. -/
theorem Crossed.takes_no_redirect (crossed : Crossed c₀ l was) (plain : Plain4 (l.flatMap (ipNativeRoutedBelow c₀))) :
    ∀ e ∈ l, TakesNoRedirect c₀ e := fun e member => by
  cases inside : insideOnly e with
  | true => exact crossed.plain e member inside
  | false =>
    rw [TakesNoRedirect, takes_of_outside inside]
    exact fun p link shown => plain p link (List.mem_flatMap_of_mem member shown)

private theorem completes_of_between (between : Between now e) : (wholeEvent e).bind completes = none := by
  cases e with
  | orderedExpire4 => rfl
  | routedRedirect4 | inHost => exact between.elim
  | evolved ev =>
    cases ev <;> try exact between.elim
    all_goals
      rename Whole.Ev => ev
      cases ev <;> first | exact between.elim | rfl

/-- An event of the clock's own ends the way of a datagram that has arrived. -/
theorem Crossed.between (crossed : Crossed c₀ l was) (free : ∀ now f rest, was ≠ .sent now f rest) (between : Between now e) :
    Crossed c₀ (l ++ [e]) := by
  have outside := outside_of_between between
  refine crossed.next (.other free (fun _ _ _ is_ => by subst is_; cases outside)
    (fun _ _ _ _ _ _ shown => ?_) fun _ _ _ ends => ?_) (fun inside => by cases outside.symm.trans inside)
    (fun inside => by cases outside.symm.trans inside) (whole_of_outside outside) (sendsPlain_of_outside outside)
  · rw [(between.shows (c₀ := c₀)).above e (.head _)] at shown; cases shown
  · cases (completes_of_between between).symm.trans ends

end StackGlue.Poll
