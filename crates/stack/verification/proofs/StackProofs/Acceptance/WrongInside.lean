import IpLayer.Top.Runs.SentTwice
import StackProofs.Acceptance.Inside
import StackProofs.Top.Control.OwnHops

/-! # What `TurnedBack` and `StaysInside` refuse

Six wrong stacks, by their logs of IP: one that sends a datagram to itself and never takes it in, one that takes in other octets
than it sent, one that takes in a datagram it never sent, one that takes in the same datagram twice, one that after a fragment it
sent to itself ends another reassembly as its own, and one that gives the link a datagram to an address of its own. A datagram that
is sent and comes back is allowed. -/

open Aeneas Aeneas.Std
open IpLayerHost IpLayerTop IpLayerTop.SentTwice
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackGlue.Poll (AccountedLog)

set_option autoImplicit false

namespace StackAccept.WrongInside

variable (c₀ : fictionet_layer_ip.Config) (now : Nat) (f : StackBoundary.Frame) (p : List UInt8) (taken : TakenAddress)

/-- The host sends the message `f` that it owes to itself, and takes in `p`. -/
def sends : IpNativeRoutedEv := .inHost now (.out now f) taken
def takes : IpNativeRoutedEv := .inHost now (.recv4 p .unicast .none) taken

theorem comes_back (four : (frameKey f).ipv6 = false) : TurnedBack c₀ [sends now f taken, takes now f.bytes taken] :=
  ⟨.none, .snoc (log := [_]) (.snoc (log := []) (.nil rfl) (.sent (rest := []) nofun rfl))
      (.arrives (by simp [arrivalOf, four]; rfl)), nofun⟩

theorem empty {last : Turning} (runs : Machines.Rfc.Runs (· = Turning.none) (Turn c₀) [] last) : last = .none := by
  generalize is : [] = log at runs
  cases runs with
  | nil start => exact start
  | snoc => simp at is

/-- Where the log stands after the datagram was sent. -/
theorem after_send {last : Turning} (runs : Machines.Rfc.Runs (· = Turning.none) (Turn c₀) [sends now f taken] last) :
    last = .sent now f [] := by
  obtain ⟨was, first, step⟩ := runs_last (log := []) runs
  obtain rfl := empty c₀ first
  cases step with
  | other _ link => exact absurd rfl (link _ _ _)
  | refused _ no => cases no
  | @sent _ _ _ _ _ rest _ went =>
    have went : [Whole.Down.frame f] = _ := went
    cases rest <;> simp_all

/-- A datagram arrives only from where one was sent, with its octets. When no fragment follows, nothing is on its way then. -/
theorem arrives_only {was last : Turning} (step : Turn c₀ was (takes now p taken) last) :
    ∃ f rest, was = .sent now f rest ∧ f.bytes = p ∧ (rest = [] → last = .none) := by
  have octets {f : StackBoundary.Frame} (same : [Whole.Below.input (.ipv4 p .unicast)] = [arrivalOf f]) : f.bytes = p := by
    unfold arrivalOf at same
    split at same <;> simp_all
  cases step with
  | other _ link => exact absurd rfl (link _ _ _)
  | refused _ no => cases no
  | sent _ went => cases went
  | completed is => cases is
  | handedBack same => cases same
  | arrives same => exact ⟨_, _, rfl, octets same, fun _ => rfl⟩
  | arrivesFirst same => exact ⟨_, _, rfl, octets same, nofun⟩

theorem lost_refused : ¬ TurnedBack c₀ [sends now f taken] := fun ⟨_, runs, over⟩ =>
  over _ _ _ (after_send c₀ now f taken runs)

theorem changed_refused (other : f.bytes ≠ p) : ¬ TurnedBack c₀ [sends now f taken, takes now p taken] := by
  rintro ⟨_, runs, _⟩
  obtain ⟨_, first, step⟩ := runs_last (log := [_]) runs
  obtain ⟨_, _, sent, same, -⟩ := arrives_only c₀ now p taken step
  cases (after_send c₀ now f taken first).symm.trans sent
  exact other same

theorem unsent_refused : ¬ TurnedBack c₀ [takes now p taken] := by
  rintro ⟨_, runs, _⟩
  obtain ⟨_, first, step⟩ := runs_last (log := []) runs
  obtain ⟨_, _, sent, -⟩ := arrives_only c₀ now p taken step
  cases (empty c₀ first).symm.trans sent

theorem twice_refused : ¬ TurnedBack c₀ [sends now f taken, takes now p taken, takes now p taken] := by
  rintro ⟨_, runs, _⟩
  obtain ⟨_, before, step⟩ := runs_last (log := [_, _]) runs
  obtain ⟨_, _, sent, -⟩ := arrives_only c₀ now p taken step
  obtain ⟨_, first, once⟩ := runs_last (log := [_]) before
  obtain ⟨_, _, was, -, over⟩ := arrives_only c₀ now p taken once
  cases (after_send c₀ now f taken first).symm.trans was
  cases (over rfl).symm.trans sent

/-- After a fragment of `k`, no other reassembly ends as one inside the host. -/
theorem other_reassembly_refused {k other : Key} {ev : Whole.Ev} {last : Turning} (differs : other ≠ k)
    (is : completes ev = some other) :
    ¬ Turn c₀ (.part now k) (.inHost now ev taken) last := by
  intro step
  cases step with
  | other _ link => exact link _ _ _ rfl
  | refused _ no =>
    cases ev <;> cases is <;> first | cases no | (rename Upward => out; cases out <;> cases no)
  | sent _ went => cases ev <;> cases is <;> cases went
  | completed same => exact differs (Option.some.inj (is.symm.trans same))

/-- **A datagram to an address of the host is not given to the link**, nor is a fragment of it, but for one case: a later fragment,
not to a loopback address, whose datagram had begun to leave before the address was the host's (`frameDestinations`). That one
follows the fragment before it (`rest_follows_on_link`). -/
theorem on_link_refused {start : IpEvolvedState → Prop} {bareIp : Prop} {pre post : List IpNativeRoutedEv} {st : IpEvolvedState}
    (runs : Machines.Rfc.Runs start (IpNativeRoutedStep c₀) pre st) (named : (frameKey f).destination ∈ frameDestinations f)
    (own : st.Keeps c₀ bareIp now (frameKey f).destination) :
    ¬ StaysInside c₀ start bareIp (pre ++ .evolved (.normal (.out now f)) :: post) := fun stays =>
  stays pre _ post st rfl runs _ (List.mem_append_right _ named) own

/-- **A later fragment on the link follows the one before it**, whatever address of the host its destination is now: the last
message of IP's own that went on the link is the part of the same datagram before it, and has the same next hop. So a datagram whose
first fragment stayed inside the host, or never left, has no fragment on the link. -/
theorem rest_follows_on_link {start : IpEvolvedState → Prop} {pre : List IpNativeRoutedEv} {st st' : IpEvolvedState}
    (run : AccountedLog c₀ start pre st) (begins : ∀ {st}, start st → OwnHops st) (none_ : ∀ {st}, start st → st.q.owed = [])
    (step : IpNativeRoutedStep c₀ st (.evolved (.normal (.out now f))) st')
    (later : laterFragment f = true) :
    ∃ g, (pre.flatMap owedOnLink).getLast? = some g ∧ NextPart g f ∧ g.nextHop = f.nextHop := by
  obtain ⟨⟨⟨_, _, ⟨_, ⟨_, _, queue, _⟩, _⟩, _⟩, _⟩, _⟩ := step
  have rest := run.rest_follows begins none_
  rw [show st.q.owed = _ from queue] at rest
  obtain ⟨g, last, next⟩ := rest.chain.1 later
  have hop := rest.hop f (by rw [List.takeWhile_cons, ite_eq_left later]; exact .head _)
  exact ⟨g, last, next, Option.some.inj (by rw [last] at hop; exact hop)⟩

end StackAccept.WrongInside
