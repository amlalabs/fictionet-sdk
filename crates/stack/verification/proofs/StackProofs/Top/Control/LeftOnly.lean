import IpLayer.Top.Form.Draws4
import IpLayer.Top.Form.NamesProtocol
import IpLayer.Top.Runs.OwnClock
import StackProofs.Lemmas.LeftOnly
import StackProofs.Lemmas.TookMem
import StackProofs.Top.Control.History
import StackProofs.Top.Control.NamesMost

/-! # Why IP left each packet alone

`IpLeftOnly`: the clause of the whole-stack statement on the packets IP left alone, where every event of the
record up to there is covered (`CoveredEvent`), as in `Controlled`. `IpPassed` has with it that each datagram went up with the
protocol its header names, and that a SEND refused as too large was told what would have gone (`NamesMost`). -/

open Aeneas.Std Machines.Calls
open fictionet_layer_ip
open FictionetSpec.Ip.Host
open IpLayerTop StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {ctor : Whole.State → Prop} {l : List IpNativeRoutedEv} {h : List IpEv}

/-- Each packet IP left alone is one the rules let it leave, for the reason `IpBusy` asks, when every event
before it is covered. -/
abbrev IpLeftOnly (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix)
    (ctor : Whole.State → Prop) (l : List IpNativeRoutedEv) (h : List IpEv) : Prop :=
  LeftOnly (ipOwnClockRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
    (fun done b => (∀ e ∈ done, CoveredEvent c₀ e) →
      IpBusy c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) done b) l h

/-- The clause as the text has it, for a record of covered events whose times never go back. -/
theorem IpLeftOnly.covered (left : IpLeftOnly c₀ e4₀ g4 g6 six₀ ctor l h) (covered : ∀ e ∈ l, CoveredEvent c₀ e)
    (rise : TimesRise (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l) :
    LeftOnly (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      (IpBusy c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)) l h := by
  intro before b after same
  obtain ⟨done, later, rfl, kept, control, busy⟩ := left before b after same
  exact ⟨done, later, rfl, ipOwnClock_kept.1 kept, control rise.of_append, busy fun e inside =>
      covered e (List.mem_append_left _ inside)⟩

/-- What crosses in a call that leaves no packet alone and refuses none as too large: a datagram goes up with the protocol its
header names. -/
@[simp] def IpCrosses : IpEv → Prop
  | .offered _ => False
  | .up (.record u) => UpNamed u
  | .up (.never (.TooLarge _)) => False
  | _ => True

/-- So does what an arrival is answered with. -/
theorem crosses_answer {a : fictionet_core.layer.Arrival RfcFormIpReading.IpLayerUp fictionet_interface_packets.Taken}
    (named : ∀ u, a = .Up u → UpNamed u) : ∀ e ∈ answer a, IpCrosses e := by
  cases a with
  | Up u => simpa [answer] using named u rfl
  | _ => simp [answer]

/-- What passed IP's boundaries: why each packet was left alone, the protocol of each datagram that went up, and the size that each
refusal as too large names. -/
structure IpPassed (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix)
    (ctor : Whole.State → Prop) (l : List IpNativeRoutedEv) (h : List IpEv) : Prop where
  left : IpLeftOnly c₀ e4₀ g4 g6 six₀ ctor l h
  named : ∀ u, .up (.record u) ∈ h → UpNamed u
  sized : ∀ (i : Nat) (most : U32), (ups h)[i]? = some (.never (.TooLarge most)) → ∃ done e later, l = done ++ e :: later ∧
    (done.flatMap (ipNativeRoutedUp c₀)).length = i ∧ ipNativeRoutedUp c₀ e ≠ [] ∧
    NamesMost c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) done e most

variable {more : List IpNativeRoutedEv} {xs : List IpEv}

theorem IpPassed.nil (l : List IpNativeRoutedEv) : IpPassed c₀ e4₀ g4 g6 six₀ ctor l [] := ⟨.nil l, fun _ => nofun, fun _ _ => nofun⟩

theorem IpPassed.append (passed : IpPassed c₀ e4₀ g4 g6 six₀ ctor l h) (crosses : ∀ e ∈ xs, IpCrosses e) :
    IpPassed c₀ e4₀ g4 g6 six₀ ctor (l ++ more) (h ++ xs) :=
  { left := passed.left.append fun _ => crosses _
    named := fun u inside => (List.mem_append.mp inside).elim (passed.named u) (crosses _)
    sized := fun i most here => by
      rw [ups_append] at here
      rcases Nat.lt_or_ge i (ups h).length with old | new
      · rw [List.getElem?_append_left old] at here
        obtain ⟨done, e, later, rfl, rest⟩ := passed.sized i most here
        exact ⟨done, e, later ++ more, by simp, rest⟩
      · rw [List.getElem?_append_right new] at here
        exact (crosses _ (mem_ups.mp (List.mem_of_getElem? here))).elim }

theorem IpPassed.append_log (passed : IpPassed c₀ e4₀ g4 g6 six₀ ctor l h) : IpPassed c₀ e4₀ g4 g6 six₀ ctor (l ++ more) h :=
  by simpa using passed.append (more := more) (xs := []) fun _ => nofun

theorem IpPassed.append_events (passed : IpPassed c₀ e4₀ g4 g6 six₀ ctor l h) (crosses : ∀ e ∈ xs, IpCrosses e) :
    IpPassed c₀ e4₀ g4 g6 six₀ ctor l (h ++ xs) := by
  simpa using passed.append (more := []) crosses

theorem IpPassed.of_append (passed : IpPassed c₀ e4₀ g4 g6 six₀ ctor l (h ++ xs)) : IpPassed c₀ e4₀ g4 g6 six₀ ctor l h :=
  { left := passed.left.of_append
    named := fun u inside => passed.named u (List.mem_append_left _ inside)
    sized := fun i most here => passed.sized i most
      (by rw [ups_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1]; exact here) }

/-- One packet more is left alone. -/
theorem IpPassed.leave {b} (passed : IpPassed c₀ e4₀ g4 g6 six₀ ctor l h)
    (kept : Kept (ipOwnClockRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (control : (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).controlOnly l (RfcFormIpReading.ipReading.below (downs h) (.record b)))
    (busy : (∀ e ∈ l, CoveredEvent c₀ e) → IpBusy c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l
      (RfcFormIpReading.ipReading.below (downs h) (.record b))) :
    IpPassed c₀ e4₀ g4 g6 six₀ ctor l (h ++ [.offered b]) :=
  { left := passed.left.leave kept control busy
    named := fun u inside => passed.named u (by simpa using inside)
    sized := fun i most here => passed.sized i most (by
      rwa [ups_append, show ups [Ev.offered b] = [] from rfl, List.append_nil] at here) }

/-- One SEND more is refused, in the event `e`. `xs` is the SEND with its refusal, and with the link's between them if there is
one. -/
theorem IpPassed.refuse {e : IpNativeRoutedEv} {why : fictionet_interface_datagrams.SendRefusal}
    (passed : IpPassed c₀ e4₀ g4 g6 six₀ ctor l h)
    (up : List.Forall₂ RfcFormIpReading.ipReading.up (ups h) (l.flatMap (ipNativeRoutedUp c₀))) (told : ups xs = [.never why])
    (taken : ∀ b, .offered b ∉ xs) (gave : ipNativeRoutedUp c₀ e ≠ [])
    (sized : ∀ most, why = .TooLarge most → NamesMost c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l e most) :
    IpPassed c₀ e4₀ g4 g6 six₀ ctor (l ++ [e]) (h ++ xs) where
  left := passed.left.append taken
  named u inside := (List.mem_append.mp inside).elim (passed.named u) fun new => by
    have := mem_ups.mpr new
    rw [told] at this
    cases List.mem_singleton.mp this
  sized i most here := by
    rw [ups_append, told] at here
    rcases Nat.lt_or_ge i (ups h).length with old | new
    · rw [List.getElem?_append_left old] at here
      obtain ⟨done, e', later, rfl, rest⟩ := passed.sized i most here
      exact ⟨done, e', later ++ [e], by simp, rest⟩
    · rw [List.getElem?_append_right new, List.getElem?_singleton] at here
      split at here <;> cases here
      exact ⟨l, e, [], rfl, by rw [← up.length_eq]; omega, gave, sized most rfl⟩

end StackGlue.Poll
