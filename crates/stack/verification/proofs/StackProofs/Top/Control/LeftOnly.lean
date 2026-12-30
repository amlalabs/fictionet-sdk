import IpLayer.Top.Form.Draws4
import IpLayer.Top.Form.NamesProtocol
import IpLayer.Top.Runs.OwnClock
import StackProofs.Lemmas.LeftOnly
import StackProofs.Top.Control.History

/-! # Why IP left each packet alone

`IpLeftOnly`: the clause of the whole-stack statement on the packets IP left alone, where every event of the
record up to there is covered (`CoveredEvent`), as in `Controlled`. `IpPassed` has with it that each datagram went up with the
protocol its header names. -/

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

/-- What crosses in a call that leaves no packet alone: a datagram goes up with the protocol its header names. -/
@[simp] def IpCrosses : IpEv → Prop
  | .offered _ => False
  | .up (.record u) => UpNamed u
  | _ => True

/-- So does what an arrival is answered with. -/
theorem crosses_answer {a : fictionet_core.layer.Arrival RfcFormIpReading.IpLayerUp fictionet_interface_packets.Taken}
    (named : ∀ u, a = .Up u → UpNamed u) : ∀ e ∈ answer a, IpCrosses e := by
  cases a with
  | Up u => simpa [answer] using named u rfl
  | _ => simp [answer]

/-- What passed IP's boundaries: why each packet was left alone, and the protocol of each datagram that went up. -/
structure IpPassed (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix)
    (ctor : Whole.State → Prop) (l : List IpNativeRoutedEv) (h : List IpEv) : Prop where
  left : IpLeftOnly c₀ e4₀ g4 g6 six₀ ctor l h
  named : ∀ u, .up (.record u) ∈ h → UpNamed u

variable {more : List IpNativeRoutedEv} {xs : List IpEv}

theorem IpPassed.nil (l : List IpNativeRoutedEv) : IpPassed c₀ e4₀ g4 g6 six₀ ctor l [] := ⟨.nil l, nofun⟩

theorem IpPassed.append (passed : IpPassed c₀ e4₀ g4 g6 six₀ ctor l h) (crosses : ∀ e ∈ xs, IpCrosses e) :
    IpPassed c₀ e4₀ g4 g6 six₀ ctor (l ++ more) (h ++ xs) :=
  ⟨passed.left.append fun _ => crosses _, fun u inside => (List.mem_append.mp inside).elim (passed.named u) (crosses _)⟩

theorem IpPassed.append_log (passed : IpPassed c₀ e4₀ g4 g6 six₀ ctor l h) : IpPassed c₀ e4₀ g4 g6 six₀ ctor (l ++ more) h :=
  ⟨passed.left.append_log, passed.named⟩

theorem IpPassed.append_events (passed : IpPassed c₀ e4₀ g4 g6 six₀ ctor l h) (crosses : ∀ e ∈ xs, IpCrosses e) :
    IpPassed c₀ e4₀ g4 g6 six₀ ctor l (h ++ xs) := by
  simpa using passed.append (more := []) crosses

theorem IpPassed.of_append (passed : IpPassed c₀ e4₀ g4 g6 six₀ ctor l (h ++ xs)) : IpPassed c₀ e4₀ g4 g6 six₀ ctor l h :=
  ⟨passed.left.of_append, fun u inside => passed.named u (List.mem_append_left _ inside)⟩

/-- One packet more is left alone. -/
theorem IpPassed.leave {b} (passed : IpPassed c₀ e4₀ g4 g6 six₀ ctor l h)
    (kept : Kept (ipOwnClockRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (control : (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).controlOnly l (RfcFormIpReading.ipReading.below (downs h) (.record b)))
    (busy : (∀ e ∈ l, CoveredEvent c₀ e) → IpBusy c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) l
      (RfcFormIpReading.ipReading.below (downs h) (.record b))) :
    IpPassed c₀ e4₀ g4 g6 six₀ ctor l (h ++ [.offered b]) :=
  ⟨passed.left.leave kept control busy, fun u inside => passed.named u (by simpa using inside)⟩

end StackGlue.Poll
