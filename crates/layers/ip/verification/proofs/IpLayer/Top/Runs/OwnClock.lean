import IpLayer.Top.Form.Draws4
import LayerOnTime
import IpLayer.Top.Rfc.IpRelClose

/-! # IP's rules at the times that move the clock of IP

A datagram refused inside the host leaves the state as it was, and the clock of IP too, though the record has the time
of the call. `ipOwnClockRfc` is `ipNativeRoutedRfc` with the times of all other events. Its last time is the clock of IP,
and a log can be finished by the one exactly when it can by the other. -/

open Aeneas.Std
open fictionet_layer_ip
open FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace IpLayerTop

/-- A datagram refused inside the host. -/
@[simp] def IpNativeRoutedEv.refusedInside : IpNativeRoutedEv → Bool
  | .inHost _ (.send4Refused ..) _ | .inHost _ (.send6Refused ..) _ => true
  | _ => false

/-- The time of an event that moves the clock of IP. -/
def ipMovesTo (c₀ : Config) : IpNativeRoutedEv → Option Nat
  | .inHost _ (.send4Refused ..) _ | .inHost _ (.send6Refused ..) _ => none
  | e => ipNativeRoutedTime c₀ e

/-- No event has a time before that of an earlier one. -/
def TimesRise {E B U W D : Type} (r : Rfc E B U W D) (log : List E) : Prop :=
  ∀ before e after t, log = before ++ e :: after → r.time e = some t → r.latest before ≤ t

theorem TimesRise.of_append {E B U W D : Type} {r : Rfc E B U W D} {l es : List E} (rise : TimesRise r (l ++ es)) :
    TimesRise r l := fun before e after t is => rise before e (after ++ es) t (by rw [is]; simp)

/-- Where the times never go back, the last time is that of the last event with one. -/
theorem TimesRise.latest {E B U W D : Type} {r : Rfc E B U W D} {l es : List E} {e : E} {t : Nat}
    (rise : TimesRise r (l ++ es)) (at_ : r.At t es) (inside : e ∈ es) (time : r.time e = some t) : r.latest (l ++ es) = t := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem inside
  have first := rise (l ++ before) e after t (by simp) time
  rw [latest_append] at first ⊢
  exact le_antisymm (Nat.max_le.mpr ⟨(Nat.le_max_left _ _).trans first, latest_le_of_at r t _ at_⟩)
    ((le_latest_of_mem r t _ ⟨e, inside, time⟩).trans (Nat.le_max_right _ _))

/-- IP's rules at the times that move its clock. A packet may be left waiting by the text's rules, at the last time of
the record, when the times of the record never go back. -/
def ipOwnClockRfc (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix) :
    Rfc IpNativeRoutedEv Whole.Below Whole.Up Whole.FromTransport Whole.Down :=
  let text := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  { text with
    time := ipMovesTo c₀
    controlOnly := fun log b => TimesRise text log → text.controlOnly log b }

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {l es : List IpNativeRoutedEv} {e : IpNativeRoutedEv} {t t' : Nat}

theorem ipMovesTo_outside (moves : e.refusedInside = false) : ipMovesTo c₀ e = ipNativeRoutedTime c₀ e := by
  unfold ipMovesTo
  split
  · cases moves
  · cases moves
  · rfl

theorem ipMovesTo_some (time : ipMovesTo c₀ e = some t) : ipNativeRoutedTime c₀ e = some t := by
  unfold ipMovesTo at time
  split at time
  · cases time
  · cases time
  · exact time

/-- The clock of IP is at most the last time of the record. -/
theorem ipOwnClock_latest_le : ∀ l, (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest l ≤ (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest l
  | [] => Nat.le_refl 0
  | e :: l => by
    refine max_le_max ?_ (ipOwnClock_latest_le l)
    change (ipMovesTo c₀ e).getD 0 ≤ (ipNativeRoutedTime c₀ e).getD 0
    cases time : ipMovesTo c₀ e with
    | none => exact Nat.zero_le _
    | some _ => rw [ipMovesTo_some time]

theorem ipOwnClock_at (at_ : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es) : (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).At t es :=
  fun e inside _ time => at_ e inside _ (ipMovesTo_some time)

/-- Where no datagram was refused inside the host the times are the text's. -/
theorem ipOwnClock_at_outside (moves : ∀ e ∈ es, e.refusedInside = false) (at_ : (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).At t es) :
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es :=
  fun e inside _ time => at_ e inside _ ((ipMovesTo_outside (moves e inside)).trans time)

theorem ipOwnClock_kept {h} : Kept (ipOwnClockRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h ↔
    Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h :=
  ⟨fun kept => ⟨kept.allowed, kept.below, kept.above, kept.up, kept.down⟩,
    fun kept => ⟨kept.allowed, kept.below, kept.above, kept.up, kept.down⟩⟩

/-- A refused datagram came from above, so no log is finished by one. -/
theorem ipOwnClock_recoverable :
    (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).Recoverable l t ↔ (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Recoverable l t := by
  refine ⟨fun ⟨ext, own, later, finished⟩ => ⟨ext, own, fun e inside _ time => later e inside _ ?_, finished⟩,
    fun ⟨ext, own, later, finished⟩ => ⟨ext, own, fun e inside _ time => later e inside _ (ipMovesTo_some time), finished⟩⟩
  have above : ipNativeRoutedAbove c₀ e = [] := (own e inside).2
  refine (ipMovesTo_outside ?_).trans time
  unfold IpNativeRoutedEv.refusedInside
  split
  · cases above
  · cases above
  · rfl

theorem ipOwnClock_onTime :
    OnTime (ipOwnClockRfc c₀ e4₀ g4 g6 six₀) l es t t' ↔ OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l es t t' :=
  imp_congr ipOwnClock_recoverable ipOwnClock_recoverable

/-- A wake before each deadline from the time of the clock is so from the last time of the record. -/
theorem ipOwnClock_wakeBefore {w : U64} (before : WakeBefore (ipOwnClockRfc c₀ e4₀ g4 g6 six₀) l w) :
    WakeBefore (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l w :=
  fun can t late => before (ipOwnClock_recoverable.2 (can.mono (ipOwnClock_latest_le l))) t (late ∘ ipOwnClock_recoverable.1)

end IpLayerTop
