import TcpLayer.Lemmas.Timers.Tick.Close.Log

/-! # The events TCP's timers put in the log

`Layer::prepare` runs the due timers, restarts idle windows and moves an owed reset into the queue.
`TimerMade` says what holds for every event those steps log: it is TCP's own, and it is no deferral. -/

open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopTimersTickCloseLog

set_option autoImplicit false

namespace TcpLayerTopInv

variable {B U W D : Type} {r : Rfc (CallsEv Msg) B U W D} {t : Nat} {es es' : List (CallsEv Msg)}

/-- An event of this side alone that is no deferral. -/
def TimerMade (r : Rfc (CallsEv Msg) B U W D) (e : CallsEv Msg) : Prop :=
  r.Own e ∧ ∀ time nm, e ≠ .deferred time nm

theorem own_of_timerMade (made : ∀ e ∈ es, TimerMade r e) : ∀ e ∈ es, r.Own e :=
  fun e member => (made e member).1

/-- What a timer logs for a record (`closeEv`) is no deferral. -/
theorem timerMade_of_closeEvs {nm : Nat} {p : Lookup.Pair AddressesRoutes.Address}
    {E : List (Entry Msg)} (own : ∀ e ∈ E.map (closeEv nm p), r.Own e) :
    ∀ e ∈ E.map (closeEv nm p), TimerMade r e := by
  intro e member
  refine ⟨own e member, fun time nm same => ?_⟩
  obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
  cases entry <;> cases same

/-- Every event of `es` is made by a timer, and the timed ones happened at `t`. -/
def MadeAt (r : Rfc (CallsEv Msg) B U W D) (t : Nat) (es : List (CallsEv Msg)) : Prop :=
  ∀ e ∈ es, (∀ t', r.time e = some t' → t' = t) ∧ TimerMade r e

theorem MadeAt.of_at (timed : r.At t es) (made : ∀ e ∈ es, TimerMade r e) : MadeAt r t es :=
  fun e member => ⟨timed e member, made e member⟩

theorem MadeAt.at (made : MadeAt r t es) : r.At t es := fun e member => (made e member).1

theorem MadeAt.append (first : MadeAt r t es) (second : MadeAt r t es') : MadeAt r t (es ++ es') :=
  fun e member => (List.mem_append.mp member).elim (first e) (second e)

theorem MadeAt.no_deferral (made : MadeAt r t es) (time nm : Nat) : .deferred time nm ∉ es :=
  fun member => (made _ member).2.2 time nm rfl

/-- The tick of the host's clock is made by the timers. -/
theorem MadeAt.of_clock {receiveBytes : Nat → Aeneas.Std.Usize} {deviceMtu : Aeneas.Std.U32}
    {key : Aeneas.Std.Array Aeneas.Std.U8 32#usize} {cookieKey : Option TcpCookieKey}
    {moved : Prop} [Decidable moved] {tick : Nat}
    (timed : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).At t
      (if moved then [.clockTick tick] else [])) :
    MadeAt (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) t
      (if moved then [.clockTick tick] else []) := by
  refine .of_at timed fun e member => ?_
  split at member
  · obtain rfl := List.mem_singleton.mp member
    exact ⟨⟨rfl, rfl⟩, nofun⟩
  · cases member

end TcpLayerTopInv

#print axioms TcpLayerTopInv.MadeAt.of_clock
