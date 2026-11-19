import TcpEngineSpec.Stamps
import TcpEngineSpec.Capacity

/-!
# The timestamp-history invariant of an engine (E10)

`EStamp e` is E10 with the send-side invariant it is proved from: the TCB
and any saved TIME-WAIT TCB are `Stamped`, and the engine keeps `Side` for
its IP queue capacity and some send buffer and arrival bound. The machine's
`Inv` carries it (`TcpEngineSpec/Shell.lean`), so every step theorem of the
engine is given it (`Machines.StepRefines` passes the cores only the
relation and `Inv`).

`Stamps.step_stamped` asks for `Side S Y D` of check 5, whose `Y` bounds
the retained SYN by the size of an arrival. A machine arrival has no fixed
bound, so `EStamp` carries `Side` for some `S` and `Y`: each step widens `Y`
to the size of the event it takes (`eventSize`), which `Side` allows, since
`Y` only bounds what was retained before.

RFC 7323 section 4 and RFC 6298 section 3: a record at or below SND.UNA
exists only while SND.UNA = SND.NXT, and every record above SND.UNA is the
end of a retransmission-queue entry.
-/

namespace TcpSpec

open TcpSpec.SendReach (Side EngineSide EventFits)
open TcpSpec.Stamps (Stamped EngineStamped)

set_option autoImplicit false

/-- The size of the arrival an event carries: its payload octets and option
cells (what `Side`'s retained-SYN bound counts). Other events carry none. -/
def eventSize : Event → Nat
  | .segment a _ => a.segment.data.length + Scoreboard.optionCells a.segment
  | .request syn _ => syn.segment.data.length + Scoreboard.optionCells syn.segment
  | _ => 0

theorem eventFits_size (Y : Nat) (e : Event) : EventFits (max Y (eventSize e)) e := by
  cases e <;> simp [EventFits, eventSize]

/-- `Side` with a larger arrival bound. -/
theorem Side.widenY {S Y Y' D : Nat} {t : Tcb} (h : Side S Y D t) (le : Y ≤ Y') :
    Side S Y' D t := by
  have o : SendReach.Ok S Y D (SendReach.view t) := h
  exact ⟨o.cap, o.room, o.chain, o.idle, o.syns, o.fins, o.finNone, o.synSent, o.order,
    o.flight, o.tsNodup, o.tsLen, o.tsUpper, o.sackRange, o.sackHist, o.deferred, o.deferredLen,
    fun p r => (o.retained p r).trans le⟩

theorem EngineSide.widenY {S Y Y' Q : Nat} {e : Engine} (h : EngineSide S Y Q e) (le : Y ≤ Y') :
    EngineSide S Y' Q e :=
  ⟨Side.widenY h.1 le, fun old p => ⟨Side.widenY (h.2 old p).1 le, (h.2 old p).2⟩⟩

/-- E10 with the send-side invariant it is proved from: the TCB and any
saved TIME-WAIT TCB are `Stamped`, and the engine keeps `Side` for its IP
queue capacity and some send buffer and arrival bound. -/
def EStamp (e : Engine) : Prop :=
  EngineStamped e ∧ ∃ S Y, EngineSide S Y e.ipCapacity e

/-- One step of the spec whose result is queued and fits. -/
theorem EStamp.queue {e : Engine} {c : Choice} {time : Tick} {ev : Event} (h : EStamp e)
    (fits : (enqueue e (step e.tcb c time ev)).Fits) :
    EStamp (enqueue e (step e.tcb c time ev)) := by
  obtain ⟨ok, S, Y, side⟩ := h
  have sideY := EngineSide.widenY side (Nat.le_max_left Y (eventSize ev))
  have st := SendReach.step_side e.tcb c time ev sideY.1 (eventFits_size Y ev)
  have cap := (enqueue_capacity e (step e.tcb c time ev)).1
  refine ⟨Stamps.enqueue_stamped e _ ok (Stamps.step_stamped e.tcb c time ev side.1 ok.1), S,
    max Y (eventSize ev), ?_⟩
  rw [cap]
  exact SendReach.enqueue_side e _ sideY st.1 fits (Nat.le_of_eq cap)

/-- Moving the clock keeps `EStamp`. -/
theorem EStamp.advance {e : Engine} (h : EStamp e) (time : Tick) :
    EStamp { e with tcb := advance e.tcb time } := by
  obtain ⟨ok, S, Y, side⟩ := h
  exact ⟨⟨ok.1.of_kv rfl, ok.2⟩, S, Y, ⟨side.1.of_view rfl, side.2⟩⟩

/-- `EStamp` reads neither output queue: pulling one keeps it. -/
theorem EStamp.queues {e : Engine} (h : EStamp e) (ip : List IpOutput) (user : List Effect) :
    EStamp { e with ipQueue := ip, userQueue := user } := h

end TcpSpec
