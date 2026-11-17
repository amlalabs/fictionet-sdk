import EndToEndDriver
import ConnectedControl
import ConnectedUdp

namespace EndToEnd
open Composition Connections

/-- Pending values are proof state. A driver can represent a retained packet
by a buffer and an offset. It need only establish the relation after each
actual call, including the refused suffix returned by that call. -/
structure Wiring (d : Driver S) where
  writer : Writer
  lawful : WriterLaw writer
  represents : S → Queues → Prop
  start : represents d.start empty
  call : ∀ {s e t q}, d.call s e t → represents s q →
    ∃ original, Check q (movesWith original writer e.call) ∧
      represents t (finish q (movesWith original writer e.call))

theorem Wiring.checks {d : Driver S} (wire : Wiring d) (run : Path d.call s cs t)
    (rel : wire.represents s q) :
    ∃ annotated : List WithContext, annotated.map Prod.fst = cs ∧ Check q (annotatedMoves wire.writer annotated) := by
  induction run generalizing q with
  | nil => exact ⟨[], rfl, trivial⟩
  | cons called _ ih =>
    obtain ⟨original, one, remaining⟩ := wire.call called rel
    obtain ⟨rest, visible, checked⟩ := ih remaining
    exact ⟨(_, original) :: rest, congrArg (List.cons _) visible,
      (check_append _ _ _).mpr ⟨one, checked⟩⟩

structure ClockContract (d : Driver S) where
  last : S → Nat
  dnsTick : S → Nat
  start : last d.start = 0 ∧ dnsTick d.start = 0
  stamp : ∀ {s e t}, d.call s e t → onClock (last s) (dnsTick s) e ∧
    last t = e.time ∧ dnsTick t = nextDnsTick (dnsTick s) e

theorem ClockContract.path {d : Driver S} (clock : ClockContract d) (run : Path d.call s cs t) :
    Timely (clock.last s) (clock.dnsTick s) cs := by
  induction run with
  | nil => trivial
  | cons called _ ih =>
    obtain ⟨stamp, tick, dns⟩ := clock.stamp called
    exact ⟨stamp, tick ▸ dns ▸ ih⟩

/-- Implementation obligation for the selected loss-free schedule. The
control transcript, all wire and application outcomes, and every layer's
transitions have separate closed proofs. This hypothesis binds that exact
trace to an implementation of the evaluator loop. -/
def RunsControl (d : Driver S) : Prop := ∃ s, Path d.call d.start Control.calls s

theorem dns_end_to_end (d : Driver S) (outside : NetworkSpec.Port → Prop)
    (layers : DriverLayers d) (edge : CanCapture d) (clock : ClockContract d)
    (recorder : RecorderContract d) (wire : Wiring d) (scheduled : RunsControl d) :
    DnsEndToEnd d.executes outside := by
  refine ⟨admits_ingress edge, ?_, ?_⟩
  · intro h exec
    have conforms := layers.conforms exec
    have logged := recorder.log exec
    obtain ⟨_, run, _⟩ := exec
    obtain ⟨events, visible, checks⟩ := wire.checks run wire.start
    have linked := connected_of_local_checks wire.writer wire.lawful h events visible checks
    exact ⟨by simpa only [clock.start.1, clock.start.2] using clock.path run, conforms, linked,
      udp_on_wire conforms linked,
      logged, no_egress conforms.routed⟩
  · obtain ⟨s, run⟩ := scheduled
    have log := recorder.path run
    rw [recorder.start, List.nil_append, ← Control.exact_log] at log
    exact ⟨Control.history, ⟨s, run, log.symm⟩, Control.controls⟩

/-- Closed control at the specification/translation boundary: one routed
execution, one UDP runtime, one IP state path and one DNS server, with the
same values crossing every FIFO in order. -/
theorem verified_control : Conforms Control.history ∧ Connected Control.history ∧
    Timely 0 0 Control.calls ∧ Control.history.persisted = Control.calls.flatMap capture ∧
    Controls Control.history := by
  refine ⟨Control.control_run.1, Control.connected, ?_, Control.exact_log, Control.controls⟩
  simp [Control.calls, Control.schedule, Control.cycle, Control.networkLeg,
    Timely, onClock, nextDnsTick, NetworkSpec.Limit, Control.sample, Ingress.input]

#print axioms dns_end_to_end
#print axioms verified_control
end EndToEnd
