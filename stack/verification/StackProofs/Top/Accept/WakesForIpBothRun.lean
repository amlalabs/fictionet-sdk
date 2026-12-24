import StackProofs.Top.Accept.WakesForIpRun
import StackProofs.Top.Accept.WakesForIpDuties

/-! # Row 31 of the whole-stack statement, IP: the field `ip` of `WakesFor` for the running stack

`WakesFor.ip`: `∀ t, Deadline (ipRules s) r.ipLog t ∨ Deadline (ipDuties s) r.ipLog t → Before from_ due t`,
with `from_` and `due` as `PollSays` gives them for `.wakeAt` and `.wakeIn`. It is said of the running
stack: for a network the public constructor made, at every call of every trace, for every step of the
model for that call and the records with what that step added (as `RunFrom` carries them, and as
`CallShows.polled` reads them), and every step the call shows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The field `ip` of `WakesFor` as `PollSays` asks it of the step. -/
def WakeIpBoth (s : Settings) (r : Records) (step : Step) : Prop :=
  match step.call with
  | .wakeAt asked due => ∀ t, Deadline (ipRules s) r.ipLog t ∨ Deadline (ipDuties s) r.ipLog t →
      Before (countsFrom step.now asked.micros.val) (due.map (·.micros.val)) t
  | .wakeIn asked wait => ∀ t, Deadline (ipRules s) r.ipLog t ∨ Deadline (ipDuties s) r.ipLog t →
      Before (countsFrom step.now asked.micros.val)
        (wait.map fun d => countsFrom step.now asked.micros.val + d.micros.val) t
  | _ => True

/-- The field for one call, at the model and the records after it. -/
theorem WakeIpBoth.of_call {s : Settings} {before after : p.State} (call : PublicCall p before after)
    {next : PublicModel p} (there : PublicReached p after next) (table : TcpTableReady p.tcp after.sockets.tcp)
    {r : Records} (settings : s.ip = next.base.ipCfg) (logs : r.ipLog = next.ipLog)
    {step : Step} (shown : StepOf call step) : WakeIpBoth s r step := by
  have rules : WakeIp s r step := WakeIp.of_call call there table settings logs shown
  unfold WakeIpBoth
  unfold WakeIp at rules
  rw [shown.said] at rules ⊢
  cases call with
  | pollAt asked due nextIface ran =>
    obtain ⟨-, rfl⟩ := PollAtRead.of_run ran
    have here : PublicReached p before next := there
    have duties := wakeAt_ip_duties (s := s) (r := r) here logs table settings ran shown
    show ∀ t, Deadline (ipRules s) r.ipLog t ∨ Deadline (ipDuties s) r.ipLog t →
      Before (countsFrom step.now asked.micros.val) (due.map (·.micros.val)) t
    intro t deadline
    rcases deadline with deadline | deadline
    · exact rules t deadline
    · exact duties t deadline
  | pollDelay asked wait nextIface ran =>
    obtain ⟨-, rfl⟩ := PollDelayRead.of_run ran
    have here : PublicReached p before next := there
    have duties := wakeIn_ip_duties (s := s) (r := r) here logs table settings ran shown
    show ∀ t, Deadline (ipRules s) r.ipLog t ∨ Deadline (ipDuties s) r.ipLog t →
      Before (countsFrom step.now asked.micros.val)
        (wait.map fun d => countsFrom step.now asked.micros.val + (d.micros.val : Int)) t
    intro t deadline
    rcases deadline with deadline | deadline
    · exact rules t deadline
    · exact duties t deadline
  | _ => exact True.intro

/-- The field at every call of the trace, from the model `m` and the records `r`: for every step of the
model for the call and what it added to the records. -/
def WakeIpBothFrom (s : Settings) :
    {before after : p.State} → PublicTrace p before after → PublicModel p → Records → Prop
  | _, _, .nil _, _, _ => True
  | _, _, @PublicTrace.cons _ _ middle _ call rest, m, r =>
    ∀ next seen, call.Valid p m next seen → PublicReached p middle next → ∀ items : List UdpItem,
      (∀ step, StepOf call step → WakeIpBoth s (r.and (recordsSeen seen items)) step) ∧
      WakeIpBothFrom s rest next (r.and (recordsSeen seen items))

/-- From a reached state with the TCP table kept, whose model has the settings and the log. -/
theorem WakeIpBothFrom.of_reached (s : Settings) {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p} {r : Records}, PublicReached p before m → PublicTcpTableKept p before.sockets.tcp →
      s.ip = m.base.ipCfg → r.ipLog = m.ipLog → WakeIpBothFrom s calls m r := by
  induction calls with
  | nil state => intro m r _ _ _ _; trivial
  | cons call rest ih =>
    intro m r reached table settings logs next seen valid there items
    have kept := reached.tcpTableKept table call
    have settings' : s.ip = next.base.ipCfg := by rw [valid.follows.base]; exact settings
    have logs' : (r.and (recordsSeen seen items)).ipLog = next.ipLog := by
      show r.ipLog ++ PublicObservation.ipSteps seen = _
      rw [valid.follows.ipLog, logs]
    exact ⟨fun step shown => WakeIpBoth.of_call call there kept.ready settings' logs' shown,
      ih there kept settings' logs'⟩

/-- **Row 31, the field `ip`, for the running stack.** A network the public constructor made, any
settings it was made as asked with, any trace of public calls from it: the network has a start model it
is reached at, and for every such model the field holds at every call, from the empty records of
`Replay.nil`. `made_as_asked` gives such settings for every start. -/
theorem wake_ip_both_run {o : Offsets} {initial final : p.State} {start : PublicNetStart p initial} {s : Settings}
    (asked : MadeAsAsked o start s) (calls : PublicTrace p initial final) :
    (∃ m, p.InitialModel start m ∧ PublicReached p initial m) ∧
      ∀ m, p.InitialModel start m → PublicReached p initial m → WakeIpBothFrom s calls m {} :=
  ⟨public_net_constructed_reached start, fun _ made reached =>
    WakeIpBothFrom.of_reached s calls reached (start.tcpTableKept reached) (asked.base_ip made) made.ipLog.symm⟩

#print axioms wake_ip_both_run

end StackAcceptJoin
