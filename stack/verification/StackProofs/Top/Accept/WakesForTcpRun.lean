import StackProofs.Top.Accept.WakesForDeadlines
import StackProofs.Top.Accept.ProgramTrace
import StackProofs.Top.Glue.PollReturnsTcpTable

/-! # Row 31 of the whole-stack statement, TCP: `poll_at` and `poll_delay` answer before every deadline of TCP's rules

`WakesFor.tcp`: `∀ t, Deadline (tcpRules o s) r.tcpLog t → Before from_ due t`, with `from_` and `due`
as `PollSays` gives them for `.wakeAt` and `.wakeIn`: at every call of a trace, for every step of the
model for that call and the records with what that step added, and every step the call shows.

This file has the trace part: from a reached state whose model has TCP's rules of the text as the form
TCP is proved against, and TCP's log as the records'. The start is in WakesForTcpStart.lean. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- `WakesFor.tcp` as `PollSays` asks it of the step. -/
def WakeTcp (o : Offsets) (s : Settings) (r : Records) (step : Step) : Prop :=
  match step.call with
  | .wakeAt asked due => ∀ t, Deadline (tcpRules o s) r.tcpLog t →
      Before (countsFrom step.now asked.micros.val) (due.map (·.micros.val)) t
  | .wakeIn asked wait => ∀ t, Deadline (tcpRules o s) r.tcpLog t →
      Before (countsFrom step.now asked.micros.val)
        (wait.map fun d => countsFrom step.now asked.micros.val + d.micros.val) t
  | _ => True

/-- The arm for one call, at the model and the records after it. -/
theorem WakeTcp.of_call (o : Offsets) {s : Settings} {before after : p.State} (call : PublicCall p before after)
    {next : PublicModel p} (there : PublicReached p after next) (table : TcpTableReady p.tcp after.sockets.tcp)
    {r : Records} (settings : tcpRules o s = TcpLayerTopJoin.openResolutionFormWithSettle next.base.tcpCfg next.base.mtu next.base.tcpKey
      next.base.cookieKey) (logs : r.tcpLog = next.tcpLog)
    {step : Step} (shown : StepOf call step) : WakeTcp o s r step := by
  unfold WakeTcp
  rw [shown.said]
  cases call with
  | pollAt asked due nextIface ran =>
    obtain ⟨-, rfl⟩ := PollAtRead.of_run ran
    have here : PublicReached p before next := there
    have inTime := wakeAt_in_time here table ran shown
    show ∀ t, Deadline (tcpRules o s) r.tcpLog t →
      Before (countsFrom step.now asked.micros.val) (due.map (·.micros.val)) t
    intro t deadline
    rw [logs] at deadline
    rw [settings] at deadline
    exact inTime.tcp t deadline
  | pollDelay asked wait nextIface ran =>
    obtain ⟨-, rfl⟩ := PollDelayRead.of_run ran
    have here : PublicReached p before next := there
    have inTime := wakeIn_in_time here table ran shown
    show ∀ t, Deadline (tcpRules o s) r.tcpLog t →
      Before (countsFrom step.now asked.micros.val)
        (wait.map fun d => countsFrom step.now asked.micros.val + (d.micros.val : Int)) t
    intro t deadline
    rw [logs] at deadline
    rw [settings] at deadline
    exact inTime.tcp t deadline
  | _ => exact True.intro

/-- The arm at every call of the program trace, from the model `m` and the records `r`. -/
def WakeTcpFrom (o : Offsets) (s : Settings) :
    {iface last : p.Iface} → {sockets final : p.Sockets} →
      ProgramTrace p iface sockets last final → PublicModel p → Records → Prop
  | _, _, _, _, .nil _ _, _, _ => True
  | _, _, _, _, @ProgramTrace.cons _ _ iface' _ _ sockets' _ _ driver _ left call rest, m, r =>
    ∀ next seen, call.Valid (p.on driver) (modelOn m driver) next seen →
      PublicReached (p.on driver) ⟨iface', left, sockets'⟩ next → ∀ items : List UdpItem,
      (∀ step, StepOf call step → WakeTcp o s (r.and (recordsSeen seen items)) step) ∧
      WakeTcpFrom o s rest (modelBack next) (r.and (recordsSeen seen items))

/-- From a reached state with the TCP table kept, whose model has the settings and the log. -/
theorem WakeTcpFrom.of_reached (o : Offsets) (s : Settings) {iface last : p.Iface}
    {sockets final : p.Sockets} (calls : ProgramTrace p iface sockets last final) {dev : p.D}
    {m : PublicModel p} {r : Records} (reached : PublicReached p ⟨iface, dev, sockets⟩ m)
    (table : PublicTcpTableKept p sockets.tcp)
    (settings : tcpRules o s = TcpLayerTopJoin.openResolutionFormWithSettle m.base.tcpCfg m.base.mtu
      m.base.tcpKey m.base.cookieKey) (logs : r.tcpLog = m.tcpLog) : WakeTcpFrom o s calls m r :=
  ProgramTrace.along (p := p)
    (Inv := fun _ _ m (r : Records) =>
      tcpRules o s = TcpLayerTopJoin.openResolutionFormWithSettle m.base.tcpCfg m.base.mtu
        m.base.tcpKey m.base.cookieKey ∧ r.tcpLog = m.tcpLog)
    (Goal := fun calls m r => WakeTcpFrom o s calls m r)
    (fun _ _ _ => trivial)
    (fun {iface _ _ sockets _ _ _ _ _ _ call _ _ r} reached table ⟨settings, logs⟩ ih next seen valid there items => by
      have kept := reached.tcpTableKept table call
      have settings' : tcpRules o s = TcpLayerTopJoin.openResolutionFormWithSettle next.base.tcpCfg next.base.mtu
          next.base.tcpKey next.base.cookieKey := by rw [valid.follows.base]; exact settings
      have logs' : (r.and (recordsSeen seen items)).tcpLog = next.tcpLog := by
        show r.tcpLog ++ PublicObservation.tcpSteps seen = _
        rw [valid.follows.tcpLog, logs]
        rfl
      exact ⟨fun step shown => WakeTcp.of_call o call there kept.ready settings' logs' shown,
        ih there kept ⟨settings', logs'⟩⟩)
    calls reached table ⟨settings, logs⟩

end StackAcceptJoin
