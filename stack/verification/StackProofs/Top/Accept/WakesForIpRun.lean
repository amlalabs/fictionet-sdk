import StackProofs.Top.Accept.WakesForDeadlines
import StackProofs.Top.Accept.BaseIpAsAsked
import StackProofs.Top.Accept.ProgramTrace
import StackProofs.Top.Glue.PollNetTraceStartReached
import StackProofs.Top.Glue.PollReturnsTcpTable

/-! # Row 31 of the whole-stack statement, IP: `poll_at` and `poll_delay` answer before every deadline of IP's rules

The first arm of `WakesFor.ip`: `∀ t, Deadline (ipRules s) r.ipLog t → Before from_ due t`, with
`from_` and `due` as `PollSays` gives them for `.wakeAt` and `.wakeIn`. Here it is said of the running
stack: for a network the public constructor made, at every call of every trace, for every step of
the model for that call and the records with what that step added (as `RunFrom` carries them, and as
`CallShows.polled` reads them), and every step the call shows.

The second arm (IP's duties) is not here: it waits for I8. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The first arm of `WakesFor.ip` as `PollSays` asks it of the step. -/
def WakeIp (s : Settings) (r : Records) (step : Step) : Prop :=
  match step.call with
  | .wakeAt asked due => ∀ t, Deadline (ipRules s) r.ipLog t →
      Before (countsFrom step.now asked.micros.val) (due.map (·.micros.val)) t
  | .wakeIn asked wait => ∀ t, Deadline (ipRules s) r.ipLog t →
      Before (countsFrom step.now asked.micros.val)
        (wait.map fun d => countsFrom step.now asked.micros.val + d.micros.val) t
  | _ => True

/-- The arm for one call, at the model and the records after it. -/
theorem WakeIp.of_call {s : Settings} {before after : p.State} (call : PublicCall p before after)
    {next : PublicModel p} (there : PublicReached p after next) (table : TcpTableReady p.tcp after.sockets.tcp)
    {r : Records} (settings : s.ip = next.base.ipCfg) (logs : r.ipLog = next.ipLog)
    {step : Step} (shown : StepOf call step) : WakeIp s r step := by
  unfold WakeIp
  rw [shown.said]
  cases call with
  | pollAt asked due nextIface ran =>
    obtain ⟨-, rfl⟩ := PollAtRead.of_run ran
    have here : PublicReached p before next := there
    have inTime := wakeAt_in_time here table ran shown
    show ∀ t, Deadline (ipRules s) r.ipLog t →
      Before (countsFrom step.now asked.micros.val) (due.map (·.micros.val)) t
    intro t deadline
    rw [logs] at deadline
    change Deadline (IpLayerTop.ipNativeRoutedRfc s.ip [] [] [] publicInitialSix) next.ipLog t at deadline
    rw [settings] at deadline
    exact inTime.ip t deadline
  | pollDelay asked wait nextIface ran =>
    obtain ⟨-, rfl⟩ := PollDelayRead.of_run ran
    have here : PublicReached p before next := there
    have inTime := wakeIn_in_time here table ran shown
    show ∀ t, Deadline (ipRules s) r.ipLog t →
      Before (countsFrom step.now asked.micros.val)
        (wait.map fun d => countsFrom step.now asked.micros.val + (d.micros.val : Int)) t
    intro t deadline
    rw [logs] at deadline
    change Deadline (IpLayerTop.ipNativeRoutedRfc s.ip [] [] [] publicInitialSix) next.ipLog t at deadline
    rw [settings] at deadline
    exact inTime.ip t deadline
  | _ => exact True.intro

/-- The arm at every call of the program trace, from the model `m` and the records `r`: for every
step of the model for the call and what it added to the records. -/
def WakeIpFrom (s : Settings) :
    {iface last : p.Iface} → {sockets final : p.Sockets} →
      ProgramTrace p iface sockets last final → PublicModel p → Records → Prop
  | _, _, _, _, .nil _ _, _, _ => True
  | _, _, _, _, @ProgramTrace.cons _ _ iface' _ _ sockets' _ _ driver _ left call rest, m, r =>
    ∀ next seen, call.Valid (p.on driver) (modelOn m driver) next seen →
      PublicReached (p.on driver) ⟨iface', left, sockets'⟩ next → ∀ items : List UdpItem,
      (∀ step, StepOf call step → WakeIp s (r.and (recordsSeen seen items)) step) ∧
      WakeIpFrom s rest (modelBack next) (r.and (recordsSeen seen items))

/-- From a reached state with the TCP table kept, whose model has the settings and the log. -/
theorem WakeIpFrom.of_reached (s : Settings) {iface last : p.Iface} {sockets final : p.Sockets}
    (calls : ProgramTrace p iface sockets last final) {dev : p.D} {m : PublicModel p} {r : Records}
    (reached : PublicReached p ⟨iface, dev, sockets⟩ m) (table : PublicTcpTableKept p sockets.tcp)
    (settings : s.ip = m.base.ipCfg) (logs : r.ipLog = m.ipLog) : WakeIpFrom s calls m r :=
  ProgramTrace.along (p := p) (Inv := fun _ _ m (r : Records) => s.ip = m.base.ipCfg ∧ r.ipLog = m.ipLog)
    (Goal := fun calls m r => WakeIpFrom s calls m r)
    (fun _ _ _ => trivial)
    (fun {iface _ _ sockets _ _ _ _ _ _ call _ _ r} reached table ⟨settings, logs⟩ ih next seen valid there items => by
      have kept := reached.tcpTableKept table call
      have settings' : s.ip = next.base.ipCfg := by rw [valid.follows.base]; exact settings
      have logs' : (r.and (recordsSeen seen items)).ipLog = next.ipLog := by
        show r.ipLog ++ PublicObservation.ipSteps seen = _
        rw [valid.follows.ipLog, logs]
        rfl
      exact ⟨fun step shown => WakeIp.of_call call there kept.ready settings' logs' shown,
        ih there kept ⟨settings', logs'⟩⟩)
    calls reached table ⟨settings, logs⟩

/-- **Row 31, IP's rules, for the running stack.** A network the public constructor made, any
settings it was made as asked with, any program trace of public calls from it: the network has a
start model it is reached at, and for every such model the arm holds at every call, from the empty
records of `Replay.nil`. `made_as_asked` gives such settings for every start. -/
theorem wake_ip_run {o : Offsets} {initial : p.State} {start : PublicNetStart p initial} {s : Settings}
    (asked : MadeAsAsked o start s) {last : p.Iface} {final : p.Sockets}
    (calls : ProgramTrace p initial.ifaceState initial.sockets last final) :
    (∃ m, p.InitialModel start m ∧ PublicReached p initial m) ∧
      ∀ m, p.InitialModel start m → PublicReached p initial m → WakeIpFrom s calls m {} :=
  ⟨public_net_constructed_reached start, fun _ made reached =>
    WakeIpFrom.of_reached s calls reached (start.tcpTableKept reached) (asked.base_ip made) made.ipLog.symm⟩

#print axioms wake_ip_run

end StackAcceptJoin
