import IpLayer.Top.Runs.Routed
import StackProofs.Effect.HardwareAddress
import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.StartsAtStation
import StackProofs.Top.Glue.PollNetTraceStationCallWrites
import StackProofs.Top.Glue.PollNetTraceStartReached
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollNativeUnifiedIpSetting

/-! # The reads of the hardware address and of the reassembly timeout

The text compares both with the state that the rules reach over the records (`LinkNow`, `IpNow`). In
the rules, as in the model, the station's address and the timeout after a log are what the log's own
events last set. So every run that the records have ends with what the native call answers.

The premise is another clause of the text, `RecordsHold`: the records are ones the rules allow, so they have
such a run. It is NOT PROVED here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerForm

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-! ## The station's address after a log -/

/-- The station's address after the events `log`, in the text's rules. -/
def stationAfter (log : List LinkEvent) (start : _root_.Link.Bytes) : _root_.Link.Bytes :=
  log.foldl (fun now e => match e with
    | .station new => new.hw
    | _ => now) start

theorem linkRuns_station {c : _root_.Link.Calls.Config} {log : List LinkEvent} {q : LinkHost}
    (runs : Machines.Rfc.Runs (· = LinkHost.first c) (LinkStep c) log q) :
    q.station.hw = stationAfter log c.station.st.hw := by
  induction runs with
  | nil start => subst start; rfl
  | @snoc _ _ _ e _ step ih =>
    rw [stationAfter, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases e with
    | rule _ => obtain ⟨_, _, _, rfl⟩ := step; exact ih
    | address4 _ | address6 _ _ _ _ => obtain ⟨_, _, rfl⟩ := step; exact ih
    | broadcasts _ | neighbour _ _ => cases step; exact ih
    | station _ => cases step; rfl
    | dropped _ => obtain ⟨_, rfl⟩ := step; exact ih

/-- The station's address after one event of the model's log. -/
private def setBy (now : LinkStationAddress) : LinkConfigEv → LinkStationAddress
  | .directSetAddress address => address
  | _ => now

private theorem linkAddress_append (c : _root_.Link.Calls.Config) (first later : List LinkConfigEv) :
    linkAddress c (first ++ later) = later.foldl setBy (linkAddress c first) := List.foldl_append

/-- The records read each setter of the model as the text's, and no other event as one. -/
private theorem stationAfter_read (log : List LinkConfigEv) (start : LinkStationAddress) :
    stationAfter (log.map linkEventOf) start.hw = (log.foldl setBy start).hw := by
  induction log generalizing start with
  | nil => rfl
  | cons ev rest ih =>
    cases ev with
    | normal e => cases e <;> exact ih start
    | directSetAddress address => exact ih address
    | _ => exact ih start

/-- On Ethernet the native address is the one every run of the text's rules over the records ends with. -/
theorem station_read {state : p.State} {m : PublicModel p} {n : Nat} {r : Records} {q : LinkHost}
    (reached : PublicReached p state m) (starts : StartsAtStation n m) (records : RecordsOf n m r)
    (ethernet : state.ifaceState.stack.link.medium = .Ethernet)
    (runs : Machines.Rfc.Runs (· = LinkHost.first m.base.linkCfg) (LinkStep m.base.linkCfg) r.linkLog q) :
    q.station.hw = state.ifaceState.stack.link.address.val.map _root_.Link.ofWire := by
  rw [linkRuns_station runs, records.linkLog, ← starts.same (reached.lower.medium.symm.trans ethernet),
    stationAfter_read, ← (reached.station_at ethernet).1,
    ← linkAddress_append, List.take_append_drop]

/-! ## The reassembly timeout after a log -/

theorem controlRun_runs {s : Settings} {log : List IpLayerTop.IpNativeRoutedEv} {st : IpLayerTop.IpEvolvedState}
    (run : ControlRun s.ip (ipStart s) log st) : IpLayerTop.IpNativeRoutedRuns s.ip [] [] [] noSix log st := by
  induction run with
  | nil made => exact .nil made
  | next _ step _ _ _ ih => exact .snoc ih step

/-- IP at its history, whether a call of Link is under way or not. -/
theorem reached_ip {state : p.State} {m : PublicModel p} (reached : PublicReached p state m) :
    IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
      state.ifaceState.stack.ip m.ipLog m.ipEvents := by
  rcases reached.lower.lower with staged | still
  · exact staged.ip
  · exact still.ip

/-- The native timeout and `any_ip` are the ones every run of the rules over IP's log ends with. -/
theorem settings_read {state : p.State} {m : PublicModel p} {s : Settings} {st : IpLayerTop.IpEvolvedState}
    (reached : PublicReached p state m) (ip : s.ip = m.base.ipCfg) (run : ControlRun s.ip (ipStart s) m.ipLog st) :
    st.anyIp = state.ifaceState.stack.ip.host.config.any_ip ∧
      st.timeout4 = state.ifaceState.stack.ip.host.config.reassembly_timeout_ms := by
  have native : ∃ st', IpLayerTop.IpNativeRoutedRuns m.base.ipCfg [] [] [] publicInitialSix m.ipLog st' ∧
      state.ifaceState.stack.ip.host.config.any_ip = st'.anyIp ∧
      state.ifaceState.stack.ip.host.config.reassembly_timeout_ms = st'.timeout4 := by
    obtain ⟨c, _, _, _, _, st', at_⟩ := reached_ip reached
    refine ⟨st', at_.runsInit, ?_⟩
    have kept : state.ifaceState.stack.ip.host.config = c := at_.inv.shadowRouted.cfgEq
    rw [kept, at_.cfgBase]
    exact ⟨rfl, rfl⟩
  obtain ⟨st', runs, anyIp, timeout⟩ := native
  have mine := controlRun_runs run
  rw [ip] at mine
  have here := IpLayerTop.ipNativeRoutedRuns_settings mine
  have there := IpLayerTop.ipNativeRoutedRuns_settings runs
  exact ⟨by rw [anyIp, here.1, there.1], by rw [timeout, here.2.2.2, there.2.2.2]⟩

/-- A native run of the reached IP log reads the actual static address and route tables. -/
theorem _root_.StackGlue.Poll.IpNativeUnifiedRel.routing_read {R MB : Usize}
    {nativeIp : StackDriven.IpState R MB} {c₀ e4₀ g4 g6 six₀ ctor log events}
    {st : IpLayerTop.IpEvolvedState}
    (reached : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor nativeIp log events)
    (recorded : IpLayerTop.IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st) :
    st.addrs4 = liveAddrs4 nativeIp ∧
      st.q.six.configured = IpLayerSend.configuredOf nativeIp.host.six ∧
      st.gateway4 = liveGateway4 nativeIp ∧
      st.routes4 = liveRoutes4 nativeIp ∧ st.routes6 = liveRoutes6 nativeIp := by
  obtain ⟨c, _, _, _, _, st', actual⟩ := reached
  obtain ⟨gateway, addrs, routes4, routes6, _, _, six⟩ :=
    IpLayerTop.ipNativeRoutedRuns_det recorded actual.runsInit
  have native := actual.inv.toRoutedInv
  have gatewayRead : liveGateway4 nativeIp = st'.gateway4 :=
    (congrArg (·.gateway4) native.cfgEq).trans (congrArg (·.gateway4) actual.cfgBase)
  exact ⟨addrs.trans (actual.addrs4Eq.trans native.live.1.symm),
    (congrArg (·.configured) six).trans actual.inv.six.configured, gateway.trans gatewayRead.symm,
    routes4.trans (actual.routes4Eq.trans actual.inv.shadowRouted.routes4Take.symm),
    routes6.trans (actual.routes6Eq.trans actual.inv.shadowRouted.routes6Take.symm)⟩

/-- Every control run of the records has the native IP table's static addressing and routes. -/
theorem ip_routing_read {state : p.State} {m : PublicModel p} {s : Settings} {st : IpLayerTop.IpEvolvedState}
    (reached : PublicReached p state m) (ip : s.ip = m.base.ipCfg) (run : ControlRun s.ip (ipStart s) m.ipLog st) :
    st.addrs4 = liveAddrs4 state.ifaceState.stack.ip ∧
      st.q.six.configured = IpLayerSend.configuredOf state.ifaceState.stack.ip.host.six ∧
      st.gateway4 = liveGateway4 state.ifaceState.stack.ip ∧
      st.routes4 = liveRoutes4 state.ifaceState.stack.ip ∧
      st.routes6 = liveRoutes6 state.ifaceState.stack.ip := by
  have recorded := controlRun_runs run
  rw [ip] at recorded
  exact (reached_ip reached).routing_read recorded

/-- Records that hold have a run of Link's rules. -/
theorem linkNow_of_holds {o : Offsets} {s : Settings} {r : Records} (holds : RecordsHold o s r) : LinkNow s r fun _ => True :=
  let ⟨q, runs⟩ := holds.crossed.lower.lower.allowed
  ⟨q, runs, trivial⟩

/-! ## The two arms -/

/-- Each of the two reads is true of the records `r`, when the records hold. -/
structure StoredReadsTrue (o : Offsets) (s : Settings) (r : Records) (step : Step) : Prop where
  hardware : ∀ answer, step.call = .reads (.hardware answer) → RecordsHold o s r →
    ∀ g, ReadsTrue o s r g step (.hardware answer)
  timeout : ∀ wait, step.call = .reads (.reassemblyTimeout wait) → RecordsHold o s r →
    ∀ g, ReadsTrue o s r g step (.reassemblyTimeout wait)

theorem storedReadsTrue (o : Offsets) {s : Settings} {before after : p.State} {m : PublicModel p} {n : Nat}
    {r : Records} (reached : PublicReached p after m) (link : s.link = m.base.linkCfg) (ip : s.ip = m.base.ipCfg)
    (medium : s.medium = m.base.medium) (starts : StartsAtStation n m) (records : RecordsOf n m r)
    (call : PublicCall p before after) {step : Step} (shown : StepOf call step) : StoredReadsTrue o s r step where
  hardware := by
    intro answer said holds g
    rw [shown.said] at said
    cases call <;> simp only [shownBy, ProgramCall.reads.injEq, Reading.hardware.injEq, reduceCtorEq] at said
    case readHardwareAddr given ran =>
      subst said
      have native := reached.lower.medium.trans medium.symm
      rw [StackEffect.hardware_addr_eq] at ran
      obtain rfl := Library.ok_inj ran
      unfold ReadsTrue
      cases on : s.medium with
      | Ip => simp only [native, on]
      | Ethernet =>
        obtain ⟨q, runs, -⟩ := linkNow_of_holds holds
        refine ⟨before.ifaceState.stack.link.address, by simp only [native, on], q, runs, ?_⟩
        rw [link] at runs
        exact station_read reached starts records (native.trans on) runs
  timeout := by
    intro wait said holds g
    rw [shown.said] at said
    cases call <;> simp only [shownBy, ProgramCall.reads.injEq, Reading.reassemblyTimeout.injEq, reduceCtorEq] at said
    case readReassemblyTimeout given ran =>
      subst said
      obtain ⟨st, run, -⟩ := holds.control
      obtain ⟨read, again, value⟩ := StackEffect.reassembly_timeout_eq before.ifaceState.stack
      obtain rfl := Library.ok_inj (again.symm.trans ran)
      refine ⟨st, run, ?_⟩
      rw [records.ipLog] at run
      rw [(settings_read reached ip run).2]
      exact value

/-- The same at every call of the trace from the model `m`: for every model the call may end at, the
records of that model, and every step the call shows. -/
def StoredReadsAlong (o : Offsets) (s : Settings) (n : Nat) :
    {before after : p.State} → PublicTrace p before after → PublicModel p → Prop
  | _, _, .nil _, _ => True
  | _, _, @PublicTrace.cons _ _ middle _ call rest, m =>
    (∃ next seen, call.Valid p m next seen ∧ PublicReached p middle next) ∧
      ∀ next seen, call.Valid p m next seen → PublicReached p middle next →
        (∀ r step, RecordsOf n next r → StepOf call step → StoredReadsTrue o s r step) ∧ StoredReadsAlong o s n rest next

theorem storedReads_along (o : Offsets) {s : Settings} {n : Nat} {before after : p.State}
    (calls : PublicTrace p before after) : ∀ {m : PublicModel p}, PublicReached p before m → s.link = m.base.linkCfg →
      s.ip = m.base.ipCfg → s.medium = m.base.medium → StartsAtStation n m → StoredReadsAlong o s n calls m := by
  induction calls with
  | nil => intros; trivial
  | cons call _ ih =>
    intro m reached link ip medium starts
    refine ⟨let ⟨next, seen, valid, there⟩ := public_call_steps call reached; ⟨next, seen, valid, there⟩, ?_⟩
    intro next seen valid there
    have base := valid.follows.base
    have link' := link.trans (congrArg (·.linkCfg) base).symm
    have ip' := ip.trans (congrArg (·.ipCfg) base).symm
    have medium' := medium.trans (congrArg (·.medium) base).symm
    have starts' := starts.step valid.follows
    exact ⟨fun r step records shown => storedReadsTrue o there link' ip' medium' starts' records call shown,
      ih there link' ip' medium' starts'⟩

/-- **The reads of the hardware address and of the reassembly timeout, for the running stack.** A network
the public constructor made and any trace of public calls from it. `StoredReadsTrue` asks `RecordsHold`. -/
theorem stored_reads_run (o : Offsets) (tcpPlaces udpPlaces : Nat) {initial final : p.State}
    (start : PublicNetStart p initial) (calls : PublicTrace p initial final) : ∃ m, p.InitialModel start m ∧ PublicReached p initial m ∧
      StoredReadsAlong o (startSettings start m tcpPlaces udpPlaces) m.linkLog.length calls m := by
  obtain ⟨m, made, reached⟩ := public_net_constructed_reached start
  exact ⟨m, made, reached, storedReads_along o calls reached rfl rfl rfl (starts_at_station start made reached)⟩

#print axioms stored_reads_run

end StackAcceptJoin
