import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Glue.PollNetTraceStationCallWrites
import StackProofs.Top.Glue.PollNetTraceStartReached
import StackProofs.Top.Glue.PollNetTraceSteps

/-! # The reads of the hardware address and of the reassembly timeout (row 50 of #865)

The text compares both with the state that the rules reach over the records (`LinkNow`, `IpNow`). In
the rules, as in the model, the station's address and the timeout after a log are what the log's own
events last set. So every run that the records have ends with what the native call answers.

NOT PROVED here, and taken as a premise of the arm that needs it: that the records have a run of the
rules at all (`LinkNow o s r fun _ => True`, `IpNow s r fun _ => True`). That is what the rows on
Link's and IP's rules say.

`StartsAtStation` is a premise too: what the constructor put on Link's log set no other address. The
start facts of the network (`LinkMadeWith`) are to give it. -/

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

/-- The first `n` events of the model's Link log leave the station of an Ethernet at the address of the settings. -/
structure StartsAtStation (n : Nat) (m : PublicModel p) : Prop where
  within : n ≤ m.linkLog.length
  same : m.base.medium = .Ethernet → (linkAddress m.base.linkCfg (m.linkLog.take n)).hw = m.base.linkCfg.station.st.hw

theorem StartsAtStation.step {n : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)}
    (starts : StartsAtStation n m) (follows : m.Follows seen next) : StartsAtStation n next where
  within := by rw [follows.linkLog, List.length_append]; exact Nat.le_add_right_of_le starts.within
  same := by
    rw [follows.linkLog, follows.base, List.take_append_of_le_length starts.within]
    exact starts.same

/-- On Ethernet the native address is the one every run of the text's rules over the records ends with. -/
theorem station_read {state : p.State} {m : PublicModel p} {n : Nat} {r : Records} {q : LinkHost}
    (reached : PublicReached p state m) (starts : StartsAtStation n m) (records : RecordsOf n m r)
    (ethernet : state.ifaceState.stack.link.medium = .Ethernet)
    (runs : Machines.Rfc.Runs (· = LinkHost.first m.base.linkCfg) (LinkStep m.base.linkCfg) r.linkLog q) :
    q.station.hw = state.ifaceState.stack.link.address.val.map _root_.Link.ofWire := by
  rw [linkRuns_station runs, records.linkLog, ← starts.same (reached.lower.medium.symm.trans ethernet), stationAfter_read, ← (reached.station_at ethernet).1,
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
  have here := ipNativeRoutedRuns_settings mine
  have there := ipNativeRoutedRuns_settings runs
  exact ⟨by rw [anyIp, here.1, there.1], by rw [timeout, here.2.2.2, there.2.2.2]⟩

/-! ## The two arms -/

/-- Each of the two reads is true of the records `r`, when the records have a run of the rules. -/
structure StoredReadsTrue (o : Offsets) (s : Settings) (r : Records) (step : Step) : Prop where
  hardware : ∀ answer, step.call = .reads (.hardware answer) → (s.medium = .Ethernet → LinkNow s r fun _ => True) →
    ∀ g, ReadsTrue o s r g step (.hardware answer)
  timeout : ∀ wait, step.call = .reads (.reassemblyTimeout wait) → (IpNow s r fun _ => True) →
    ∀ g, ReadsTrue o s r g step (.reassemblyTimeout wait)

theorem storedReadsTrue (o : Offsets) {s : Settings} {before after : p.State} {m : PublicModel p} {n : Nat}
    {r : Records} (reached : PublicReached p after m) (link : s.link = m.base.linkCfg) (ip : s.ip = m.base.ipCfg)
    (medium : s.medium = m.base.medium) (starts : StartsAtStation n m) (records : RecordsOf n m r)
    (call : PublicCall p before after) {step : Step} (shown : StepOf call step) : StoredReadsTrue o s r step where
  hardware := by
    intro answer said has g
    rw [shown.said] at said
    cases call <;> simp only [shownBy, ProgramCall.reads.injEq, Reading.hardware.injEq, reduceCtorEq] at said
    case readHardwareAddr given ran =>
      subst said
      have native := reached.lower.medium.trans medium.symm
      unfold Stack.hardware_addr at ran
      rw [LinkHardware.hardware_addr_spec] at ran
      obtain rfl := Library.ok_inj ran
      unfold ReadsTrue
      cases on : s.medium with
      | Ip => simp only [native, on]
      | Ethernet =>
        obtain ⟨q, runs, -⟩ := has on
        refine ⟨before.ifaceState.stack.link.address, by simp only [native, on], q, runs, ?_⟩
        rw [link] at runs
        exact station_read reached starts records (native.trans on) runs
  timeout := by
    intro wait said has g
    rw [shown.said] at said
    cases call <;> simp only [shownBy, ProgramCall.reads.injEq, Reading.reassemblyTimeout.injEq, reduceCtorEq] at said
    case readReassemblyTimeout given ran =>
      subst said
      obtain ⟨st, run, -⟩ := has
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
the public constructor made and any trace of public calls from it. The premises left are in the file's head. -/
theorem stored_reads_run (o : Offsets) (tcpPlaces : Nat) {initial final : p.State} (start : PublicNetStart p initial)
    (calls : PublicTrace p initial final) : ∃ m, p.InitialModel start m ∧ PublicReached p initial m ∧
      (StartsAtStation m.linkLog.length m → StoredReadsAlong o (startSettings start m tcpPlaces) m.linkLog.length calls m) := by
  obtain ⟨m, made, reached⟩ := public_net_constructed_reached start
  exact ⟨m, made, reached, storedReads_along o calls reached rfl rfl rfl⟩

#print axioms stored_reads_run

end StackAcceptJoin
