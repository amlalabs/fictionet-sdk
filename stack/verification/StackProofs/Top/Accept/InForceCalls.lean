import IpLayer.Top.Runs.Addresses
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.ReadsStored
import StackProofs.Top.Accept.TcpOnClock
import StackProofs.Top.Glue.PollAppliedAtReturn
import StackProofs.Top.Accept.LinkAsked
import StackProofs.Top.Accept.LinkGivenRecord
import StackProofs.Top.Glue.PollPublicPollJoinSetAnyIp

/-! # What a call asked is in force after it (`InForce` of the whole-stack statement), but for the polls

`any_ip`, the reassembly timeout and the hardware address are in force from the call that set them.
Every other call that is no poll asks nothing of `InForce`.

NOT PROVED here: the polls, which put the addresses and routes in force; and `RecordsHold`, another clause of
the text, which is a premise. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The IPv6 addresses shown after a poll were installed on Ethernet, including addresses whose
duplicate-address check failed. The dropped prefix is the constructor's ticks. -/
theorem inForce_poll_given6 {s : Settings} {after : p.State} {m : PublicModel p} {n : Nat}
    {r : Records} (reached : PublicReached p after m) (medium : s.medium = m.base.medium)
    (records : RecordsOf n m r) (ticks : ∀ e ∈ m.linkLog.take n, ∃ t, e = .normal (.tick t))
    (ethernet : s.medium = .Ethernet) :
    ∀ address ∈ shown6 after.ifaceState.cx.addressing, StackAccept.Given6 r.linkLog address := by
  intro address shown
  rw [shown6_octets] at shown
  obtain ⟨nativeAddress, asked, rfl⟩ := List.mem_map.mp shown
  have held := (reached.lower.held.shown.1.addrs6 nativeAddress).mpr asked
  obtain ⟨own, here, rfl⟩ := List.mem_map.mp held
  exact given6_reached_record reached (medium.symm.trans ethernet) records ticks here

/-- The IPv6 setting shown by a call appears in the actual public record at its return. -/
theorem _root_.StackAccept.CallRan.given6_at_return {o : Offsets} {s : Settings} {n : Nat}
    {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
    {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}
    (c : CallRan o s n call m next seen entries calls items g r step) (ethernet : s.medium = .Ethernet) :
    ∀ a ∈ shown6 step.addressing, StackAccept.Given6 (r.and (recordsSeen seen items)).linkLog a := by
  have shown : after.ifaceState.cx.addressing = step.addressing := Library.ok_inj c.ran.shown.addressing
  rw [← shown]
  exact inForce_poll_given6 c.there c.holds.medium c.records c.starts.ticks ethernet

/-- The native installed tables equal the requested tables once the pending flag is clear. -/
private theorem poll_requested_tables {R MB : Usize} {ifaceState : iface.InterfaceOf R MB}
    {applied : iface.Addressing} (held : AppliedHeld ifaceState applied)
    (installed : InstalledRoutesFrom ifaceState applied)
    (clear : ifaceState.changed = false)
    (limits : ifaceState.stack.ip.host.route_limits = (8#usize, 8#usize)) :
    let a := ifaceState.cx.addressing
    liveAddrs4 ifaceState.stack.ip = requested4 a ∧
      (IpLayerSend.configuredOf ifaceState.stack.ip.host.six).map (·.cidr) =
        (requested6 a).map IpLayerSend.cidr6Of ∧
      liveGateway4 ifaceState.stack.ip = a.routing.gateway4 ∧
      liveRoutes4 ifaceState.stack.ip = a.routing.routes4.val.take a.routing.routes4_len.val ∧
      liveRoutes6 ifaceState.stack.ip = a.routing.routes6.val.take a.routing.routes6_len.val := by
  have shown := held.addressing_of_clear clear
  rw [← shown] at installed
  obtain ⟨asked4, asked6⟩ := InstalledContextRoutes.requested installed limits
  exact ⟨held.addrs4.trans (congrArg requested4 shown.symm),
    (IpLayerTop.configuredOf_cidrs _).trans
      (held.configured6.trans (congrArg (fun a => (requested6 a).map IpLayerSend.cidr6Of) shown.symm)),
    held.gateway4.trans (congrArg (·.routing.gateway4) shown.symm), asked4, asked6⟩

/-- After a poll clears the request, the IP state of the record holds the addresses and full
static route prefixes shown by the interface. -/
theorem inForce_poll_ip {s : Settings} {after : p.State} {m : PublicModel p} {st : IpLayerTop.IpEvolvedState}
    (reached : PublicReached p after m) (ip : s.ip = m.base.ipCfg)
    (run : ControlRun s.ip (ipStart s) m.ipLog st) (clear : after.ifaceState.changed = false)
    (limits : after.ifaceState.stack.ip.host.route_limits = (8#usize, 8#usize)) :
    let a := after.ifaceState.cx.addressing
    st.addrs4 = requested4 a ∧ st.q.six.configured.map (·.cidr) =
      (requested6 a).map IpLayerSend.cidr6Of ∧ st.gateway4 = a.routing.gateway4 ∧
      st.routes4 = a.routing.routes4.val.take a.routing.routes4_len.val ∧
      st.routes6 = a.routing.routes6.val.take a.routing.routes6_len.val := by
  obtain ⟨four, six, gateway, routes4, routes6⟩ := ip_routing_read reached ip run
  obtain ⟨asked4, asked6, askedGateway, askedRoutes4, askedRoutes6⟩ :=
    poll_requested_tables reached.lower.held reached.lower.installed clear limits
  exact ⟨four.trans asked4, (congrArg (List.map (·.cidr)) six).trans asked6,
    gateway.trans askedGateway, routes4.trans askedRoutes4, routes6.trans askedRoutes6⟩

/-- The IP field of `InForce` for each native poll, from the control run of the same record.
The maintenance poll has no IP field beyond the existence of that run. -/
theorem _root_.StackAccept.CallRan.inForce_poll_settings {o : Offsets} {s : Settings} {n : Nat}
    {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
    {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}
    (c : CallRan o s n call m next seen entries calls items g r step) (poll : polls step.call = true)
    (control : IpNow s (r.and (recordsSeen seen items)) fun _ => True)
    (limits : after.ifaceState.stack.ip.host.route_limits = (8#usize, 8#usize)) :
    IpNow s (r.and (recordsSeen seen items)) fun st =>
      match step.call with
      | .anyIp on => st.anyIp = on
      | .reassemblyTimeout asked true => st.timeout4.val = asked.micros.val / 1000
      | .poll .. | .pollEgress .. | .pollOne .. =>
        st.addrs4 = step.addressing.v4.val.take step.addressing.n4.val ∧
        st.q.six.configured.map (·.cidr) =
          (step.addressing.v6.val.take step.addressing.n6.val).map IpLayerSend.cidr6Of ∧
        st.gateway4 = step.addressing.routing.gateway4 ∧
        st.routes4 = step.addressing.routing.routes4.val.take step.addressing.routing.routes4_len.val ∧
        st.routes6 = step.addressing.routing.routes6.val.take step.addressing.routing.routes6_len.val
      | _ => True := by
  have shown := c.ran.shown
  have polled : call.isPoll = true := by rwa [shown.said, polls_shownBy] at poll
  obtain ⟨st, run, _⟩ := control
  refine ⟨st, run, ?_⟩
  have sameRun : ControlRun s.ip (ipStart s) next.ipLog st := c.records.ipLog ▸ run
  have asked : after.ifaceState.cx.addressing = step.addressing := Library.ok_inj shown.addressing
  have settings := inForce_poll_ip c.there c.holds.ip sameRun (call.poll_clears_routes polled) limits
  rw [asked] at settings
  rw [shown.said]
  cases call <;> first | exact settings | trivial | cases polled

/-- `InForce` after a call that is no poll, when the records hold. -/
theorem inForce_call {o : Offsets} {s : Settings} {before after : p.State} {past m : PublicModel p} {n : Nat}
    {r : Records} (was : PublicReached p before past) (reached : PublicReached p after m)
    (link : s.link = m.base.linkCfg) (ip : s.ip = m.base.ipCfg)
    (starts : StartsAtStation n m) (records : RecordsOf n m r) (call : PublicCall p before after) {step : Step}
    (shown : StepOf call step) (quiet : polls step.call = false) (holds : RecordsHold o s r) : InForce s r step where
  settings := by
    obtain ⟨st, run, -⟩ := holds.control
    refine ⟨st, run, ?_⟩
    rw [records.ipLog] at run
    obtain ⟨anyIp, timeout⟩ := settings_read reached ip run
    rw [shown.said] at quiet ⊢
    cases call
    case setAnyIp on next ran =>
      change st.anyIp = on
      have kept := (ipNativeUnifiedRel_any_ip (reached_ip was) ran).2.ip
      exact anyIp.trans (congrArg (·.host.config.any_ip) kept)
    case setReassemblyTimeout asked answer next ran =>
      cases answer
      · trivial
      · change st.timeout4.val = asked.micros.val / 1000
        rcases StackEffect.set_reassembly_timeout_cases ran with ⟨_, _, rfl⟩ | ⟨no, _⟩
        · rw [timeout, ← StackEffect.millis_val]; rfl
        · cases no
    all_goals trivial
  link := by
    intro _
    obtain ⟨q, runs, -⟩ := linkNow_of_holds holds
    refine ⟨q, runs, ?_⟩
    rw [link] at runs
    rw [shown.said] at quiet ⊢
    cases call
    case setHardwareAddr address answer next ran =>
      cases address <;> cases answer <;> try trivial
      case some.true address =>
        obtain ⟨taken, on⟩ := StackEffect.set_hardware_addr_taken ran
        have read := station_read reached starts records on runs
        change q.station.hw = _
        rw [read, ← taken]
    all_goals trivial
  link6 := by
    intro _ poll
    rw [quiet] at poll; cases poll

/-- `InForce` at every call of the trace that is no poll, as `StoredReadsAlong` says the reads. -/
def InForceAlong (o : Offsets) (s : Settings) (n : Nat) :
    {before after : p.State} → PublicTrace p before after → PublicModel p → Prop
  | _, _, .nil _, _ => True
  | _, _, @PublicTrace.cons _ _ middle _ call rest, m =>
    (∃ next seen, call.Valid p m next seen ∧ PublicReached p middle next) ∧
      ∀ next seen, call.Valid p m next seen → PublicReached p middle next →
        (∀ r step, RecordsOf n next r → StepOf call step → polls step.call = false → RecordsHold o s r → InForce s r step) ∧
          InForceAlong o s n rest next

theorem inForce_along (o : Offsets) {s : Settings} {n : Nat} {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p}, PublicReached p before m → s.link = m.base.linkCfg → s.ip = m.base.ipCfg →
      StartsAtStation n m → InForceAlong o s n calls m := by
  induction calls with
  | nil => intros; trivial
  | cons call _ ih =>
    intro m reached link ip starts
    refine ⟨let ⟨next, seen, valid, there⟩ := public_call_steps call reached; ⟨next, seen, valid, there⟩, ?_⟩
    intro next seen valid there
    have link' := link.trans (congrArg (·.linkCfg) valid.follows.base).symm
    have ip' := ip.trans (congrArg (·.ipCfg) valid.follows.base).symm
    have starts' := starts.step valid.follows
    exact ⟨fun r step records shown quiet holds =>
      inForce_call reached there link' ip' starts' records call shown quiet holds, ih there link' ip' starts'⟩

/-- **`InForce` for the running stack, but for the polls.** A network the public constructor made and any
trace of public calls from it. `InForceAlong` asks `RecordsHold`. -/
theorem inForce_run (o : Offsets) (tcpPlaces udpPlaces : Nat) {initial final : p.State}
    (start : PublicNetStart p initial) (calls : PublicTrace p initial final) : ∃ m, p.InitialModel start m ∧ PublicReached p initial m ∧
      InForceAlong o (startSettings start m tcpPlaces udpPlaces) m.linkLog.length calls m := by
  obtain ⟨m, made, reached⟩ := public_net_constructed_reached start
  exact ⟨m, made, reached, inForce_along o calls reached rfl rfl (starts_at_station start made reached)⟩

#print axioms inForce_run

end StackAcceptJoin
