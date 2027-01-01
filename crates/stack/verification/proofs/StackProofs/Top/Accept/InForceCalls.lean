import IpLayer.Top.Runs.Addresses
import StackProofs.Top.Accept.AddressingShown
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.ReadsStored
import StackProofs.Top.Accept.TcpOnClock
import StackProofs.Top.Glue.PollAppliedAtReturn
import StackProofs.Top.Accept.LinkAsked
import StackProofs.Top.Accept.LinkGivenRecord
import StackProofs.Top.Glue.PollPublicPollJoinSetAnyIp
import StackProofs.Top.Glue.PollPublicClockContextObservationsInstalled

/-! # What a call asked is in force after it (`InForce` of the whole-stack statement)

`any_ip`, the reassembly timeout and the hardware address are in force from the call that set them, and routes from the call
that applies them.
Every other call that is no poll asks nothing of `InForce`.

For polls, the installed addresses and routes follow from the reached Link and IP records. The IP
control receipt is read at the returned state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAcceptJoin

open StackGlue.Poll StackAccept LinkLayerForm LinkLayerState

variable {p : PublicProfile}

/-- The IPv6 addresses shown after a poll were installed on Ethernet, including addresses whose
duplicate-address check failed. The dropped prefix is the constructor's ticks. -/
theorem inForce_poll_given6 {s : Settings} {after : p.State} {m : PublicModel p} {n : Nat}
    {r : Records} (reached : PublicReached p after m) (medium : s.medium = m.base.medium)
    (records : RecordsOf n m r) (ticks : ∀ e ∈ m.linkLog.take n, ∃ t, e = .normal (.tick t))
    (ethernet : s.medium = .Ethernet) :
    ∀ address ∈ shown6 after.ifaceState.cx.asked, StackAccept.Given6 r.linkLog address := by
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
  have shown : after.ifaceState.cx.asked = step.addressing := c.ran.shown.addressing_eq.symm
  rw [← shown]
  exact inForce_poll_given6 c.there c.holds.medium c.records c.starts.ticks ethernet

/-- The native installed tables equal the requested tables once the pending flag is clear. -/
private theorem poll_requested_tables {im : IpMemory} {ifaceState : ifaceOn! lm im}
    {applied : iface.Addressing} (held : AppliedHeld ifaceState applied)
    (installed : InstalledRoutesFrom ifaceState applied)
    (clear : ifaceState.changed = false)
    (limits : ifaceState.stack.ip.host.route_limits = (8#usize, 8#usize)) :
    let a := ifaceState.cx.asked
    liveAddrs4 ifaceState.stack.ip = requested4 a ∧
      (IpLayerSend.configuredOf ifaceState.stack.ip.host.six).map (·.cidr) =
        (requested6 a).map IpLayerSend.cidr6Of ∧
      liveGateway4 ifaceState.stack.ip = a.routing.gateway4 ∧
      liveRoutes4 ifaceState.stack.ip = a.routing.routes4.val.take a.routing.routes4_len.val ∧
      liveRoutes6 ifaceState.stack.ip = a.routing.routes6.val.take a.routing.routes6_len.val := by
  have shown := held.addressing_of_clear clear
  rw [← shown] at installed
  obtain ⟨asked4, asked6⟩ := InstalledRoutesFrom.requested installed limits
  exact ⟨held.addrs4.trans (congrArg requested4 shown.symm),
    (IpLayerTop.configuredOf_cidrs _).trans
      (held.configured6.trans (congrArg (fun a => (requested6 a).map IpLayerSend.cidr6Of) shown.symm)),
    (congrArg Prod.fst held.gateways).trans (congrArg (·.routing.gateway4) shown.symm), asked4, asked6⟩

/-- After a poll clears the request, the IP state of the record holds the addresses and full
static route prefixes shown by the interface. -/
theorem inForce_poll_ip {s : Settings} {after : p.State} {m : PublicModel p} {st : IpLayerTop.IpEvolvedState}
    (reached : PublicReached p after m) (ip : s.ip = m.base.ipCfg)
    (run : ControlRun s.ip (ipStart s) m.ipLog st) (clear : after.ifaceState.changed = false)
    (limits : after.ifaceState.stack.ip.host.route_limits = (8#usize, 8#usize)) :
    let a := after.ifaceState.cx.asked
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
    (control : IpNow s (r.and (recordsSeen seen items)) fun _ => True) :
    IpNow s (r.and (recordsSeen seen items)) fun st =>
      match step.call with
      | .anyIp on => st.anyIp = on
      | .reassemblyTimeout asked true => st.timeout4.val = wholeMs asked
      | .poll .. | .pollEgress .. | .pollOne .. | .routesApplied =>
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
  have asked : after.ifaceState.cx.asked = step.addressing := shown.addressing_eq.symm
  have routes := congrArg Prod.snd c.there.lower.table_limits
  have settings := inForce_poll_ip c.there c.holds.ip sameRun (call.poll_clears_routes polled) routes
  rw [asked] at settings
  rw [shown.said]
  cases call <;> first | exact settings | trivial

/-- The reached state and its public record agree on the addresses the interface shows. -/
theorem addressing_in_record {state : p.State} {m : PublicModel p} {s : Settings}
    {n : Nat} {clock : U64} {r : Records} (reached : PublicReached p state m) (holds : HoldsSettings s m)
    (starts : StartsWithTicks n clock m) (records : RecordsOf n m r) :
    let a := state.ifaceState.cx.asked
    LinkNow s r fun q =>
      (∀ address, address ∈ q.state.addrs4.map Prod.snd ↔ address ∈ shown4 a) ∧
      (∀ address, address ∈ q.broadcasts ↔ address ∈ broadcasts4 a) ∧
      ∀ own ∈ q.state.nd.own, own.address.toList ∈ shown6 a := by
  let native := (unlimitedStack state.ifaceState.stack).link
  let a := state.ifaceState.cx.asked
  have given : LinkGiven native a := (AppliedHeld.any_limit.mpr reached.lower.held).shown.1
  obtain ⟨now, _, related⟩ := reached.link_log_held
  have nativeRows : ∃ cs,
      Machines.Rfc.Runs (· = linkConfigInit m.base.linkCfg) (LinkConfigStep m.base.linkCfg) m.linkLog cs ∧
      cs.state.addrs4.Perm ((LinkAddress4.held4 native).map fun address => (0x0800, bytes4 address)) ∧
      cs.broadcasts = (givenBroadcasts native).map bytes4 ∧
      ∀ own ∈ cs.state.nd.own, ∃ address ∈ heldAddrs6 native, own.address.toList = bytes16 address := by
    obtain ⟨cs, run, rows⟩ := link_own6_from_rows related
    have checked : ∃ other,
        Machines.Rfc.Runs (· = linkConfigInit m.base.linkCfg) (LinkConfigStep m.base.linkCfg) m.linkLog other ∧
        other.state.addrs4.Perm ((LinkAddress4.held4 native).map fun address => (0x0800, bytes4 address)) ∧
        other.broadcasts = (givenBroadcasts native).map bytes4 := by
      cases medium : m.base.medium with
      | Ip =>
        rw [medium] at related
        obtain ⟨other, readRun, read⟩ := related.1.reads
        exact ⟨other, readRun, read.addrs4, read.broadcasts⟩
      | Ethernet =>
        by_cases six : 1280 ≤ m.base.mtu.val <;>
          simp only [medium, configuredLinkLogRelForMedium, six, ↓reduceIte] at related
        · obtain ⟨other, readRun, read⟩ := related.1.reads
          exact ⟨other, readRun, read.addrs4, read.broadcasts⟩
        · obtain ⟨other, readRun, read, _⟩ := related.1.reads
          exact ⟨other, readRun, read.addrs4, read.broadcasts⟩
    obtain ⟨other, readRun, four, broadcast⟩ := checked
    refine ⟨cs, run, ?_, ?_, rows⟩
    · rw [linkConfigRuns_addrs4 run readRun]
      exact four
    · rw [(linkConfigRuns_agree run readRun).1.1]
      exact broadcast
  obtain ⟨cs, nativeRun, four, broadcast, six⟩ := nativeRows
  obtain ⟨q, replay, sameBroadcast, sameFour, sameSix⟩ := link_record_settings reached holds starts records nativeRun
  refine ⟨q, replay, ?_, ?_, ?_⟩
  · intro address
    rw [sameFour]
    have names := four.map Prod.snd
    simp only [List.map_map] at names
    rw [names.mem_iff, given.addrs4]
    simp only [shown4, heldBy, Bool.false_eq_true, ↓reduceIte, List.map_map, requested4]
    constructor
    · rintro member
      obtain ⟨ip, here, rfl⟩ := List.mem_map.mp member
      obtain ⟨cidr, asked, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp here)
      exact List.mem_map.mpr ⟨cidr, asked, four_octets _⟩
    · rintro member
      obtain ⟨cidr, asked, rfl⟩ := List.mem_map.mp member
      exact List.mem_map.mpr ⟨cidr.address, List.mem_eraseDups.mpr (List.mem_map_of_mem asked), (four_octets _).symm⟩
  · intro address
    rw [sameBroadcast, broadcast, broadcasts4_eq, ← given.broadcasts]
    simp only [givenBroadcasts, List.map_map]
    rw [List.map_congr_left fun ip _ => (four_octets ip).symm]
    rfl
  · intro own member
    rw [sameSix] at member
    obtain ⟨address, held, read⟩ := six own member
    rw [shown6_octets, read]
    exact List.mem_map_of_mem (given.addrs6 address |>.mp held)

/-- The Link field of `InForce` for a poll, using the actual returned record. -/
theorem _root_.StackAccept.CallRan.inForce_poll_link {o : Offsets} {s : Settings} {n : Nat}
    {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
    {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}
    (c : CallRan o s n call m next seen entries calls items g r step) (poll : polls step.call = true) :
    LinkNow s (r.and (recordsSeen seen items)) fun q =>
      match step.call with
      | .hardware (some address) true => q.station.hw = address.val.map _root_.Link.ofWire
      | .poll .. | .pollEgress .. | .pollOne .. =>
        (∀ a, a ∈ q.state.addrs4.map Prod.snd ↔ a ∈ shown4 step.addressing) ∧
        (∀ a, a ∈ q.broadcasts ↔ a ∈ broadcasts4 step.addressing) ∧
        ∀ own ∈ q.state.nd.own, own.address.toList ∈ shown6 step.addressing
      | _ => True := by
  obtain ⟨q, run, addressing⟩ := addressing_in_record c.there c.holds c.starts c.records
  have shown := c.ran.shown
  have asked : after.ifaceState.cx.asked = step.addressing := shown.addressing_eq.symm
  refine ⟨q, run, ?_⟩
  rw [asked] at addressing
  rw [shown.said] at poll ⊢
  cases call <;> first | exact addressing | trivial

/-- The poll fields share the returned public record once IP's rules have run on it. -/
theorem _root_.StackAccept.CallRan.inForce_of_poll_control {o : Offsets} {s : Settings} {n : Nat}
    {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
    {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}
    (c : CallRan o s n call m next seen entries calls items g r step) (poll : polls step.call = true)
    (control : IpNow s (r.and (recordsSeen seen items)) fun _ => True) :
    InForce s (r.and (recordsSeen seen items)) step where
  settings := c.inForce_poll_settings poll control
  link _ := c.inForce_poll_link poll
  link6 := fun ethernet _ => c.given6_at_return ethernet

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
    have read := settings_read reached ip run
    rw [shown.said] at quiet ⊢
    cases call
    case applyRoutes waits ran =>
      rw [shown.addressing_eq]
      exact inForce_poll_ip reached ip run (due_routes_settle ((ite_eq_left waits).trans (StackEffect.apply_routes_ran waits ran).1))
        (congrArg Prod.snd reached.lower.table_limits)
    case setAnyIp on next _ ran =>
      change st.anyIp = on
      have kept := ((reached_ip was).any_ip_kept (StackEffect.set_any_ip_ran ran).1).ip
      exact read.anyIp.trans (congrArg (·.host.config.any_ip) kept)
    case setReassemblyTimeout asked answer next ran =>
      obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_reassembly_timeout_iff.mp ran
      cases answer
      · trivial
      · change st.timeout4.val = wholeMs asked
        rcases StackEffect.set_reassembly_timeout_cases took with ⟨_, _, rfl⟩ | ⟨no, _⟩
        · exact (congrArg UScalar.val read.timeout4).trans (StackEffect.millis_val asked)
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
      obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_hardware_addr_iff.mp ran
      cases address <;> cases answer <;> try trivial
      case some.true address =>
        obtain ⟨taken, on⟩ := StackEffect.set_hardware_addr_taken took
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
theorem inForce_run (o : Offsets) (tcpPlaces udpPlaces : Nat)
    (queues : Nat → fictionet_layer_udp.memory.QueueSizes) {initial final : p.State}
    (start : PublicNetStart p initial) (calls : PublicTrace p initial final) :
    ∃ m, p.InitialModel start m ∧ PublicReached p initial m ∧
      InForceAlong o (startSettings start m tcpPlaces udpPlaces queues) m.linkLog.length calls m := by
  obtain ⟨m, made, reached⟩ := public_net_constructed_reached start
  exact ⟨m, made, reached, inForce_along o calls reached rfl rfl (starts_at_station start made reached)⟩

#print axioms inForce_run

end StackAcceptJoin
