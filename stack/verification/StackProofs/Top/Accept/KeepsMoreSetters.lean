import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.ProgramOfRecords
import StackProofs.Top.Accept.KeepsSetters
import StackProofs.Top.Glue.PollPublicSetterFrames
import StackProofs.Top.Glue.PollPublicUdpCheckedBindSync

/-! # What nine interface setters leave of the program's ledger

`ProgramOf` after `setAnyIp`, `joinGroup4`, `joinGroup6`, `leaveGroup4`, `leaveGroup6`,
`setReassemblyTimeout`, `setHardwareAddr`, `setIpAddrs` and `learnNeighbour4`, and after a
`syncSockets` that finds the same generation.

NOT PROVED here: `KeepsProgram` for any of these calls. Each lemma has the premise
`QuietTransports seen`: the call's step showed nothing of TCP and UDP. `PublicCall.Saw` has no case
for these calls yet, so nothing gives that premise from the call's native run, and a `KeepsProgram`
stated today would hold only because `Saw` is empty. `syncSockets` with another generation has no
lemma here.

The native runs are in `stack/tests/accept_interface.rs`. Nothing here is a clause of the
whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- Observations that record no TCP or UDP event (only Link, IP, or nothing). -/
structure QuietTransports (seen : List (PublicObservation p)) : Prop where
  tcpSteps : PublicObservation.tcpSteps seen = []
  tcps : PublicObservation.tcps seen = []
  udpSteps : PublicObservation.udpSteps seen = []
  udps : PublicObservation.udps seen = []
  udpEnds : PublicObservation.udpEnds seen = []

/-- Frame of `ProgramOf` when TCP and UDP entry arrays, the TCP epoch, and the TCP clock are
unchanged (covers both interface-only setters and `learnNeighbour4`). -/
theorem ProgramOf.frame_entries {o : Offsets} {s : Settings} {state state' : p.State} {g g' : Program}
    {r : Records} (before : ProgramOf o s state g r)
    (tcpEntries : state'.sockets.tcp.entries = state.sockets.tcp.entries)
    (tcpEpoch : state'.sockets.tcp.epoch = state.sockets.tcp.epoch)
    (udpEntries : state'.sockets.udp.entries = state.sockets.udp.entries)
    (same : Program.SameSockets g g')
    (limit : g'.limit = state'.ifaceState.stack.link.receive_limit)
    (anyIp : g'.anyIp = state'.ifaceState.stack.ip.host.config.any_ip)
    (now : ∃ clock, iface.InterfaceOf.impl.now state'.ifaceState = ok clock ∧ g'.now = clock.micros.val)
    (addrs : ∃ addressing, iface.InterfaceOf.addressing state'.ifaceState = ok addressing ∧
      g'.addrs = heldBy addressing)
    (given : GivenOf state'.ifaceState g')
    (tcpNow : g'.tcpNow = state'.sockets.tcp.now.val)
    (settled : ∀ polled, g'.settledAt = some polled →
      polled = state'.ifaceState.now.micros.val ∧
      ∀ wake, PublicWakeSelected p.tcp p.udp state'.ifaceState state'.sockets wake →
        state'.ifaceState.stack.last_now.val < wake.val) :
    ProgramOf o s state' g' r where
  tcps := by
    intro h
    rw [same.tcps, before.tcps h]
    exact exists_congr fun _ => by simp only [TcpNamed, TcpEntryAt, tcpEntries]
  tcpOnce := by rw [same.tcps]; exact before.tcpOnce
  tcp := by
    intro h e named
    have named' : TcpNamed state.sockets h e := by simpa only [TcpNamed, TcpEntryAt, tcpEntries] using named
    have old := before.tcp h e named'
    exact
      { named := old.named
        nm := by rw [same.nm]; exact old.nm
        listens := by rw [same.listens]; exact old.listens
        icmp := by rw [same.icmp]; exact old.icmp
        abandoned := by rw [same.abandoned]; exact old.abandoned
        options := by rw [same.options]; exact old.options
        room := by rw [same.room, tcpEpoch]; exact old.room }
  leaving := by
    intro row e at_
    rw [same.leaving]
    exact before.leaving row e (by simpa only [TcpEntryAt, tcpEntries] using at_)
  tcpRows := by
    intro row e at_
    rw [same.tcpRows]
    exact before.tcpRows row e (by simpa only [TcpEntryAt, tcpEntries] using at_)
  over := by rw [same.over, same.nm]; exact before.over
  shown := by rw [same.shown, same.nm]; exact before.shown
  udps := by
    intro h
    rw [same.udps, before.udps h]
    exact exists_congr fun _ => by simp only [UdpNamed, UdpEntryAt, udpEntries]
  udpOnce := by rw [same.udps]; exact before.udpOnce
  udp := by
    intro h e named
    have named' : UdpNamed state.sockets h e := by simpa only [UdpNamed, UdpEntryAt, udpEntries] using named
    have old := before.udp h e named'
    exact
      { named := old.named
        options := by rw [same.udpOptions]; exact old.options
        error := by rw [same.udpError]; exact old.error
        slot := by rw [same.port]; exact old.slot
        placed := by rw [same.draft]; exact old.placed
        draft := by rw [same.draft]; exact old.draft }
  udpRows := by
    intro row e at_
    rw [same.udpRows]
    exact before.udpRows row e (by simpa only [UdpEntryAt, udpEntries] using at_)
  udpWaits := by
    intro row e slot at_
    exact before.udpWaits row e slot (by simpa only [UdpEntryAt, udpEntries] using at_)
  bound := by rw [same.udps, same.port, same.bound]; exact before.bound
  unbound := by rw [same.port, same.bound]; exact before.unbound
  permitted := by rw [same.udps, same.permitted]; exact before.permitted
  next := by rw [same.next, same.port]; exact before.next
  drafted := by rw [same.drafted]; exact before.drafted
  limit := limit
  anyIp := anyIp
  now := now
  addrs := addrs
  given := given
  tcpNow := tcpNow
  settled := settled

variable {before : p.State} {o : Offsets} {s : Settings}

/-- Common frame for a transport-quiet setter call that leaves socket entries, TCP epoch, and TCP
clock unchanged, takes no device frame, and clears `settledAt`. -/
private theorem keeps_quiet_setter {n : Nat} {m : PublicModel p} {seen : List (PublicObservation p)}
    {g told : Program} {r : Records} {step : Step} {items : List UdpItem} {tcpNow : Nat}
    {after : p.State} {call : PublicCall p before after}
    (stands : StandsWith o s n before m g r) (quiet : QuietTransports seen)
    (shown : StepOf call step) (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow)
    (onIface : onInterface step.call = true) (noPoll : step.noPoll)
    (unpolled : polls step.call = false) (noFrame : step.read = [])
    (tcpEntries : after.sockets.tcp.entries = before.sockets.tcp.entries)
    (tcpEpoch : after.sockets.tcp.epoch = before.sockets.tcp.epoch)
    (tcpClock : after.sockets.tcp.now = before.sockets.tcp.now)
    (udpEntries : after.sockets.udp.entries = before.sockets.udp.entries)
    (limit : (g.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) g.tcpNow).limit =
      after.ifaceState.stack.link.receive_limit)
    (anyIp : (g.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) g.tcpNow).anyIp =
      after.ifaceState.stack.ip.host.config.any_ip)
    (given : GivenOf after.ifaceState
      (g.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) g.tcpNow))
    (unsettled : (g.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) g.tcpNow).settledAt =
      none) :
    ProgramOf o s after
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  obtain rfl : items = [] := no_items read quiet.udps
  obtain rfl : g = told := (tells.2.2 onIface).symm
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, unpolled] using clock
  obtain ⟨now, ranNow, at_, _⟩ := shown.device
  have moreTcpLog : (recordsSeen seen ([] : List UdpItem)).tcpLog = [] := quiet.tcpSteps
  have moreTcpEv : (recordsSeen seen ([] : List UdpItem)).tcpEvents = [] := quiet.tcps
  have moreUdpRun : (recordsSeen seen ([] : List UdpItem)).udpRun = [] := quiet.udpSteps
  have moreEnded : (recordsSeen seen ([] : List UdpItem)).ended = [] := by
    simp [recordsSeen, quiet.udpEnds]
  have sameSockets := Program.after_sockets o s g step (r.and (recordsSeen seen [])) (recordsSeen seen []) g.tcpNow
    noPoll noFrame moreTcpEv rfl
  have base := stands.program.frame_entries tcpEntries tcpEpoch udpEntries sameSockets
    limit anyIp ⟨now, ranNow, at_⟩ ⟨_, shown.addressing, rfl⟩ given (by rw [tcpClock]; exact stands.program.tcpNow)
    (fun _ h => nomatch (unsettled.symm.trans h))
  exact base.same_transports
    (by simp [Records.and, moreTcpLog])
    (by simp [Records.and, moreTcpEv])
    (by simp [Records.and, moreUdpRun])
    (by simp [Records.and, recordsSeen])
    (by simp [Records.and, moreEnded])

theorem programOf_setAnyIp (on : Bool) (next : Stack p.R p.MB)
    (ran : Stack.set_any_ip before.ifaceState.stack on = ok next)
    {n : Nat} {m : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith o s n before m g r) (quiet : QuietTransports seen)
    (shown : StepOf (PublicCall.setAnyIp (p := p) (before := before) on next ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow) :
    ProgramOf o s (before.withStack next)
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have said := shown.said
  obtain ⟨hLimit, hAny, hG4, hG6⟩ := stands.reached.set_any_ip_reads ran
  obtain ⟨_, _, _, onDev⟩ := shown.device
  refine keeps_quiet_setter stands quiet shown read tells clock
    (by simp [said, shownBy, onInterface]) (by simp [Step.noPoll, said, shownBy])
    (by simp [said, shownBy, polls]) onDev.1 rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · simp [Program.after, said, shownBy, hLimit, stands.program.limit]
  · simp [Program.after, said, shownBy, hAny]
  · exact (stands.program.given.after o s step _ _ g.tcpNow (by simp [Step.givesNothing, said, shownBy])).of_reads
      hG4 hG6 (StackEffect.interface_ip_addrs_of_given rfl) (StackEffect.interface_routes_of_given rfl)
  · simp [Program.after, said, shownBy]

theorem programOf_joinGroup4 (group : U32) (answer : Bool) (next : Stack p.R p.MB)
    (ran : Stack.join_group4 before.ifaceState.stack group = ok (answer, next))
    {n : Nat} {m : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith o s n before m g r) (quiet : QuietTransports seen)
    (shown : StepOf (PublicCall.joinGroup4 (p := p) (before := before) group answer next ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow) :
    ProgramOf o s (before.withStack next)
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have said := shown.said
  obtain ⟨hLimit, hAny, hRefused, hAccepted⟩ := stands.reached.group_call_reads (call := .join4 group) ran
  obtain ⟨_, _, _, onDev⟩ := shown.device
  refine keeps_quiet_setter stands quiet shown read tells clock
    (by simp [said, shownBy, onInterface]) (by simp [Step.noPoll, said, shownBy])
    (by simp [said, shownBy, polls]) onDev.1 rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · simp [Program.after, said, shownBy, hLimit, stands.program.limit]
  · simp [Program.after, said, shownBy, hAny, stands.program.anyIp]
  · cases answer with
    | false =>
      obtain ⟨hG4, hG6⟩ := hRefused rfl
      exact (stands.program.given.after o s step _ _ g.tcpNow (by simp [Step.givesNothing, said, shownBy])).of_reads
        hG4 hG6 (StackEffect.interface_ip_addrs_of_given rfl) (StackEffect.interface_routes_of_given rfl)
    | true =>
      obtain ⟨hG4, hG6⟩ := hAccepted rfl
      refine
        { groups4 := fun k => ?_
          groups6 := fun k => ?_
          asked := by
            simp only [Program.after, said, shownBy]
            rw [StackEffect.interface_ip_addrs_of_given rfl]
            exact stands.program.given.asked
          routes := by
            simp only [Program.after, said, shownBy]
            rw [StackEffect.interface_routes_of_given rfl]
            exact stands.program.given.routes }
      · simp only [Program.after, said, shownBy, groupsAfter, List.mem_cons, List.mem_filter,
          decide_eq_true_eq, Prod.mk.injEq, true_and]
        constructor
        · rintro (rfl | ⟨mem, _⟩)
          · exact ⟨group, rfl, (hG4 group).mpr (.inr rfl)⟩
          · obtain ⟨g0, val0, ran0⟩ := (stands.program.given.groups4 k).mp mem
            exact ⟨g0, val0, (hG4 g0).mpr (.inl ran0)⟩
        · rintro ⟨g0, rfl, ran1⟩
          rcases (hG4 g0).mp ran1 with ran0 | rfl
          · by_cases eq : g0.val = group.val
            · exact .inl eq
            · exact .inr ⟨(stands.program.given.groups4 g0.val).mpr ⟨g0, rfl, ran0⟩, eq⟩
          · exact .inl rfl
      · simp only [Program.after, said, shownBy, groupsAfter, List.mem_cons, List.mem_filter,
          decide_eq_true_eq, Prod.mk.injEq, Bool.true_eq_false, false_and, false_or, not_false_eq_true, and_true]
        simpa only [hG6] using stands.program.given.groups6 k
  · simp [Program.after, said, shownBy]

theorem programOf_leaveGroup4 (group : U32) (answer : Bool) (next : Stack p.R p.MB)
    (ran : Stack.leave_group4 before.ifaceState.stack group = ok (answer, next))
    {n : Nat} {m : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith o s n before m g r) (quiet : QuietTransports seen)
    (shown : StepOf (PublicCall.leaveGroup4 (p := p) (before := before) group answer next ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow) :
    ProgramOf o s (before.withStack next)
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have said := shown.said
  obtain ⟨hLimit, hAny, hRefused, hAccepted⟩ := stands.reached.group_call_reads (call := .leave4 group) ran
  obtain ⟨_, _, _, onDev⟩ := shown.device
  refine keeps_quiet_setter stands quiet shown read tells clock
    (by simp [said, shownBy, onInterface]) (by simp [Step.noPoll, said, shownBy])
    (by simp [said, shownBy, polls]) onDev.1 rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · simp [Program.after, said, shownBy, hLimit, stands.program.limit]
  · simp [Program.after, said, shownBy, hAny, stands.program.anyIp]
  · cases answer with
    | false =>
      obtain ⟨hG4, hG6⟩ := hRefused rfl
      exact (stands.program.given.after o s step _ _ g.tcpNow (by simp [Step.givesNothing, said, shownBy])).of_reads
        hG4 hG6 (StackEffect.interface_ip_addrs_of_given rfl) (StackEffect.interface_routes_of_given rfl)
    | true =>
      obtain ⟨hG4, hG6⟩ := hAccepted rfl
      refine
        { groups4 := fun k => ?_
          groups6 := fun k => ?_
          asked := by
            simp only [Program.after, said, shownBy]
            rw [StackEffect.interface_ip_addrs_of_given rfl]
            exact stands.program.given.asked
          routes := by
            simp only [Program.after, said, shownBy]
            rw [StackEffect.interface_routes_of_given rfl]
            exact stands.program.given.routes }
      · simp only [Program.after, said, shownBy, groupsAfter, List.mem_filter, decide_eq_true_eq,
          Prod.mk.injEq, true_and]
        constructor
        · rintro ⟨mem, ne⟩
          obtain ⟨g0, val0, ran0⟩ := (stands.program.given.groups4 k).mp mem
          exact ⟨g0, val0, (hG4 g0).mpr ⟨ran0, fun eq => ne (val0 ▸ congrArg UScalar.val eq)⟩⟩
        · rintro ⟨g0, rfl, ran1⟩
          obtain ⟨ran0, ne⟩ := (hG4 g0).mp ran1
          exact ⟨(stands.program.given.groups4 g0.val).mpr ⟨g0, rfl, ran0⟩,
            fun eq => ne (UScalar.eq_of_val_eq eq)⟩
      · simp only [Program.after, said, shownBy, groupsAfter, List.mem_filter, decide_eq_true_eq,
          Prod.mk.injEq, Bool.true_eq_false, false_and, not_false_eq_true, and_true]
        simpa only [hG6] using stands.program.given.groups6 k
  · simp [Program.after, said, shownBy]

theorem programOf_joinGroup6 (group : U128) (answer : Bool) (next : Stack p.R p.MB)
    (ran : Stack.join_group6 before.ifaceState.stack group = ok (answer, next))
    {n : Nat} {m : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith o s n before m g r) (quiet : QuietTransports seen)
    (shown : StepOf (PublicCall.joinGroup6 (p := p) (before := before) group answer next ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow) :
    ProgramOf o s (before.withStack next)
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have said := shown.said
  obtain ⟨hLimit, hAny, hRefused, hAccepted⟩ := stands.reached.group_call_reads (call := .join6 group) ran
  obtain ⟨_, _, _, onDev⟩ := shown.device
  refine keeps_quiet_setter stands quiet shown read tells clock
    (by simp [said, shownBy, onInterface]) (by simp [Step.noPoll, said, shownBy])
    (by simp [said, shownBy, polls]) onDev.1 rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · simp [Program.after, said, shownBy, hLimit, stands.program.limit]
  · simp [Program.after, said, shownBy, hAny, stands.program.anyIp]
  · cases answer with
    | false =>
      obtain ⟨hG4, hG6⟩ := hRefused rfl
      exact (stands.program.given.after o s step _ _ g.tcpNow (by simp [Step.givesNothing, said, shownBy])).of_reads
        hG4 hG6 (StackEffect.interface_ip_addrs_of_given rfl) (StackEffect.interface_routes_of_given rfl)
    | true =>
      obtain ⟨hG4, hG6⟩ := hAccepted rfl
      refine
        { groups4 := fun k => ?_
          groups6 := fun k => ?_
          asked := by
            simp only [Program.after, said, shownBy]
            rw [StackEffect.interface_ip_addrs_of_given rfl]
            exact stands.program.given.asked
          routes := by
            simp only [Program.after, said, shownBy]
            rw [StackEffect.interface_routes_of_given rfl]
            exact stands.program.given.routes }
      · simp only [Program.after, said, shownBy, groupsAfter, List.mem_cons, List.mem_filter,
          decide_eq_true_eq, Prod.mk.injEq, Bool.false_eq_true, false_and, false_or, not_false_eq_true, and_true]
        simpa only [hG4] using stands.program.given.groups4 k
      · simp only [Program.after, said, shownBy, groupsAfter, List.mem_cons, List.mem_filter,
          decide_eq_true_eq, Prod.mk.injEq, true_and]
        constructor
        · rintro (rfl | ⟨mem, _⟩)
          · exact ⟨group, rfl, (hG6 group).mpr (.inr rfl)⟩
          · obtain ⟨g0, val0, ran0⟩ := (stands.program.given.groups6 k).mp mem
            exact ⟨g0, val0, (hG6 g0).mpr (.inl ran0)⟩
        · rintro ⟨g0, rfl, ran1⟩
          rcases (hG6 g0).mp ran1 with ran0 | rfl
          · by_cases eq : g0.val = group.val
            · exact .inl eq
            · exact .inr ⟨(stands.program.given.groups6 g0.val).mpr ⟨g0, rfl, ran0⟩, eq⟩
          · exact .inl rfl
  · simp [Program.after, said, shownBy]

theorem programOf_leaveGroup6 (group : U128) (answer : Bool) (next : Stack p.R p.MB)
    (ran : Stack.leave_group6 before.ifaceState.stack group = ok (answer, next))
    {n : Nat} {m : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith o s n before m g r) (quiet : QuietTransports seen)
    (shown : StepOf (PublicCall.leaveGroup6 (p := p) (before := before) group answer next ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow) :
    ProgramOf o s (before.withStack next)
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have said := shown.said
  obtain ⟨hLimit, hAny, hRefused, hAccepted⟩ := stands.reached.group_call_reads (call := .leave6 group) ran
  obtain ⟨_, _, _, onDev⟩ := shown.device
  refine keeps_quiet_setter stands quiet shown read tells clock
    (by simp [said, shownBy, onInterface]) (by simp [Step.noPoll, said, shownBy])
    (by simp [said, shownBy, polls]) onDev.1 rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · simp [Program.after, said, shownBy, hLimit, stands.program.limit]
  · simp [Program.after, said, shownBy, hAny, stands.program.anyIp]
  · cases answer with
    | false =>
      obtain ⟨hG4, hG6⟩ := hRefused rfl
      exact (stands.program.given.after o s step _ _ g.tcpNow (by simp [Step.givesNothing, said, shownBy])).of_reads
        hG4 hG6 (StackEffect.interface_ip_addrs_of_given rfl) (StackEffect.interface_routes_of_given rfl)
    | true =>
      obtain ⟨hG4, hG6⟩ := hAccepted rfl
      refine
        { groups4 := fun k => ?_
          groups6 := fun k => ?_
          asked := by
            simp only [Program.after, said, shownBy]
            rw [StackEffect.interface_ip_addrs_of_given rfl]
            exact stands.program.given.asked
          routes := by
            simp only [Program.after, said, shownBy]
            rw [StackEffect.interface_routes_of_given rfl]
            exact stands.program.given.routes }
      · simp only [Program.after, said, shownBy, groupsAfter, List.mem_filter, decide_eq_true_eq,
          Prod.mk.injEq, Bool.false_eq_true, false_and, not_false_eq_true, and_true]
        simpa only [hG4] using stands.program.given.groups4 k
      · simp only [Program.after, said, shownBy, groupsAfter, List.mem_filter, decide_eq_true_eq,
          Prod.mk.injEq, true_and]
        constructor
        · rintro ⟨mem, ne⟩
          obtain ⟨g0, val0, ran0⟩ := (stands.program.given.groups6 k).mp mem
          exact ⟨g0, val0, (hG6 g0).mpr ⟨ran0, fun eq => ne (val0 ▸ congrArg UScalar.val eq)⟩⟩
        · rintro ⟨g0, rfl, ran1⟩
          obtain ⟨ran0, ne⟩ := (hG6 g0).mp ran1
          exact ⟨(stands.program.given.groups6 g0.val).mpr ⟨g0, rfl, ran0⟩,
            fun eq => ne (UScalar.eq_of_val_eq eq)⟩
  · simp [Program.after, said, shownBy]

theorem programOf_setReassemblyTimeout (timeout : time.Duration) (answer : Bool) (next : Stack p.R p.MB)
    (ran : Stack.set_reassembly_timeout before.ifaceState.stack timeout = ok (answer, next))
    {n : Nat} {m : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith o s n before m g r) (quiet : QuietTransports seen)
    (shown : StepOf (PublicCall.setReassemblyTimeout (p := p) (before := before) timeout answer next ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow) :
    ProgramOf o s (before.withStack next)
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have said := shown.said
  obtain ⟨hLimit, hAny, hG4, hG6⟩ := set_reassembly_timeout_reads ran
  obtain ⟨_, _, _, onDev⟩ := shown.device
  refine keeps_quiet_setter stands quiet shown read tells clock
    (by simp [said, shownBy, onInterface]) (by simp [Step.noPoll, said, shownBy])
    (by simp [said, shownBy, polls]) onDev.1 rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · simp [Program.after, said, shownBy, hLimit, stands.program.limit]
  · simp [Program.after, said, shownBy, hAny, stands.program.anyIp]
  · exact (stands.program.given.after o s step _ _ g.tcpNow (by simp [Step.givesNothing, said, shownBy])).of_reads
      hG4 hG6 (StackEffect.interface_ip_addrs_of_given rfl) (StackEffect.interface_routes_of_given rfl)
  · simp [Program.after, said, shownBy]

theorem programOf_setHardwareAddr (address : Option (Std.Array U8 6#usize)) (answer : Bool) (next : Stack p.R p.MB)
    (ran : Stack.set_hardware_addr before.ifaceState.stack address = ok (answer, next))
    {n : Nat} {m : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith o s n before m g r) (quiet : QuietTransports seen)
    (shown : StepOf (PublicCall.setHardwareAddr (p := p) (before := before) address answer next ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow) :
    ProgramOf o s (before.withStack next)
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have said := shown.said
  obtain ⟨hLimit, hHost⟩ := stands.reached.set_hardware_addr_reads ran
  obtain ⟨_, _, _, onDev⟩ := shown.device
  refine keeps_quiet_setter stands quiet shown read tells clock
    (by simp [said, shownBy, onInterface]) (by simp [Step.noPoll, said, shownBy])
    (by simp [said, shownBy, polls]) onDev.1 rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · simp [Program.after, said, shownBy, hLimit, stands.program.limit]
  · have hAny : next.ip.host.config.any_ip = before.ifaceState.stack.ip.host.config.any_ip := by rw [hHost]
    simp [Program.after, said, shownBy, hAny, stands.program.anyIp]
  · exact (stands.program.given.after o s step _ _ g.tcpNow (by simp [Step.givesNothing, said, shownBy])).of_reads
      (StackEffect.has_group4_of_host hHost) (StackEffect.has_group6_of_host hHost)
      (StackEffect.interface_ip_addrs_of_given rfl) (StackEffect.interface_routes_of_given rfl)
  · simp [Program.after, said, shownBy]

theorem programOf_setIpAddrs (cidrs : Slice fictionet_layer_ip.given.GivenCidr) (answer : Bool) (next : p.Iface)
    (ran : iface.InterfaceOf.set_ip_addrs before.ifaceState cidrs = ok (answer, next))
    {n : Nat} {m : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith o s n before m g r) (quiet : QuietTransports seen)
    (shown : StepOf (PublicCall.setIpAddrs (p := p) (before := before) cidrs answer next ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow) :
    ProgramOf o s (before.withIface next)
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have said := shown.said
  obtain ⟨hLimit, hAny, hG4, hG6, hRoutes, hRefused, hTaken⟩ := stands.reached.set_ip_addrs_reads ran
  obtain ⟨_, _, _, onDev⟩ := shown.device
  refine keeps_quiet_setter stands quiet shown read tells clock
    (by simp [said, shownBy, onInterface]) (by simp [Step.noPoll, said, shownBy])
    (by simp [said, shownBy, polls]) onDev.1 rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · simp [Program.after, said, shownBy, hLimit, stands.program.limit]
  · simp [Program.after, said, shownBy, hAny, stands.program.anyIp]
  · show GivenOf next _
    cases answer with
    | false =>
      exact (stands.program.given.after o s step _ _ g.tcpNow (by simp [Step.givesNothing, said, shownBy])).of_reads
        hG4 hG6 (StackEffect.interface_ip_addrs_of_given (hRefused rfl))
        (StackEffect.interface_routes_of_given hRoutes)
    | true =>
      obtain ⟨list, readAddrs, heldAddrs⟩ := StackEffect.interface_ip_addrs_reads next
      exact
        { groups4 := by
            simp only [Program.after, said, shownBy, groupsAfter]
            simpa only [hG4] using stands.program.given.groups4
          groups6 := by
            simp only [Program.after, said, shownBy, groupsAfter]
            simpa only [hG6] using stands.program.given.groups6
          asked := ⟨list, readAddrs, by
            simp only [Program.after, said, shownBy]
            rw [heldAddrs, StackEffect.given_addrs_of_taken (hTaken rfl)]⟩
          routes := by
            simp only [Program.after, said, shownBy]
            rw [StackEffect.interface_routes_of_given hRoutes]
            exact stands.program.given.routes }
  · simp [Program.after, said, shownBy]

theorem programOf_learnNeighbour4 (address : U32) (link : Std.Array U8 6#usize)
    (next : Stack p.R p.MB) (toldSockets : p.Sockets)
    (ran : Stack.learn_neighbour4 (sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp)
      before.ifaceState.stack before.sockets address link = ok (next, toldSockets))
    {n : Nat} {m : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith o s n before m g r) (quiet : QuietTransports seen)
    (shown : StepOf (PublicCall.learnNeighbour4 (p := p) (before := before) address link next toldSockets ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow) :
    ProgramOf o s ((before.withStack next).withSockets toldSockets)
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have said := shown.said
  obtain ⟨hLimit, hHost, hTcpEntries, hTcpEpoch, hTcpNow, hUdpEntries⟩ := learn_neighbour4_reads ran
  obtain ⟨_, _, _, onDev⟩ := shown.device
  refine keeps_quiet_setter stands quiet shown read tells clock
    (by simp [said, shownBy, onInterface]) (by simp [Step.noPoll, said, shownBy])
    (by simp [said, shownBy, polls]) onDev.1 hTcpEntries hTcpEpoch hTcpNow hUdpEntries ?_ ?_ ?_ ?_
  · simp [Program.after, said, shownBy, hLimit, stands.program.limit]
  · have hAny : next.ip.host.config.any_ip = before.ifaceState.stack.ip.host.config.any_ip := by rw [hHost]
    simp [Program.after, said, shownBy, hAny, stands.program.anyIp]
  · exact (stands.program.given.after o s step _ _ g.tcpNow (by simp [Step.givesNothing, said, shownBy])).of_reads
      (StackEffect.has_group4_of_host hHost) (StackEffect.has_group6_of_host hHost)
      (StackEffect.interface_ip_addrs_of_given rfl) (StackEffect.interface_routes_of_given rfl)
  · simp [Program.after, said, shownBy]

/-- When `sync_sockets` sees matching generations, it leaves the state as it was and keeps
`ProgramOf`. -/
theorem programOf_syncSockets_unchanged (next : p.Sockets)
    (ran : iface.InterfaceOf.sync_sockets p.tcp p.udp before.ifaceState before.sockets = ok next)
    (same : facade.needs_config_sync before.sockets.config_gen before.ifaceState.stack.config_gen = ok false)
    {n : Nat} {m : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith o s n before m g r) (quiet : QuietTransports seen)
    (shown : StepOf (PublicCall.syncSockets (p := p) (before := before) next ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow) :
    ProgramOf o s (before.withSockets next)
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  obtain ⟨needs, test, sync⟩ := public_sync_sockets_of_run ran
  obtain rfl : needs = false := Library.ok_inj (test.symm.trans same)
  obtain rfl : next = before.sockets := (Library.ok_inj sync).symm
  have said := shown.said
  obtain ⟨_, _, _, onDev⟩ := shown.device
  refine keeps_quiet_setter stands quiet shown read tells clock
    (by simp [said, shownBy, onInterface]) (by simp [Step.noPoll, said, shownBy])
    (by simp [said, shownBy, polls]) onDev.1 rfl rfl rfl rfl ?_ ?_ ?_ ?_
  · simp [Program.after, said, shownBy, stands.program.limit]
  · simp [Program.after, said, shownBy, stands.program.anyIp]
  · exact stands.program.given.after o s step _ _ g.tcpNow (by simp [Step.givesNothing, said, shownBy])
  · simp [Program.after, said, shownBy]

#print axioms ProgramOf.frame_entries
#print axioms programOf_setAnyIp
#print axioms programOf_joinGroup4
#print axioms programOf_leaveGroup4
#print axioms programOf_joinGroup6
#print axioms programOf_leaveGroup6
#print axioms programOf_setReassemblyTimeout
#print axioms programOf_setHardwareAddr
#print axioms programOf_setIpAddrs
#print axioms programOf_learnNeighbour4
#print axioms programOf_syncSockets_unchanged

end StackAccept
