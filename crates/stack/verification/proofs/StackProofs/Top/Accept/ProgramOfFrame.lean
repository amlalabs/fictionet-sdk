import StackProofs.Effect.Sockets.TcpRows
import StackProofs.Top.Accept.SameUdpRows

/-! # The frame of `ProgramOf`

A call that leaves the entries of the sockets and the records as they were, and a ledger step that leaves what the
program knows of its sockets as it was, keep every part of `ProgramOf` but the interface's. The parts
about the interface (`limit`, `anyIp`, `now`, `addrs`, `tcpNow`, `settled`) are asked anew.

`Program.after_sockets`: the text's `Program.after` leaves what the program knows of its sockets as it
was, for a call that is no poll, took no frame from the device, and in which TCP reported nothing and
UDP handed nothing up. `Program.after_unnoted`: UDP may hand up what names no socket.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open UdpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

open StackGlue.Poll

/-- The two ledgers say the same of the program's sockets: every part `ProgramOf` reads against the
socket set or the records. -/
structure Program.SameSockets (g g' : Program) : Prop where
  tcps : g'.tcps = g.tcps
  nm : g'.nm = g.nm
  listens : g'.listens = g.listens
  room : g'.room = g.room
  shown : g'.shown = g.shown
  options : g'.options = g.options
  udps : g'.udps = g.udps
  port : g'.port = g.port
  bound : g'.bound = g.bound
  draft : g'.draft = g.draft
  drafted : g'.drafted = g.drafted
  next : g'.next = g.next
  udpOptions : g'.udpOptions = g.udpOptions
  leaving : g'.leaving = g.leaving
  tcpRows : g'.tcpRows = g.tcpRows
  udpRows : g'.udpRows = g.udpRows
  over : g'.over = g.over
  icmp : g'.icmp = g.icmp
  abandoned : g'.abandoned = g.abandoned
  udpError : g'.udpError = g.udpError
  permitted : g'.permitted = g.permitted
  follows : g'.follows = g.follows

theorem Program.SameSockets.refl (g : Program) : Program.SameSockets g g :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Program.SameSockets.trans {a b c : Program} (first : Program.SameSockets a b)
    (then_ : Program.SameSockets b c) : Program.SameSockets a c where
  tcps := then_.tcps.trans first.tcps
  nm := then_.nm.trans first.nm
  listens := then_.listens.trans first.listens
  room := then_.room.trans first.room
  shown := then_.shown.trans first.shown
  options := then_.options.trans first.options
  udps := then_.udps.trans first.udps
  port := then_.port.trans first.port
  bound := then_.bound.trans first.bound
  draft := then_.draft.trans first.draft
  drafted := then_.drafted.trans first.drafted
  next := then_.next.trans first.next
  udpOptions := then_.udpOptions.trans first.udpOptions
  leaving := then_.leaving.trans first.leaving
  tcpRows := then_.tcpRows.trans first.tcpRows
  udpRows := then_.udpRows.trans first.udpRows
  over := then_.over.trans first.over
  icmp := then_.icmp.trans first.icmp
  abandoned := then_.abandoned.trans first.abandoned
  udpError := then_.udpError.trans first.udpError
  permitted := then_.permitted.trans first.permitted
  follows := then_.follows.trans first.follows

/-- The step is no poll. -/
def Step.noPoll (step : Step) : Prop :=
  match step.call with
  | .poll .. | .pollEgress .. | .pollOne .. => False
  | _ => True

/-- The ledger with what TCP reported in `events` written in: the last ICMP message of each connection, and the octets
abandoned on it. -/
noncomputable def Program.reported (g : Program) (events : List TcpLayerTopJoin.LayerEvSettle) : Program :=
  { g with
    icmp := fun h => ((g.nm h).bind fun nm => ((reportsOn nm events).filterMap icmpOf).getLast?).orElse fun _ => g.icmp h
    abandoned := fun h => g.abandoned h + ((g.nm h).elim 0 fun nm => ((reportsOn nm events).map abandonedOf).sum) }

theorem Program.reported_nothing (g : Program) : g.reported [] = g := by
  have icmp : (g.reported []).icmp = g.icmp := by
    funext h
    simp only [Program.reported, reportsOn, List.filterMap_nil, List.getLast?_nil]
    cases g.nm h <;> rfl
  have abandoned : (g.reported []).abandoned = g.abandoned := by
    funext h
    simp only [Program.reported, reportsOn, List.filterMap_nil, List.map_nil, List.sum_nil]
    cases g.nm h <;> rfl
  change { g with icmp := (g.reported []).icmp, abandoned := (g.reported []).abandoned } = g
  rw [icmp, abandoned]

/-- The two ledgers say the same of the TCP sockets. -/
structure Program.SameTcp (g g' : Program) : Prop where
  tcps : g'.tcps = g.tcps
  nm : g'.nm = g.nm
  listens : g'.listens = g.listens
  room : g'.room = g.room
  shown : g'.shown = g.shown
  options : g'.options = g.options
  leaving : g'.leaving = g.leaving
  tcpRows : g'.tcpRows = g.tcpRows
  over : g'.over = g.over
  icmp : g'.icmp = g.icmp
  abandoned : g'.abandoned = g.abandoned
  follows : g'.follows = g.follows

theorem Program.SameTcp.refl (g : Program) : Program.SameTcp g g :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A call that took no frame from the device brought no connection its reset or its first octets. -/
theorem no_reset_unread {s : Settings} {g : Program} {step : Step} {r : Records} (read : step.read = []) (d : Dial) :
    ¬ ResetCame s g step r d := by
  rintro ⟨-, -, -, _, _, _, _, _, -, came, -⟩
  rw [read] at came
  cases came

theorem no_octets_unread {s : Settings} {g : Program} {step : Step} {r : Records} (read : step.read = []) (d : Dial) :
    ¬ OctetsCame s g step r d :=
  fun ⟨_, took, _⟩ => took read

/-- `Program.after` writes TCP's reports into what the program knows of its TCP sockets and nothing else, for a call
that takes no frame from the device and is not one of the three polls that move packets. -/
theorem Program.after_tcp (o : Offsets) (s : Settings) (g : Program) (step : Step) (r more : Records)
    (tcpNow : Nat) (noPoll : step.noPoll) (read : step.read = []) :
    Program.SameTcp (g.reported more.tcpEvents) (g.after o s step r more tcpNow) := by
  unfold Step.noPoll at noPoll
  refine { Program.SameTcp.refl (g.reported more.tcpEvents) with
    room := ?_, shown := ?_, leaving := ?_, over := ?_ }
  · simp only [Program.after]
    cases call : step.call <;> simp_all [Program.reported]
  · funext h
    exact ite_eq_right fun ⟨d, _, _, came⟩ => no_octets_unread read d came
  · simp only [Program.after]
    cases call : step.call <;> simp_all [Program.reported]
  · funext h
    exact ite_eq_right fun ⟨d, _, _, came⟩ => no_reset_unread read d came

/-- The same of all sockets, where UDP handed up no error. -/
theorem Program.after_reported (o : Offsets) (s : Settings) (g : Program) (step : Step) (r more : Records)
    (tcpNow : Nat) (noPoll : step.noPoll) (read : step.read = [])
    (udp : ∀ mtu slot, errorsOn mtu slot (passedIn more.udpLog) = []) :
    Program.SameSockets (g.reported more.tcpEvents) (g.after o s step r more tcpNow) :=
  { Program.after_tcp o s g step r more tcpNow noPoll read, Program.SameSockets.refl (g.reported more.tcpEvents) with
    udpError := by
      funext h
      simp only [Program.after, udp, Program.reported]
      cases g.port h <;> rfl }

/-- The same where TCP reported nothing. -/
theorem Program.after_unnoted (o : Offsets) (s : Settings) (g : Program) (step : Step) (r more : Records)
    (tcpNow : Nat) (noPoll : step.noPoll) (read : step.read = [])
    (tcp : more.tcpEvents = [])
    (udp : ∀ mtu slot, errorsOn mtu slot (passedIn more.udpLog) = []) :
    Program.SameSockets g (g.after o s step r more tcpNow) := by
  have same := Program.after_reported o s g step r more tcpNow noPoll read udp
  rwa [tcp, Program.reported_nothing] at same

/-- The same where UDP handed nothing up either. -/
theorem Program.after_sockets (o : Offsets) (s : Settings) (g : Program) (step : Step) (r more : Records)
    (tcpNow : Nat) (noPoll : step.noPoll) (read : step.read = [])
    (tcp : more.tcpEvents = []) (udp : more.udpLog = []) :
    Program.SameSockets g (g.after o s step r more tcpNow) :=
  Program.after_unnoted o s g step r more tcpNow noPoll read tcp fun _ _ => by rw [udp]; rfl

/-- The step gives the interface no group, address or route. -/
def Step.givesNothing (step : Step) : Prop :=
  match step.call with
  | .group _ true | .addresses _ true | .routes _ true => False
  | _ => True

/-- `Program.after` leaves the groups, the addresses and the routes as they were, for a call that
gives none. -/
theorem Program.after_given (o : Offsets) (s : Settings) (g : Program) (step : Step) (r more : Records)
    (tcpNow : Nat) (nothing : step.givesNothing) :
    (g.after o s step r more tcpNow).groups = g.groups ∧ (g.after o s step r more tcpNow).asked = g.asked ∧
      (g.after o s step r more tcpNow).routes = g.routes := by
  unfold Step.givesNothing at nothing
  refine ⟨?_, ?_, ?_⟩
  · simp only [Program.after]
    cases call : step.call with
    | group change answer =>
      rw [call] at nothing
      cases answer
      · cases change <;> rfl
      · exact False.elim nothing
    | _ => rfl
  · simp only [Program.after]
    cases call : step.call with
    | addresses asked answer =>
      rw [call] at nothing
      cases answer
      · rfl
      · exact False.elim nothing
    | _ => rfl
  · simp only [Program.after]
    cases call : step.call with
    | routes asked answer =>
      rw [call] at nothing
      cases answer
      · rfl
      · exact False.elim nothing
    | _ => rfl

/-- The frame of `GivenOf`: the same interface state and a ledger with the same groups, addresses and
routes. -/
theorem GivenOf.frame {im : IpMemory} {face : ifaceOn! lm im} {g g' : Program} (before : GivenOf face g)
    (groups : g'.groups = g.groups) (asked : g'.asked = g.asked) (routes : g'.routes = g.routes) :
    GivenOf face g' where
  groups4 := by rw [groups]; exact before.groups4
  groups6 := by rw [groups]; exact before.groups6
  asked := by rw [asked]; exact before.asked
  routes := by rw [routes]; exact before.routes

/-- A call that gives the interface nothing and leaves its state as it was keeps `GivenOf`. -/
theorem GivenOf.after {im : IpMemory} {face : ifaceOn! lm im} {g : Program} (before : GivenOf face g)
    (o : Offsets) (s : Settings) (step : Step) (r more : Records) (tcpNow : Nat) (nothing : step.givesNothing) :
    GivenOf face (g.after o s step r more tcpNow) :=
  have same := Program.after_given o s g step r more tcpNow nothing
  before.frame same.1 same.2.1 same.2.2

theorem Program.SameSockets.sameTcp {g g' : Program} (same : Program.SameSockets g g') : Program.SameTcp g g' :=
  { same with }

theorem Program.SameTcp.then {a b c : Program} (first : Program.SameTcp a b) (then_ : Program.SameSockets b c) :
    Program.SameTcp a c :=
  ⟨then_.tcps.trans first.tcps, then_.nm.trans first.nm, then_.listens.trans first.listens,
    then_.room.trans first.room, then_.shown.trans first.shown, then_.options.trans first.options,
    then_.leaving.trans first.leaving, then_.tcpRows.trans first.tcpRows, then_.over.trans first.over,
    then_.icmp.trans first.icmp, then_.abandoned.trans first.abandoned, then_.follows.trans first.follows⟩

variable {p : PublicProfile}

/-- The two sets have the same entries, TCP rows held by the same connections with no start of a receive ring moved up,
and the same epoch and clock of the TCP table, and their UDP receive queues only grew. -/
structure SameEntries (set set' : p.Sockets) : Prop where
  tcp : set'.tcp.entries = set.tcp.entries
  rows : TcpLayerTopJoin.RunsKept p.tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host set'.tcp.host
  epoch : set'.tcp.epoch = set.tcp.epoch
  now : set'.tcp.now = set.tcp.now
  udp : set'.udp.entries = set.udp.entries
  queues : UdpRowsAged p.udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp.rows set'.udp.udp.rows

theorem SameEntries.refl (set : p.Sockets) : SameEntries set set := ⟨rfl, .refl _, rfl, rfl, rfl, .refl _⟩

theorem SameEntries.udpRows {set set' : p.Sockets} (same : SameEntries set set') : SameUdpRows set set' :=
  .of_entries same.udp same.queues.queues

/-- A call that leaves the entries of the sockets and the records as they were, with a ledger that says the
same of the sockets, keeps `ProgramOf`, once the interface's parts hold of the new state. -/
theorem ProgramOf.frame_entries {o : Offsets} {s : Settings} {state state' : p.State} {g g' : Program} {r : Records}
    (before : ProgramOf o s state g r) (entries : SameEntries state.sockets state'.sockets)
    (same : Program.SameSockets g g')
    (limit : g'.limit = state'.ifaceState.stack.link.receive_limit)
    (anyIp : g'.anyIp = state'.ifaceState.stack.ip.host.config.any_ip)
    (now : ∃ clock, iface.InterfaceOf.impl.now p.link.mem p.ip.mem state'.ifaceState = ok clock ∧ g'.now = clock.micros.val)
    (addrs : ∃ addressing, iface.InterfaceOf.addressing p.link.mem p.ip.mem state'.ifaceState = ok addressing ∧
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
    exact exists_congr fun _ => by simp only [TcpNamed, TcpEntryAt, entries.tcp]
  tcpOnce := by rw [same.tcps]; exact before.tcpOnce
  unheld := by rw [same.tcps, same.nm]; exact before.unheld
  tcp := by
    intro h e named
    have old := before.tcp h e (by simpa only [TcpNamed, TcpEntryAt, entries.tcp] using named)
    exact
      { named := old.named
        nm := by rw [same.nm]; exact old.nm
        listens := by rw [same.listens]; exact old.listens
        icmp := by rw [same.icmp]; exact old.icmp
        abandoned := by rw [same.abandoned]; exact old.abandoned
        follows := by rw [same.follows]; exact old.follows
        options := by rw [same.options]; exact old.options
        room := by rw [same.room, entries.epoch]; exact old.room
        dated := fun some_ => (old.dated some_).trans_eq (congrArg (·.val) entries.epoch.symm) }
  leaving := by
    intro row e at_ left
    rw [same.leaving]
    obtain ⟨x, mem, is, held⟩ := before.leaving row e (by simpa only [TcpEntryAt, entries.tcp] using at_) left
    exact ⟨x, mem, is, held.step (opens := fun _ => False) entries.rows.holders.heldBut id⟩
  tcpRows := by
    intro row e at_
    rw [same.tcpRows]
    exact before.tcpRows row e (by simpa only [TcpEntryAt, entries.tcp] using at_)
  over := by rw [same.over, same.nm]; exact before.over
  shown := before.shown.same same.shown same.nm
  ahead := by
    intro h e nm named
    rw [same.nm, same.shown]
    exact fun has => (before.ahead h e nm (by simpa only [TcpNamed, TcpEntryAt, entries.tcp] using named) has).of_runs
      entries.rows le_rfl
  runs := by rw [same.nm, same.options]; exact before.runs
  udps := by
    intro h
    rw [same.udps, before.udps h]
    exact exists_congr fun _ => by simp only [UdpNamed, UdpEntryAt, entries.udp]
  udpOnce := by rw [same.udps]; exact before.udpOnce
  udp := by
    intro h e named
    have old := before.udp h e (by simpa only [UdpNamed, UdpEntryAt, entries.udp] using named)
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
    exact before.udpRows row e (by simpa only [UdpEntryAt, entries.udp] using at_)
  udpGiven := by rw [same.udpRows]; simpa only [UdpEntryAt, entries.udp] using before.udpGiven
  bound := by rw [same.udps, same.port, same.bound]; exact before.bound
  unbound := by rw [same.port, same.bound, same.permitted]; exact before.unbound
  permitted := by rw [same.udps, same.permitted]; exact before.permitted
  vacant := by rw [same.udps]; exact before.vacant
  next := by
    rw [same.next, same.udps]
    intro h is
    obtain ⟨held, shown⟩ := before.next h is
    obtain ⟨e, named⟩ := (before.udps h).mp held
    exact ⟨held, shown.same_rows entries.udpRows named (before.udp h e named).named⟩
  drafted := by rw [same.drafted]; exact before.drafted
  limit := limit
  anyIp := anyIp
  now := now
  addrs := addrs
  given := given
  tcpNow := tcpNow
  settled := settled

/-- The same for a call that leaves the whole socket set. -/
theorem ProgramOf.frame {o : Offsets} {s : Settings} {state state' : p.State} {g g' : Program} {r : Records}
    (before : ProgramOf o s state g r) (sockets : state'.sockets = state.sockets)
    (same : Program.SameSockets g g')
    (limit : g'.limit = state'.ifaceState.stack.link.receive_limit)
    (anyIp : g'.anyIp = state'.ifaceState.stack.ip.host.config.any_ip)
    (now : ∃ clock, iface.InterfaceOf.impl.now p.link.mem p.ip.mem state'.ifaceState = ok clock ∧ g'.now = clock.micros.val)
    (addrs : ∃ addressing, iface.InterfaceOf.addressing p.link.mem p.ip.mem state'.ifaceState = ok addressing ∧
      g'.addrs = heldBy addressing)
    (given : GivenOf state'.ifaceState g')
    (tcpNow : g'.tcpNow = state'.sockets.tcp.now.val)
    (settled : ∀ polled, g'.settledAt = some polled →
      polled = state'.ifaceState.now.micros.val ∧
      ∀ wake, PublicWakeSelected p.tcp p.udp state'.ifaceState state'.sockets wake →
        state'.ifaceState.stack.last_now.val < wake.val) :
    ProgramOf o s state' g' r :=
  before.frame_entries (by rw [sockets]; exact .refl _) same limit anyIp now addrs given tcpNow settled

end StackAccept
