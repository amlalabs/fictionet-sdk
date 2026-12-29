import StackProofs.Top.Accept.ProgramOfFrame
import StackProofs.Top.Glue.PollInitialSockets

/-! # The frame of `ProgramOf` for a call that changes which TCP rows are in use

A call that leaves the UDP table as it was keeps every part of `ProgramOf` that reads the UDP table.
The parts that read the TCP table (`TcpTableOf`) and the interface's parts are asked anew.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- The parts of `ProgramOf` that read the TCP table. -/
structure TcpTableOf (o : Offsets) (s : Settings) (set : p.Sockets) (g : Program) (r : Records) : Prop where
  tcps : ∀ h, h ∈ g.tcps ↔ ∃ e, TcpNamed set h e
  tcpOnce : g.tcps.Nodup
  unheld : ∀ h, h ∉ g.tcps → g.nm h = none
  tcpPlaces : TcpPlaces s set.tcp
  tcp : ∀ h e, TcpNamed set h e → TcpSocketOf set g h e
  leaving : ∀ row e, TcpEntryAt set row e → e.state = .Leaving → ∃ x ∈ g.leaving, x.1 = row ∧ LeftRow set.tcp x
  tcpRows : ∀ row e, TcpEntryAt set row e → e.generation.val = g.tcpRows.count row
  over : ∀ {how} h nm, g.over h = some how → g.nm h = some nm → ConnectionNow o s r nm fun _ log => OverAs how log
  shown : ShownReceivable o s g r
  ahead : ∀ h e nm, TcpNamed set h e → g.nm h = some nm →
    RunAhead p.tcp.fictionet_layer_tcpmemoryMemoryInst s.tcp r.tcpLog set.tcp.host nm (g.shown h).length e.shown.val
  runs : ∀ h nm, g.nm h = some nm → RunsWith (userCalls r.tcpEvents) nm (g.options h)

theorem ProgramOf.tcpTable {o : Offsets} {s : Settings} {state : p.State} {g : Program} {r : Records}
    (program : ProgramOf o s state g r) : TcpTableOf o s state.sockets g r :=
  ⟨program.tcps, program.tcpOnce, program.unheld, program.tcpPlaces, program.tcp, program.leaving,
    program.tcpRows, program.over, program.shown, program.ahead, program.runs⟩

/-- A ledger that says the same of the TCP sockets holds the same of the TCP table. -/
theorem TcpTableOf.same {o : Offsets} {s : Settings} {set : p.Sockets} {g g' : Program} {r : Records}
    (table : TcpTableOf o s set g r) (same : Program.SameTcp g g') : TcpTableOf o s set g' r where
  tcps := by rw [same.tcps]; exact table.tcps
  tcpOnce := by rw [same.tcps]; exact table.tcpOnce
  unheld := by rw [same.tcps, same.nm]; exact table.unheld
  tcpPlaces := table.tcpPlaces
  tcp := by
    intro h e named
    have old := table.tcp h e named
    exact
      { named := old.named
        nm := by rw [same.nm]; exact old.nm
        listens := by rw [same.listens]; exact old.listens
        icmp := by rw [same.icmp]; exact old.icmp
        abandoned := by rw [same.abandoned]; exact old.abandoned
        options := by rw [same.options]; exact old.options
        room := by rw [same.room]; exact old.room
        dated := old.dated }
  leaving := by rw [same.leaving]; exact table.leaving
  tcpRows := by rw [same.tcpRows]; exact table.tcpRows
  over := by rw [same.over, same.nm]; exact table.over
  shown := table.shown.same same.shown same.nm
  ahead := by rw [same.nm, same.shown]; exact table.ahead
  runs := by rw [same.nm, same.options]; exact table.runs

/-- Records with the same of TCP hold the same of the TCP table. -/
theorem TcpTableOf.same_records {o : Offsets} {s : Settings} {set : p.Sockets} {g : Program} {r r' : Records}
    (table : TcpTableOf o s set g r) (tcpLog : r'.tcpLog = r.tcpLog) (tcpEvents : r'.tcpEvents = r.tcpEvents) :
    TcpTableOf o s set g r' := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := r
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := r'
  simp only at tcpLog tcpEvents
  subst tcpLog tcpEvents
  exact { table with }

/-- A set with the same TCP entries, the same TCP host and the same count of rooms' ends holds the same
of the TCP table. -/
theorem TcpTableOf.same_table {o : Offsets} {s : Settings} {set set' : p.Sockets} {g : Program} {r : Records}
    (table : TcpTableOf o s set g r)
    (entries : ∀ es, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref set.tcp.entries = ok es →
      p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref set'.tcp.entries = ok es)
    (host : set'.tcp.host = set.tcp.host) (epoch : set'.tcp.epoch = set.tcp.epoch) :
    TcpTableOf o s set' g r := by
  obtain ⟨⟨n, rows, count⟩, ⟨es, read, length⟩, small⟩ := table.tcpPlaces
  have back : ∀ row e, TcpEntryAt set' row e → TcpEntryAt set row e := by
    rintro row e ⟨es', read', at'⟩
    obtain rfl := Library.ok_inj ((entries es read).symm.trans read')
    exact ⟨es, read, at'⟩
  have forth : ∀ row e, TcpEntryAt set row e → TcpEntryAt set' row e := by
    rintro row e ⟨es', read', at'⟩
    exact ⟨es', entries es' read', at'⟩
  exact
    { tcps := fun h => (table.tcps h).trans
        ⟨fun ⟨e, minted, at_, tag⟩ => ⟨e, minted, forth _ _ at_, tag⟩,
          fun ⟨e, minted, at_, tag⟩ => ⟨e, minted, back _ _ at_, tag⟩⟩
      tcpOnce := table.tcpOnce
      unheld := table.unheld
      tcpPlaces := ⟨⟨n, by rw [tcpSockets_rows_of_host host]; exact rows, count⟩, ⟨es, entries es read, length⟩, small⟩
      tcp := fun h e ⟨minted, at_, tag⟩ => by
        have old := table.tcp h e ⟨minted, back _ _ at_, tag⟩
        exact ⟨old.named, old.nm, old.listens, old.icmp, old.abandoned, old.options, by rw [epoch]; exact old.room,
          by rw [epoch]; exact old.dated⟩
      leaving := fun row e at_ => by simpa only [LeftRow, host] using table.leaving row e (back _ _ at_)
      tcpRows := fun row e at_ => table.tcpRows row e (back _ _ at_)
      over := table.over
      shown := table.shown
      ahead := fun h e nm ⟨minted, at_, tag⟩ => by rw [host]; exact table.ahead h e nm ⟨minted, back _ _ at_, tag⟩
      runs := table.runs }

/-- The two ledgers say the same of the UDP sockets. -/
structure Program.SameUdp (g g' : Program) : Prop where
  udps : g'.udps = g.udps
  port : g'.port = g.port
  bound : g'.bound = g.bound
  draft : g'.draft = g.draft
  drafted : g'.drafted = g.drafted
  next : g'.next = g.next
  udpOptions : g'.udpOptions = g.udpOptions
  udpRows : g'.udpRows = g.udpRows
  udpError : g'.udpError = g.udpError
  permitted : g'.permitted = g.permitted

theorem Program.SameUdp.refl (g : Program) : Program.SameUdp g g :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Program.SameUdp.then {a b c : Program} (first : Program.SameUdp a b) (then_ : Program.SameSockets b c) :
    Program.SameUdp a c :=
  ⟨then_.udps.trans first.udps, then_.port.trans first.port, then_.bound.trans first.bound,
    then_.draft.trans first.draft, then_.drafted.trans first.drafted, then_.next.trans first.next,
    then_.udpOptions.trans first.udpOptions, then_.udpRows.trans first.udpRows,
    then_.udpError.trans first.udpError, then_.permitted.trans first.permitted⟩

/-- The two ledgers say the same of every TCP socket but `h`, and what the program gave up it still has given up. -/
structure Program.SameOthers (h : sockets.TcpHandle) (g g' : Program) : Prop where
  tcps : ∀ k, k ≠ h → (k ∈ g'.tcps ↔ k ∈ g.tcps)
  nm : ∀ k, k ≠ h → g'.nm k = g.nm k
  listens : ∀ k, k ≠ h → g'.listens k = g.listens k
  room : ∀ k, k ≠ h → g'.room k = g.room k
  shown : ∀ k, k ≠ h → g'.shown k = g.shown k
  options : ∀ k, k ≠ h → g'.options k = g.options k
  over : ∀ k, k ≠ h → g'.over k = g.over k
  icmp : ∀ k, k ≠ h → g'.icmp k = g.icmp k
  abandoned : ∀ k, k ≠ h → g'.abandoned k = g.abandoned k
  leaving : ∀ x ∈ g.leaving, x ∈ g'.leaving

theorem Program.SameOthers.refl (h : sockets.TcpHandle) (g : Program) : Program.SameOthers h g g :=
  ⟨fun _ _ => .rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => id⟩

/-- The entry of another socket is as true of the second ledger. -/
theorem TcpSocketOf.others {set : p.Sockets} {g g' : Program} {h k : sockets.TcpHandle} {e : sockets.TcpEntry}
    (is : TcpSocketOf set g k e) (same : Program.SameOthers h g g') (ne : k ≠ h) : TcpSocketOf set g' k e where
  named := is.named
  nm := (same.nm k ne).trans is.nm
  listens := by rw [same.listens k ne]; exact is.listens
  icmp := is.icmp.trans (same.icmp k ne).symm
  abandoned := by rw [same.abandoned k ne]; exact is.abandoned
  options := by rw [same.options k ne]; exact is.options
  room := by rw [same.room k ne]; exact is.room
  dated := is.dated

/-- The frame of a call that leaves UDP's table and UDP's records as they were. -/
theorem ProgramOf.frame_tcp_records {o : Offsets} {s : Settings} {state state' : p.State}
    {g g' : Program} {r r' : Records}
    (before : ProgramOf o s state g r) (udp : state'.sockets.udp = state.sockets.udp)
    (udpLog : r'.udpLog = r.udpLog) (ended : r'.ended = r.ended)
    (same : Program.SameUdp g g') (table : TcpTableOf o s state'.sockets g' r')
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
    ProgramOf o s state' g' r' where
  tcps := table.tcps
  tcpOnce := table.tcpOnce
  unheld := table.unheld
  tcpPlaces := table.tcpPlaces
  tcp := table.tcp
  leaving := table.leaving
  tcpRows := table.tcpRows
  over := table.over
  shown := table.shown
  ahead := table.ahead
  runs := table.runs
  udps := by
    intro h
    rw [same.udps, before.udps h]
    exact exists_congr fun e => by simp only [UdpNamed, UdpEntryAt, udp]
  udpOnce := by rw [same.udps]; exact before.udpOnce
  udp := by
    intro h e named
    have named' : UdpNamed state.sockets h e := by simpa only [UdpNamed, UdpEntryAt, udp] using named
    have old := before.udp h e named'
    exact
      { named := old.named
        options := by rw [same.udpOptions]; exact old.options
        error := by rw [same.udpError]; exact old.error
        slot := by rw [same.port]; exact old.slot
        placed := by rw [same.draft]; exact old.placed
        draft := by rw [same.draft]; exact old.draft }
  udpRows := by
    intro row e at'
    rw [same.udpRows]
    exact before.udpRows row e (by simpa only [UdpEntryAt, udp] using at')
  udpGiven := by rw [same.udpRows]; simpa only [UdpEntryAt, udp] using before.udpGiven
  bound := by rw [same.udps, same.port, same.bound, udpLog]; exact before.bound
  unbound := by rw [same.port, same.bound, same.permitted]; exact before.unbound
  permitted := by rw [same.udps, same.permitted, udpLog]; exact before.permitted
  vacant := by rw [same.udps, udpLog]; exact before.vacant
  next := by rw [same.next, same.udps, udp]; exact before.next
  drafted := by rw [same.drafted, ended]; exact before.drafted
  limit := limit
  anyIp := anyIp
  now := now
  addrs := addrs
  given := given
  tcpNow := tcpNow
  settled := settled

/-- The same where the records are as they were too. -/
theorem ProgramOf.frame_tcp_table {o : Offsets} {s : Settings} {state state' : p.State} {g g' : Program} {r : Records}
    (before : ProgramOf o s state g r) (udp : state'.sockets.udp = state.sockets.udp)
    (same : Program.SameUdp g g') (table : TcpTableOf o s state'.sockets g' r)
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
  before.frame_tcp_records udp rfl rfl same table limit anyIp now addrs given tcpNow settled

end StackAccept
