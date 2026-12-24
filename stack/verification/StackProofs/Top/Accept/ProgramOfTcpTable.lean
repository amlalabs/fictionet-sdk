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
  leaving : ∀ row e, TcpEntryAt set row e → e.state = .Leaving → ∃ x ∈ g.leaving, x.1 = row
  tcpRows : ∀ row e, TcpEntryAt set row e → e.generation.val = g.tcpRows.count row
  over : ∀ h nm, g.over h ≠ none → g.nm h = some nm →
    ConnectionNow o s r nm fun _ log => ended (proj (entries log)) = true ∨ userEnded log = true
  shown : ∀ h, g.shown h ≠ [] → ∃ nm, g.nm h = some nm ∧ Receivable o s r nm (g.shown h)
  runs : ∀ h nm, g.nm h = some nm → RunsWith (userCalls r.tcpEvents) nm (g.options h)

theorem ProgramOf.tcpTable {o : Offsets} {s : Settings} {state : p.State} {g : Program} {r : Records}
    (program : ProgramOf o s state g r) : TcpTableOf o s state.sockets g r :=
  ⟨program.tcps, program.tcpOnce, program.unheld, program.tcpPlaces, program.tcp, program.leaving,
    program.tcpRows, program.over, program.shown, program.runs⟩

/-- A ledger that says the same of the sockets holds the same of the TCP table. -/
theorem TcpTableOf.same {o : Offsets} {s : Settings} {set : p.Sockets} {g g' : Program} {r : Records}
    (table : TcpTableOf o s set g r) (same : Program.SameSockets g g') : TcpTableOf o s set g' r where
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
        room := by rw [same.room]; exact old.room }
  leaving := by rw [same.leaving]; exact table.leaving
  tcpRows := by rw [same.tcpRows]; exact table.tcpRows
  over := by rw [same.over, same.nm]; exact table.over
  shown := by rw [same.shown, same.nm]; exact table.shown
  runs := by rw [same.nm, same.options]; exact table.runs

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
        exact ⟨old.named, old.nm, old.listens, old.icmp, old.abandoned, old.options, by rw [epoch]; exact old.room⟩
      leaving := fun row e at_ => table.leaving row e (back _ _ at_)
      tcpRows := fun row e at_ => table.tcpRows row e (back _ _ at_)
      over := table.over
      shown := table.shown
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

theorem Program.SameUdp.then {a b c : Program} (first : Program.SameUdp a b) (then_ : Program.SameSockets b c) :
    Program.SameUdp a c :=
  ⟨then_.udps.trans first.udps, then_.port.trans first.port, then_.bound.trans first.bound,
    then_.draft.trans first.draft, then_.drafted.trans first.drafted, then_.next.trans first.next,
    then_.udpOptions.trans first.udpOptions, then_.udpRows.trans first.udpRows,
    then_.udpError.trans first.udpError, then_.permitted.trans first.permitted⟩

theorem ProgramOf.frame_tcp_table {o : Offsets} {s : Settings} {state state' : p.State} {g g' : Program} {r : Records}
    (before : ProgramOf o s state g r) (udp : state'.sockets.udp = state.sockets.udp)
    (same : Program.SameUdp g g') (table : TcpTableOf o s state'.sockets g' r)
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
  tcps := table.tcps
  tcpOnce := table.tcpOnce
  unheld := table.unheld
  tcpPlaces := table.tcpPlaces
  tcp := table.tcp
  leaving := table.leaving
  tcpRows := table.tcpRows
  over := table.over
  shown := table.shown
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
  udpWaits := by
    intro row e slot at'
    exact before.udpWaits row e slot (by simpa only [UdpEntryAt, udp] using at')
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

end StackAccept
