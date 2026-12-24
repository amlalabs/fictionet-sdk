import StackProofs.Top.Accept.ProgramOfFrame

/-! # The frame of `ProgramOf` for a call that writes UDP entries only

A call that leaves the TCP table, the records, and every UDP row's tag, state and generation keeps
`ProgramOf`, once the new ledger holds of each UDP entry a handle names (`UdpSocketOf`) and of the
interface. The ledger may differ in the options, the error and the placed datagram of UDP sockets.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The two ledgers say the same of the program's sockets but for the options, the error and the
placed datagram of a UDP socket. -/
structure Program.SameButUdpSockets (g g' : Program) : Prop where
  tcps : g'.tcps = g.tcps
  nm : g'.nm = g.nm
  listens : g'.listens = g.listens
  room : g'.room = g.room
  shown : g'.shown = g.shown
  options : g'.options = g.options
  udps : g'.udps = g.udps
  port : g'.port = g.port
  bound : g'.bound = g.bound
  drafted : g'.drafted = g.drafted
  next : g'.next = g.next
  leaving : g'.leaving = g.leaving
  tcpRows : g'.tcpRows = g.tcpRows
  udpRows : g'.udpRows = g.udpRows
  over : g'.over = g.over
  icmp : g'.icmp = g.icmp
  abandoned : g'.abandoned = g.abandoned
  permitted : g'.permitted = g.permitted

variable {p : PublicProfile}

/-- Every UDP row of the two sets has the same tag, state and generation. -/
structure SameUdpRows (set set' : p.Sockets) : Prop where
  back : ∀ row e', UdpEntryAt set' row e' →
    ∃ e, UdpEntryAt set row e ∧ e'.tag = e.tag ∧ e'.state = e.state ∧ e'.generation = e.generation
  forth : ∀ row e, UdpEntryAt set row e →
    ∃ e', UdpEntryAt set' row e' ∧ e'.tag = e.tag ∧ e'.state = e.state ∧ e'.generation = e.generation

/-- The program has the same UDP sockets after a call that keeps the rows. -/
theorem ProgramOf.udps_same_rows {o : Offsets} {s : Settings} {state : p.State} {set' : p.Sockets} {g : Program}
    {r : Records} (before : ProgramOf o s state g r) (rows : SameUdpRows state.sockets set') (h : sockets.UdpHandle) :
    h ∈ g.udps ↔ ∃ e, UdpNamed set' h e := by
  rw [before.udps h]
  constructor
  · rintro ⟨e, minted, at_, tag⟩
    obtain ⟨e', at', tag', -, -⟩ := rows.forth _ e at_
    exact ⟨e', minted, at', tag'.trans tag⟩
  · rintro ⟨e', minted, at', tag⟩
    obtain ⟨e, at_, tag', -, -⟩ := rows.back _ e' at'
    exact ⟨e, minted, at_, tag'.symm.trans tag⟩

/-- A row was given out as often as its entry counts, after a call that keeps the rows. -/
theorem ProgramOf.udpRows_same_rows {o : Offsets} {s : Settings} {state : p.State} {set' : p.Sockets} {g : Program}
    {r : Records} (before : ProgramOf o s state g r) (rows : SameUdpRows state.sockets set') (row : U32)
    (e' : sockets.UdpEntry) (at' : UdpEntryAt set' row e') : e'.generation.val = g.udpRows.count row := by
  obtain ⟨e, at_, -, -, generation⟩ := rows.back row e' at'
  rw [generation]
  exact before.udpRows row e at_

theorem ProgramOf.frame_udp {o : Offsets} {s : Settings} {state state' : p.State} {g g' : Program} {r : Records}
    (before : ProgramOf o s state g r) (tcp : state'.sockets.tcp = state.sockets.tcp)
    (rows : SameUdpRows state.sockets state'.sockets) (same : Program.SameButUdpSockets g g')
    (udp : ∀ h e, UdpNamed state'.sockets h e → UdpSocketOf g' h e)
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
    exact exists_congr fun e => by simp only [TcpNamed, TcpEntryAt, tcp]
  tcpOnce := by rw [same.tcps]; exact before.tcpOnce
  unheld := by rw [same.tcps, same.nm]; exact before.unheld
  tcpPlaces := by rw [tcp]; exact before.tcpPlaces
  tcp := by
    intro h e named
    have named' : TcpNamed state.sockets h e := by simpa only [TcpNamed, TcpEntryAt, tcp] using named
    have old := before.tcp h e named'
    exact
      { named := old.named
        nm := by rw [same.nm]; exact old.nm
        listens := by rw [same.listens]; exact old.listens
        icmp := by rw [same.icmp]; exact old.icmp
        abandoned := by rw [same.abandoned]; exact old.abandoned
        options := by rw [same.options]; exact old.options
        room := by
          show (g'.room h).length = if e.room_epoch = state'.sockets.tcp.epoch then e.room.val else 0
          rw [same.room, tcp]; exact old.room }
  leaving := by
    intro row e at'
    rw [same.leaving, tcp]
    exact before.leaving row e (by simpa only [TcpEntryAt, tcp] using at')
  tcpRows := by
    intro row e at'
    rw [same.tcpRows]
    exact before.tcpRows row e (by simpa only [TcpEntryAt, tcp] using at')
  over := by rw [same.over, same.nm]; exact before.over
  shown := before.shown.same same.shown same.nm
  runs := by rw [same.nm, same.options]; exact before.runs
  udps := by rw [same.udps]; exact before.udps_same_rows rows
  udpOnce := by rw [same.udps]; exact before.udpOnce
  udp := udp
  udpRows := by rw [same.udpRows]; exact before.udpRows_same_rows rows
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
