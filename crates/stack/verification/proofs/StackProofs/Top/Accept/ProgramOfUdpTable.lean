import StackProofs.Top.Accept.ProgramOfTcpTable

/-! # The frame of `ProgramOf` for a call on the UDP table

A call that leaves the TCP table and the records of TCP as they were keeps every part of `ProgramOf` that reads them.
The parts that read the UDP table (`UdpTableOf`) and the interface's parts are asked anew.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- The parts of `ProgramOf` that read the UDP table. -/
structure UdpTableOf (set : p.Sockets) (g : Program) (r : Records) : Prop where
  udps : ∀ h, h ∈ g.udps ↔ ∃ e, UdpNamed set h e
  udpOnce : g.udps.Nodup
  udp : ∀ h e, UdpNamed set h e → UdpSocketOf g h e
  udpRows : ∀ row e, UdpEntryAt set row e → e.generation.val = g.udpRows.count row
  udpGiven : ∀ row ∈ g.udpRows, ∃ e, UdpEntryAt set row e
  bound : ∀ h ∈ g.udps, ∀ slot : Usize, slot.val = h.row.val →
    boundAt slot (udpCalls (ordinaryIn r.udpLog)) = (g.port h).map fun at_ => (g.bound h, at_.2)
  unbound : ∀ h, g.port h = none → g.bound h = none ∧ g.permitted h = false
  permitted : ∀ h ∈ g.udps, ∀ slot : Usize, slot.val = h.row.val →
    g.permitted h = permittedAt slot (ordinaryIn r.udpLog) false
  vacant : ∀ slot : Usize, (∀ h ∈ g.udps, slot.val ≠ h.row.val) →
    boundAt slot (udpCalls (ordinaryIn r.udpLog)) = none ∧ permittedAt slot (ordinaryIn r.udpLog) false = false
  next : ∀ h, g.next h ≠ {} → h ∈ g.udps ∧ UdpShownIs set.udp h (g.next h)
  drafted : ∀ h, g.drafted h ≤ r.ended.length

theorem ProgramOf.udpTable {o : Offsets} {s : Settings} {state : p.State} {g : Program} {r : Records}
    (program : ProgramOf o s state g r) : UdpTableOf state.sockets g r :=
  { program with }

/-- A ledger that says the same of the sockets holds the same of the UDP table. -/
theorem UdpTableOf.same {set : p.Sockets} {g g' : Program} {r : Records} (table : UdpTableOf set g r)
    (same : Program.SameSockets g g') : UdpTableOf set g' r where
  udps := by rw [same.udps]; exact table.udps
  udpOnce := by rw [same.udps]; exact table.udpOnce
  udp := fun h e named =>
    let old := table.udp h e named
    { named := old.named
      options := by rw [same.udpOptions]; exact old.options
      error := by rw [same.udpError]; exact old.error
      slot := by rw [same.port]; exact old.slot
      placed := by rw [same.draft]; exact old.placed
      draft := by rw [same.draft]; exact old.draft }
  udpRows := by rw [same.udpRows]; exact table.udpRows
  udpGiven := by rw [same.udpRows]; exact table.udpGiven
  bound := by rw [same.udps, same.port, same.bound]; exact table.bound
  unbound := by rw [same.port, same.bound, same.permitted]; exact table.unbound
  permitted := by rw [same.udps, same.permitted]; exact table.permitted
  vacant := by rw [same.udps]; exact table.vacant
  next := by rw [same.next, same.udps]; exact table.next
  drafted := by rw [same.drafted]; exact table.drafted

/-- The frame of a call that leaves TCP's table and TCP's records as they were. -/
theorem ProgramOf.frame_udp_records {o : Offsets} {s : Settings} {state state' : p.State}
    {g g' : Program} {r r' : Records}
    (before : ProgramOf o s state g r) (tcp : state'.sockets.tcp = state.sockets.tcp)
    (tcpLog : r'.tcpLog = r.tcpLog) (tcpEvents : r'.tcpEvents = r.tcpEvents)
    (same : Program.SameTcp g g') (table : UdpTableOf state'.sockets g' r')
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
    ProgramOf o s state' g' r' :=
  have onTcp : TcpTableOf o s state'.sockets g' r' := ((before.tcpTable.same same).same_table (set' := state'.sockets)
    (fun _ read => by rw [tcp]; exact read) (by rw [tcp]) (by rw [tcp])).same_records tcpLog tcpEvents
  { onTcp, table with limit, anyIp, now, addrs, given, tcpNow, settled }

/-- Calls that say nothing new of any slot leave the table true. -/
theorem UdpTableOf.same_records {p : PublicProfile} {set : p.Sockets} {g : Program} {r r' : Records}
    (table : UdpTableOf set g r)
    (records : ∀ slot,
      boundAt slot (udpCalls (ordinaryIn r'.udpLog)) = boundAt slot (udpCalls (ordinaryIn r.udpLog)) ∧
        permittedAt slot (ordinaryIn r'.udpLog) false = permittedAt slot (ordinaryIn r.udpLog) false)
    (ended : r.ended.length ≤ r'.ended.length) : UdpTableOf set g r' :=
  { table with
    bound := fun h held slot place => (records slot).1.trans (table.bound h held slot place)
    permitted := fun h held slot place => (table.permitted h held slot place).trans (records slot).2.symm
    vacant := fun slot free => by rw [(records slot).1, (records slot).2]; exact table.vacant slot free
    drafted := fun h => (table.drafted h).trans ended }

end StackAccept
