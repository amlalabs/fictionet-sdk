import StackProofs.Top.Accept.ProgramOfUdpTable

/-! # The frame of `ProgramOf` for a call that writes UDP entries only

A call that leaves the TCP table, the records, and the UDP rows (`SameUdpRows`) keeps
`ProgramOf`, once the new ledger holds of each UDP entry a handle names (`UdpSocketOf`) and of the
interface. The ledger may differ in the options, the error and the placed datagram of UDP sockets.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The two ledgers say the same of the program's sockets but for the options, the error and the
placed datagram of a UDP socket. -/
structure Program.SameButUdpSockets (g g' : Program) : Prop extends Program.SameTcp g g' where
  udps : g'.udps = g.udps
  port : g'.port = g.port
  bound : g'.bound = g.bound
  drafted : g'.drafted = g.drafted
  next : g'.next = g.next
  udpRows : g'.udpRows = g.udpRows
  permitted : g'.permitted = g.permitted

variable {p : PublicProfile}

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
    ProgramOf o s state' g' r :=
  before.frame_udp_records tcp rfl rfl same.toSameTcp
    { udps := by rw [same.udps]; exact before.udps_same_rows rows
      udpOnce := by rw [same.udps]; exact before.udpOnce
      udp := udp
      udpRows := by rw [same.udpRows]; exact before.udpRows_same_rows rows
      bound := by rw [same.udps, same.port, same.bound]; exact before.bound
      unbound := by rw [same.port, same.bound]; exact before.unbound
      permitted := by rw [same.udps, same.permitted]; exact before.permitted
      next := by rw [same.next, same.udps]; exact fun h d is => (before.next h d is).imp_right (·.same_rows rows)
      drafted := by rw [same.drafted]; exact before.drafted }
    limit anyIp now addrs given tcpNow settled

end StackAccept
