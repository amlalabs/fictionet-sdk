import StackProofs.Top.Accept.ProgramOfFrame

/-! # The frame of `ProgramOf` for a call that writes TCP entries

A call that leaves the UDP table as it was, and every TCP row with its tag, its state, its generation
and no less shown, keeps every part of `ProgramOf` but what an entry holds of its socket (`TcpSocketOf`) and
the interface's parts. Those are asked anew.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The two ledgers say the same of everything `ProgramOf` reads but what an entry holds of its TCP
socket. -/
structure Program.SameButTcpSockets (g g' : Program) : Prop where
  tcps : g'.tcps = g.tcps
  nm : g'.nm = g.nm
  shown : g'.shown = g.shown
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
  udpError : g'.udpError = g.udpError
  permitted : g'.permitted = g.permitted
  options : g'.options = g.options

theorem Program.SameButTcpSockets.refl (g : Program) : Program.SameButTcpSockets g g :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {p : PublicProfile}

/-- Every TCP row of the two sets has the same tag, state and generation, and no fewer octets are marked shown. -/
structure SameTcpRows (set set' : p.Sockets) : Prop where
  back : ∀ row e', TcpEntryAt set' row e' →
    ∃ e, TcpEntryAt set row e ∧ e'.tag = e.tag ∧ e'.state = e.state ∧ e'.generation = e.generation ∧
      e.shown.val ≤ e'.shown.val
  forth : ∀ row e, TcpEntryAt set row e →
    ∃ e', TcpEntryAt set' row e' ∧ e'.tag = e.tag ∧ e'.state = e.state ∧ e'.generation = e.generation

theorem ProgramOf.frame_tcp {o : Offsets} {s : Settings} {state state' : p.State} {g g' : Program} {r : Records}
    (before : ProgramOf o s state g r) (udp : state'.sockets.udp = state.sockets.udp)
    (rows : SameTcpRows state.sockets state'.sockets)
    (kept : TcpLayerTopJoin.RunsKept p.tcp.fictionet_layer_tcpmemoryMemoryInst state.sockets.tcp.host
      state'.sockets.tcp.host)
    (places : TcpPlaces s state'.sockets.tcp)
    (same : Program.SameButTcpSockets g g')
    (tcp : ∀ h e, TcpNamed state'.sockets h e → TcpSocketOf state'.sockets g' h e)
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
    constructor
    · rintro ⟨e, minted, at_, tag⟩
      obtain ⟨e', at', tag', -, -⟩ := rows.forth _ e at_
      exact ⟨e', minted, at', tag'.trans tag⟩
    · rintro ⟨e', minted, at', tag⟩
      obtain ⟨e, at_, tag', -, -⟩ := rows.back _ e' at'
      exact ⟨e, minted, at_, tag'.symm.trans tag⟩
  tcpOnce := by rw [same.tcps]; exact before.tcpOnce
  unheld := by rw [same.tcps, same.nm]; exact before.unheld
  tcpPlaces := places
  tcp := tcp
  leaving := by
    intro row e' at' left
    obtain ⟨e, at_, -, state_, -, -⟩ := rows.back row e' at'
    rw [same.leaving]
    obtain ⟨x, mem, is, had⟩ := before.leaving row e at_ (state_.symm.trans left)
    exact ⟨x, mem, is, had.step (opens := fun _ => False) kept.holders.heldBut id⟩
  tcpRows := by
    intro row e' at'
    obtain ⟨e, at_, -, -, generation, -⟩ := rows.back row e' at'
    rw [same.tcpRows, generation]
    exact before.tcpRows row e at_
  over := by rw [same.over, same.nm]; exact before.over
  shown := before.shown.same same.shown same.nm
  ahead := by
    rintro h e' nm ⟨minted, at', tag⟩
    obtain ⟨e, at_, tag', -, -, marks⟩ := rows.back _ e' at'
    rw [same.nm, same.shown]
    exact fun has => (before.ahead h e nm ⟨minted, at_, tag'.symm.trans tag⟩ has).of_runs kept marks
  runs := by rw [same.nm, same.options]; exact before.runs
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
  bound := by rw [same.udps, same.port, same.bound]; exact before.bound
  unbound := by rw [same.port, same.bound, same.permitted]; exact before.unbound
  permitted := by rw [same.udps, same.permitted]; exact before.permitted
  vacant := by rw [same.udps]; exact before.vacant
  next := by rw [same.next, same.udps, udp]; exact before.next
  drafted := by rw [same.drafted]; exact before.drafted
  limit := limit
  anyIp := anyIp
  now := now
  addrs := addrs
  given := given
  tcpNow := tcpNow
  settled := settled

end StackAccept
