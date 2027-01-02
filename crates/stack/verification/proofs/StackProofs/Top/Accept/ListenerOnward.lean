import StackProofs.Top.Accept.ListenerAlong
import StackProofs.Top.Accept.ListenerLater
import StackProofs.Top.Accept.ListenerLaterOwed
import StackProofs.Top.Accept.ListenerLaterRefused
import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Glue.PollTcpOtherRows
import TcpLayer.Top.Calls.SameButReports

/-! # What the rest of a call on a listener leaves of the sockets it is not on

A part of a call on a listener tells of its socket at the records after that part, and the text of the call reads the records
after the whole. `ListenerOnward` is what holds from one point of the call to a later one, and `ListenerAlong.told_later` takes
what a part told to the later point.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {i : p.Iface} {a b c : p.Sockets} {began g told last : Program}
  {r more later rest : Records} {step part : Step} {on also linked linked' : sockets.TcpHandle → Prop}

local notation "TcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The socket `h` has its row, the connection on it and what the program knows of that. Which socket comes next in its list is
not of these. -/
structure SocketLeft (h : sockets.TcpHandle) (a b : p.Sockets) (g told : Program) (rest : Records) : Prop where
  still : TcpSocketStill p.tcp p.udp h a b
  has : h ∈ told.tcps ↔ h ∈ g.tcps
  named : told.nm h = g.nm h
  row : ∀ nm, g.nm h = some nm → TcpTop.SameButReports TcpMem nm.row a.tcp.host b.tcp.host
  unset : ∀ nm, g.nm h = some nm → NoSetOn nm (userCalls rest.tcpEvents)

/-- From the sockets `a` and the program `g` on, after the records `r`, calls on the sockets of `on` and writes of which one
comes next after those of `linked` came to `b` and `told`, with `rest` on record. A connection on `r` went only onward, a reset
waits as long as it did, and memory changed hands only where a socket takes it when it opens. -/
structure ListenerOnward (s : Settings) (r : Records) (on linked : sockets.TcpHandle → Prop) (a b : p.Sockets)
    (g told : Program) (rest : Records) : Prop where
  events : ∃ asked : List (TcpSettleCall × TcpSettleAnswer), rest.tcpEvents = TcpTop.callEvents asked
  kept : ∀ nm : fictionet_interface_streams.tcp.TcpName, tcpNameId nm ∈ names (toHostLog (TcpLayerTopJoin.project r.tcpLog)) →
    TcpTop.NameKept TcpMem (tcpAtMtu a.tcp.host s.mtu) (tcpAtMtu b.tcp.host s.mtu) nm
  owed : a.tcp.host.owed_len.val ≤ b.tcp.host.owed_len.val
  memory : s.tcpAtOpen = false → ∀ e ∈ rest.tcpLog, ∀ slot, e.fitted slot = none
  others : ∀ h ∈ g.tcps, ¬ on h → SocketLeft h a b g told rest
  lists : ∀ h ∈ g.tcps, ¬ on h → ¬ linked h → told.follows h = g.follows h ∧
    sockets.tcp_calls.TcpSockets.next_of p.tcp b.tcp h = sockets.tcp_calls.TcpSockets.next_of p.tcp a.tcp h

theorem ListenerOnward.refl : ListenerOnward s r on linked a a g g {} where
  events := ⟨[], rfl⟩
  kept _ _ := .refl _
  owed := le_rfl
  memory _ _ none_ := nomatch none_
  others _ _ _ := ⟨.refl a, .rfl, rfl,
    fun _ _ => .of_row p.storage.tcpLayer (fun counted => ⟨_, counted⟩) rfl, fun _ _ _ none_ => nomatch none_⟩
  lists _ _ _ _ := ⟨rfl, rfl⟩

theorem ListenerOnward.trans (first : ListenerOnward s r on linked a b g told more)
    (then_ : ListenerOnward s (r.and more) also linked' b c told last rest) :
    ListenerOnward s r (fun h => on h ∨ also h) (fun h => linked h ∨ linked' h) a c g last (more.and rest) where
  events := by
    obtain ⟨⟨one, is⟩, two, is'⟩ := And.intro first.events then_.events
    exact ⟨one ++ two, by simp only [Records.and, is, is', TcpTop.callEvents, List.flatMap_append]⟩
  kept nm named := (first.kept nm named).trans (then_.kept nm (TcpLayerTopJoin.named_append named))
  owed := first.owed.trans then_.owed
  memory atOpen e here := (List.mem_append.mp here).elim (first.memory atOpen e) (then_.memory atOpen e)
  others h has no := by
    obtain ⟨no, no'⟩ := not_or.mp no
    have one := first.others h has no
    have two := then_.others h (one.has.mpr has) no'
    refine ⟨one.still.trans two.still, two.has.trans one.has, two.named.trans one.named, fun nm named =>
      (one.row nm named).trans (two.row nm (one.named.trans named)), fun nm named => ?_⟩
    obtain ⟨asked, is⟩ := then_.events
    have unset := two.unset nm (one.named.trans named)
    rw [is] at unset
    rw [show (more.and rest).tcpEvents = more.tcpEvents ++ rest.tcpEvents from rfl, is, userCalls_append_callEvents]
    exact fun call here => (List.mem_append.mp here).elim (one.unset nm named call) (unset call)
  lists h has no unlinked := by
    obtain ⟨⟨no, no'⟩, unlinked, unlinked'⟩ := And.intro (not_or.mp no) (not_or.mp unlinked)
    have one := first.lists h has no unlinked
    have two := then_.lists h ((first.others h has no).has.mpr has) no' unlinked'
    exact ⟨two.1.trans one.1, two.2.trans one.2⟩

/-- The same of more sockets that calls or writes were on. -/
theorem ListenerOnward.mono (onward : ListenerOnward s r on linked a b g told rest) (more : ∀ h, on h → also h)
    (writes : ∀ h, linked h → also h ∨ linked' h) : ListenerOnward s r also linked' a b g told rest :=
  { onward with
    others := fun h has no => onward.others h has (no ∘ more h)
    lists := fun h has no unlinked => onward.lists h has (no ∘ more h) fun is => (writes h is).elim no unlinked }

/-- What the program knows of the sockets that a call is not on stays. -/
private theorem TellsTcp.leaves {o : Offsets} {calls : List UserCall} {call : ProgramCall} {h : sockets.TcpHandle}
    (tells : TellsTcp o s r part calls g told call) (one : ofListener call = true) (has : h ∈ g.tcps)
    (no : socketOf call ≠ some h) :
    (h ∈ told.tcps ↔ h ∈ g.tcps) ∧ told.nm h = g.nm h ∧ told.follows h = g.follows h := by
  cases call with
  | tcpAdd _ answer =>
    cases answer with
    | Err _ => obtain ⟨-, rfl, -⟩ := tells; exact ⟨.rfl, rfl, rfl⟩
    | Ok k =>
      obtain ⟨-, fresh, -, -, _, -, rfl⟩ := tells
      have ne : h ≠ k := fun is => fresh (is ▸ has)
      simp [Program.withoutTcp, put, ne]
  | tcpOptions _ _ answer => cases answer <;> obtain ⟨-, rfl, -⟩ := tells <;> exact ⟨.rfl, rfl, rfl⟩
  | tcpListen k _ answer =>
    cases answer with
    | Err _ => obtain ⟨-, -, rfl⟩ := tells; exact ⟨.rfl, rfl, rfl⟩
    | Ok _ =>
      obtain ⟨-, _, _, -, -, rfl, -⟩ := tells
      have ne : h ≠ k := fun is => no (congrArg some is.symm)
      simp [Program.opened, put, ne]
  | tcpRelease k answer | tcpRemove k answer =>
    cases answer with
    | Err _ => obtain ⟨-, -, rfl⟩ := tells; exact ⟨.rfl, rfl, rfl⟩
    | Ok _ =>
      have ne : h ≠ k := fun is => no (congrArg some is.symm)
      first | obtain ⟨-, rfl, -⟩ := tells | obtain ⟨-, -, rfl⟩ := tells
      simp [Program.withoutTcp, put, ne]
  | _ => cases one

/-- One row is of one socket. -/
private theorem row_of_inj {table : p.TcpTable} {h k : sockets.TcpHandle} {slot : Usize}
    (one : sockets.tcp.TcpSockets.row_of p.tcp table h = ok (.Ok slot))
    (two : sockets.tcp.TcpSockets.row_of p.tcp table k = ok (.Ok slot)) : h = k := by
  obtain ⟨_, _, read, at_, here, tag⟩ := tcpSockets_row_of_ok_iff.mp one
  obtain ⟨_, _, read', at', here', tag'⟩ := tcpSockets_row_of_ok_iff.mp two
  cases Library.ok_inj (read.symm.trans read')
  cases here.symm.trans here'
  have row : h.row = k.row := UScalar.eq_of_val_eq (by rw [← handleRow_val, ← handleRow_val, ← at_, at'])
  cases h; cases k; simp_all

/-- The row of a socket that the program has. -/
private theorem StandsWith.held_row {o : Offsets} {state : p.State} {m : PublicModel p} {h : sockets.TcpHandle}
    (stands : StandsWith o s n state m g r) (has : h ∈ g.tcps) : ∃ slot,
      sockets.tcp.TcpSockets.row_of p.tcp state.sockets.tcp h = ok (.Ok slot) ∧ TcpEntryInUse p.tcp state.sockets.tcp slot ∧
      ∀ nm, g.nm h = some nm → nm.row = slot := by
  obtain ⟨_, minted, -⟩ := (stands.program.tcps h).mp has
  obtain ⟨slot, _, selected⟩ := (tcpEntryAt_or_refused p.storage.tcpEntries state.sockets.tcp h).resolve_left
    fun refused => stands.program.tcp_not_refused has refused
  obtain ⟨_, e, read, here, -, inUse, named⟩ := stands.program.tcp_row minted selected.selected
  refine ⟨slot, selected.selected, fun _ again => ?_, fun nm is => ?_⟩
  · cases Library.ok_inj (read.symm.trans again)
    exact ⟨e, here, by rw [inUse]; nofun⟩
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp (named.symm.trans is)
    rfl

/-- A socket is given up without a SET. -/
theorem ListenerTells.gone_unset (tells : ListenerTells s r more later part g told) {h : sockets.TcpHandle}
    (gone : part.call = .tcpRelease h (.Ok ()) ∨ part.call = .tcpRemove h (.Ok ())) (nm) :
    NoSetOn nm (userCalls later.tcpEvents) := by
  obtain ⟨asked, events, sets⟩ := tells.events
  rw [events]
  refine noSetOn_hostCalls fun c here _ setting data set => ?_
  obtain ⟨_, -, on, -⟩ := sets c here _ setting data set
  rcases gone with is | is <;> rw [is] at on <;> cases on

/-- **One call on a socket** leaves the others. -/
theorem ListenerAlong.onward {D : Type} {driver : device.Device D} {device left : D}
    (along : ListenerAlong s n i began r step a g more)
    (call : PublicCall (p.on driver) ⟨i, device, a⟩ ⟨i, left, b⟩) (one : ofListener (shownBy call) = true)
    (shown : StepOf call part) (tells : ListenerTells s r more later part g told) :
    ListenerOnward s (r.and more) (socketOf part.call = some ·) (fun _ => False) a b g told later := by
  obtain ⟨_, _, stood⟩ := along.stands
  have stands := (stood.on driver device).with_
  have sized := stands.table.seated.sized
  rw [← shown.said] at one
  have step := listenerCall_step (call := call) (shown.said ▸ one)
  obtain ⟨asked, events, sets⟩ := tells.events
  have left {h} (has : h ∈ g.tcps) (no : socketOf part.call ≠ some h) := tells.tells.leaves tells.one has no
  have same {h} (has : h ∈ g.tcps) (no : socketOf part.call ≠ some h) : ∃ slot,
      sockets.tcp.TcpSockets.row_of p.tcp a.tcp h = ok (.Ok slot) ∧ TcpRowSame p.tcp slot a.tcp b.tcp ∧
        ∀ nm, g.nm h = some nm → nm.row = slot := by
    obtain ⟨slot, row, used, named⟩ := stands.held_row has
    refine ⟨slot, row, listenerCall_same (shown.said ▸ one) sized used fun k at_ is there same => no ?_, named⟩
    rw [shown.said, is, row_of_inj row (same ▸ there)]
  exact {
    events := ⟨asked, events⟩
    kept := fun nm named => by
      rcases step with is | step
      · rw [show b = a from is]; exact .refl _
      · obtain ⟨_, grew⟩ := step.grew (mtu := s.mtu)
        exact grew.nameKept (tcpRel_of_reached stands.reached stands.records stands.holds) named
    owed := by
      rcases step with is | step
      · rw [show b = a from is]
      · exact (step.owed_grows p.storage.tcpLayer p.storage.tcpMemory p.storage.tcpEntries sized).owed
    memory := fun atOpen e here slot => Option.eq_none_iff_forall_ne_some.mpr fun _ fitted =>
      Bool.false_ne_true (atOpen.symm.trans (tells.memory e here slot _ fitted).1)
    others := fun h has no => by
      obtain ⟨slot, row, same, named⟩ := same has no
      refine ⟨(TcpSocketSame.of_row p.storage.tcpLayer sized row same).toTcpSocketStill, (left has no).1, (left has no).2.1,
        fun nm is => named nm is ▸ same.row, fun nm is => ?_⟩
      rw [events]
      refine noSetOn_hostCalls fun c here _ setting data set same => ?_
      obtain ⟨k, held, on, at_⟩ := sets c here _ setting data set
      have on := socketOf_of_setsOn on
      have table := stands.program.tcpTable
      refine table.rows_apart held has (fun is => no (is ▸ on)) (UScalar.eq_of_val_eq ?_)
      rw [← handleRow_val, ← handleRow_val, ← at_, same, (table.name_row is).2]
    lists := fun h has no _ =>
      have ⟨_, row, same, _⟩ := same has no
      ⟨(left has no).2.2, (TcpSocketSame.of_row (udp := p.udp) p.storage.tcpLayer sized row same).next_of⟩ }

/-- A write of which socket comes after `h` leaves all connections. -/
theorem ListenerAlong.onward_linked (along : ListenerAlong s n i began r step a g more) {h : sockets.TcpHandle}
    {next : Option sockets.TcpHandle} {table : p.TcpTable}
    (ran : sockets.tcp_calls.TcpSockets.set_next p.tcp a.tcp h next = ok table) :
    ListenerOnward s (r.and more) (fun _ => False) (· = h) a { a with tcp := table } g
      { g with follows := put g.follows h next } {} := by
  obtain ⟨_, _, stood⟩ := along.stands
  have stands := stood.with_
  have host : table.host = a.tcp.host := by rw [set_next_only ran]
  exact {
    events := ⟨[], rfl⟩
    kept := fun _ _ => by rw [host]; exact .refl _
    owed := by rw [host]
    memory := fun _ _ none_ => nomatch none_
    others := fun h has _ =>
      have ⟨_, row, _, _⟩ := stands.held_row has
      ⟨tcpSockets_set_next_still p.storage.tcpLayer p.storage.tcpEntries stands.table.seated.sized row ran, .rfl, rfl,
        fun _ _ => .of_row p.storage.tcpLayer (fun counted => ⟨_, host ▸ counted⟩) (by rw [host]),
        fun _ _ _ none_ => nomatch none_⟩
    lists := fun k has _ ne => by
      obtain ⟨_, row, _, _⟩ := stands.held_row has
      exact ⟨by simp [put, ne], (tcpSockets_set_next_others (udp := p.udp) p.storage.tcpLayer p.storage.tcpMemory
        p.storage.tcpEntries stands.table.seated.sized row
        (fun _ there same => ne (row_of_inj row (same ▸ there))) ran).next_of⟩ }

/-- **What a part told, it told at any later point** that is not on its socket. A socket given up is on none later. After a
socket that could not be added no place is made (`places`), and one that can't listen was CLOSED (`refused`,
`ListenerAlong.closed_refused`). -/
theorem ListenerAlong.told_later (after : ListenerAlong s n i began r step a told (more.and later))
    (tells : ListenerTells s r more later part g told)
    (onward : ListenerOnward s (r.and (more.and later)) on linked a b told last rest)
    (end_ : ListenerAlong s n i began r step b last ((more.and later).and rest))
    (apart : ∀ h, socketOf part.call = some h → h ∈ told.tcps → ¬ on h)
    (places : ∀ buffers e, part.call = .tcpAdd buffers (.Err e) →
      tcpPlacesNow s (r.and ((more.and later).and rest)) = tcpPlacesNow s (r.and (more.and later)))
    (refused : ∀ h at_, part.call = .tcpListen h at_ (.Err .InvalidState) → ClosedRefused s (r.and (more.and later)) g h) :
    TellsTcp codeOffsets s (r.and ((more.and later).and rest)) part (userCalls later.tcpEvents) g told part.call := by
  obtain ⟨_, _, stood⟩ := after.stands
  obtain ⟨_, _, stood'⟩ := end_.stands
  have stands := stood.with_
  have last_ := stood'.with_
  obtain ⟨_, events⟩ := onward.events
  obtain ⟨one, tells, -⟩ := tells
  have left {h} (is : socketOf part.call = some h) (has : h ∈ told.tcps) := onward.others h has (apart h is has)
  rw [← Records.and_and] at last_ places ⊢
  generalize part.call = call at one tells left places refused ⊢
  cases call with
  | tcpAdd _ answer =>
    cases answer with
    | Ok h => exact tells.later_added fun atOpen e here => onward.memory atOpen e here _
    | Err e => exact tells.later_not_added (places _ _ rfl) onward.memory
  | tcpOptions h _ answer =>
    cases answer with
    | Err _ => exact tells
    | Ok _ =>
      have same : told = _ := tells.2.1
      have left := left rfl (by rw [same]; exact tells.1)
      have same : told.nm h = g.nm h := by rw [same]
      exact tells.later_options stands last_ same events onward.kept fun nm is =>
        ⟨(left.row nm (same.trans is)).sendKept stands.table.seated.sized, .inl (left.unset nm (same.trans is))⟩
  | tcpListen h _ answer =>
    cases answer with
    | Ok _ =>
      have left := left rfl (by obtain ⟨has, _, _, -, -, rfl, -⟩ := tells; exact has)
      exact tells.later_listens events left.unset
    | Err e =>
      have same : told = g := tells.2.2
      refine tells.later_not_listening stands last_ fun is => ⟨refused _ _ (by rw [is]), onward.owed, fun nm named => ?_⟩
      rw [← same] at named
      exact (left rfl (stands.program.tcpTable.name_row named).1).row nm named
  | tcpRelease _ answer =>
    cases answer with
    | Err _ => exact tells
    | Ok _ => exact tells.later_released stands last_ onward.kept
  | tcpRemove _ answer =>
    cases answer with
    | Err _ => exact tells
    | Ok _ => exact tells.later_removed stands last_ onward.kept
  | _ => cases one

end StackAccept
