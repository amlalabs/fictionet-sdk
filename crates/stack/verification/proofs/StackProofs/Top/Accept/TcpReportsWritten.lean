import StackProofs.Top.Accept.ProgramOfTcpFrame
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Glue.PollPublicTcpReportReadsState

/-! # `ProgramOf` over one TCP entry written with its reports changed

A call that writes one selected entry back with another ICMP message and another count of abandoned
octets, and nothing else of the table, keeps `ProgramOf` for the ledger with that message and that
count on the entry's handle.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}

/-- One entry written with its tag, state and generation kept, and no less shown, leaves every row so. -/
theorem sameTcpRows_of_written {next : p.TcpTable} {slot : Usize} {entry entry' : sockets.TcpEntry}
    (written : TcpEntryWritten p.tcp before.sockets.tcp next slot entry entry')
    (tag : entry'.tag = entry.tag) (state_ : entry'.state = entry.state)
    (generation : entry'.generation = entry.generation) (shown : entry.shown.val ≤ entry'.shown.val) :
    SameTcpRows before.sockets (before.withTcp next).sockets := by
  obtain ⟨old, new, ro, rn, at_, value⟩ := written.table
  have at' : old.val[slot.val]? = some entry := at_
  constructor
  · rintro row e' ⟨es, read, here⟩
    have read' : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref next.entries = ok es := read
    obtain rfl := Library.ok_inj (rn.symm.trans read')
    rw [value, List.getElem?_set] at here
    by_cases same : slot.val = row.val
    · rw [ite_eq_left same] at here
      split at here
      · cases here
        exact ⟨entry, ⟨old, ro, same ▸ at'⟩, tag, state_, generation, shown⟩
      · cases here
    · rw [ite_eq_right same] at here
      exact ⟨e', ⟨old, ro, here⟩, rfl, rfl, rfl, le_rfl⟩
  · rintro row e ⟨es, read, here⟩
    obtain rfl := Library.ok_inj (ro.symm.trans read)
    by_cases same : slot.val = row.val
    · rw [← same] at here
      cases Option.some.inj (at'.symm.trans here)
      refine ⟨entry', ⟨new, rn, ?_⟩, tag, state_, generation⟩
      rw [value, List.getElem?_set, ite_eq_left same, ite_eq_left (List.getElem?_eq_some_iff.mp at').1]
    · refine ⟨e, ⟨new, rn, ?_⟩, rfl, rfl, rfl⟩
      rw [value, List.getElem?_set, ite_eq_right same]
      exact here

/-- The entry of `handle` is written back with the message `icmp'` and the count `abandoned'`: the
ledger with them on `handle` is true of the new table. -/
theorem ProgramOf.tcp_reports {g'' : Program} (program : ProgramOf o s before g r) {handle : sockets.TcpHandle}
    (minted : handle.tag ≠ 0#u64) {slot : Usize} {entry : sockets.TcpEntry} {next : p.TcpTable}
    (selected : StackGlue.Poll.TcpEntryAt p.tcp before.sockets.tcp handle slot entry)
    {icmp' : Option fictionet_interface_datagrams.IcmpMessage} {abandoned' : U64} {count : Nat}
    (written : TcpEntryWritten p.tcp before.sockets.tcp next slot entry
      { entry with icmp := icmp', abandoned := abandoned' })
    (left : abandoned'.val = min count U64.max)
    (same : Program.SameSockets { g with icmp := put g.icmp handle icmp', abandoned := put g.abandoned handle count } g'')
    (limit : g''.limit = before.ifaceState.stack.link.receive_limit)
    (anyIp : g''.anyIp = before.ifaceState.stack.ip.host.config.any_ip)
    (now : ∃ clock, iface.InterfaceOf.impl.now p.link.mem p.ip.mem before.ifaceState = ok clock ∧ g''.now = clock.micros.val)
    (addrs : ∃ addressing, iface.InterfaceOf.addressing p.link.mem p.ip.mem before.ifaceState = ok addressing ∧
      g''.addrs = heldBy addressing)
    (given : GivenOf before.ifaceState g'')
    (tcpNow : g''.tcpNow = before.sockets.tcp.now.val)
    (settled : g''.settledAt = none) :
    ProgramOf o s (before.withTcp next) g'' r := by
  have epoch : next.epoch = before.sockets.tcp.epoch := congrArg (fun t => t.epoch) written.frame
  have clock : next.now = before.sockets.tcp.now := congrArg (fun t => t.now) written.frame
  refine program.frame_tcp rfl (sameTcpRows_of_written written rfl rfl rfl le_rfl)
    (.of_rows (congrArg (·.host.rows) written.frame))
    ⟨same.tcps, same.nm, same.shown, same.udps, same.port, same.bound, same.draft, same.drafted, same.next,
      same.udpOptions, same.leaving, same.tcpRows, same.udpRows, same.over, same.udpError, same.permitted, same.options⟩
    ?_ limit anyIp now addrs given (by rw [tcpNow]; exact congrArg (·.val) clock.symm)
    (by intro polled last; rw [settled] at last; cases last)
  rintro h e' ⟨minted', ⟨es, read, here⟩, tag'⟩
  obtain ⟨old, new, ro, rn, at_, value⟩ := written.table
  have at' : old.val[slot.val]? = some entry := at_
  have read' : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref next.entries = ok es := read
  obtain rfl := Library.ok_inj (rn.symm.trans read')
  rw [value, List.getElem?_set] at here
  by_cases row : slot.val = h.row.val
  · rw [ite_eq_left row] at here
    split at here
    · cases here
      have is : h = handle := by
        have t : h.tag = handle.tag := tag'.symm.trans selected.tag
        have w : h.row = handle.row := UScalar.eq_of_val_eq (row.symm.trans selected.row)
        cases h; cases handle; simp_all
      subst is
      have was := program.tcp h entry (tcpNamed_of_selected minted selected)
      exact
        { named := was.named
          nm := by rw [same.nm]; exact was.nm
          listens := by rw [same.listens]; exact was.listens
          icmp := by rw [same.icmp]; simp [put]
          abandoned := by rw [same.abandoned]; simpa [put] using left
          follows := by rw [same.follows]; exact was.follows
          options := by rw [same.options]; exact was.options
          room := by
            show (g''.room h).length = if entry.room_epoch = next.epoch then entry.room.val else 0
            rw [same.room, epoch]; exact was.room
          dated := fun some_ => (was.dated some_).trans_eq (congrArg (·.val) epoch.symm) }
    · cases here
  · rw [ite_eq_right row] at here
    have ne : h ≠ handle := by rintro rfl; exact row selected.row
    have was := program.tcp h e' ⟨minted', ⟨old, ro, here⟩, tag'⟩
    exact
      { named := was.named
        nm := by rw [same.nm]; exact was.nm
        listens := by rw [same.listens]; exact was.listens
        icmp := by rw [same.icmp]; simpa [put, ne] using was.icmp
        abandoned := by rw [same.abandoned]; simpa [put, ne] using was.abandoned
        follows := by rw [same.follows]; exact was.follows
        options := by rw [same.options]; exact was.options
        room := by
          show (g''.room h).length = if e'.room_epoch = next.epoch then e'.room.val else 0
          rw [same.room, epoch]; exact was.room
        dated := fun some_ => (was.dated some_).trans_eq (congrArg (·.val) epoch.symm) }

#print axioms ProgramOf.tcp_reports

end StackAccept
