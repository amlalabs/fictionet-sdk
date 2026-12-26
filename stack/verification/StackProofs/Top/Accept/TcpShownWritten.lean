import StackProofs.Effect.Sockets.TcpShown
import StackProofs.Top.Accept.ProgramOfTcpFrame
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollTcpDataLeft

/-! # `ProgramOf` over one count of shown octets

`peek_slice` writes in one entry how many octets it showed, when they are more than before. A ledger true of the table
before is true of the table after.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State}

/-- The count that the table reads at a place is the one of the entry there. -/
theorem TcpEntryAt.shown_at {row : U32} {e : sockets.TcpEntry} (at_ : TcpEntryAt before.sockets row e) {slot : Usize}
    (is : slot.val = row.val) :
    sockets.tcp_data.TcpSockets.shown_at p.tcp before.sockets.tcp slot = ok e.shown := by
  obtain ⟨_, read, here⟩ := at_
  rw [StackEffect.tcpSockets_shown_at_eq read, slice_getElem?_eq_val, is, here]
  rfl

/-- The rows of the new table are the rows of the old one, the one at the slot with the new count of shown octets. -/
theorem tcpEntryAt_shown {next : p.TcpTable} {slot count : Usize}
    (written : StackEffect.TcpShownWritten p.tcp slot count before.sockets.tcp next) (row : U32) (e' : sockets.TcpEntry) :
    TcpEntryAt (before.withTcp next).sockets row e' ↔ ∃ e, TcpEntryAt before.sockets row e ∧
      e' = { e with shown := if slot.val = row.val then count else e.shown } := by
  obtain ⟨entries, back, lent, rfl⟩ := written
  obtain ⟨old, back', read, lent', stored⟩ := p.storage.tcpEntries before.sockets.tcp.entries
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (lent'.symm.trans lent))
  have wrote := stored (old.set_opt slot (old[slot]?.map ({ · with shown := count }))) (by simp [Slice.length])
  have at_ : (old.set_opt slot (old[slot]?.map ({ · with shown := count }))).val[row.val]? =
      old.val[row.val]?.map fun e => { e with shown := if slot.val = row.val then count else e.shown } := by
    rw [Slice.set_opt_val_eq, slice_getElem?_eq_val]
    by_cases same : slot.val = row.val
    · cases here : old.val[slot.val]? with
      | none => simp [list_set_opt_none, ← same, here]
      | some e =>
        obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp here
        simp [list_set_opt_some, ← same, bound]
    · cases old.val[slot.val]? <;> simp [list_set_opt_none, list_set_opt_some, same]
  constructor
  · rintro ⟨es, read', here⟩
    obtain rfl := Library.ok_inj (wrote.symm.trans read')
    rw [at_] at here
    obtain ⟨e, was, is⟩ := Option.map_eq_some_iff.mp here
    exact ⟨e, ⟨old, read, was⟩, is.symm⟩
  · rintro ⟨e, ⟨es, read', here⟩, rfl⟩
    obtain rfl := Library.ok_inj (read.symm.trans read')
    exact ⟨_, wrote, by rw [at_, here, Option.map_some]⟩

/-- A ledger with no settled poll on record that is true of a table is true of it with one greater count of shown octets
written. -/
theorem ProgramOf.tcp_shown {o : Offsets} {s : Settings} {g : Program} {r : Records} {next : p.TcpTable} {slot : Usize}
    (program : ProgramOf o s before g r) (less : StackEffect.TcpShownLess p.tcp slot 0 before.sockets.tcp next)
    (settled : g.settledAt = none) : ProgramOf o s (before.withTcp next) g r := by
  have places := program.tcpPlaces
  obtain ⟨⟨rows, counted, count⟩, ⟨_, read, length⟩, small⟩ := id places
  obtain ⟨es', read', length', -⟩ := tcp_shown_left p.storage.tcpEntries less read
  have frame := less.moved.frame
  obtain rfl | ⟨shown, marked, showed, le, written⟩ := less
  · exact program
  have epoch : next.epoch = before.sockets.tcp.epoch := congrArg (·.epoch) frame
  have clock : next.now = before.sockets.tcp.now := congrArg (·.now) frame
  have host : next.host = before.sockets.tcp.host := congrArg (·.host) frame
  refine program.frame_tcp rfl ⟨fun row e' at' => ?_, fun row e at_ =>
      ⟨_, (tcpEntryAt_shown written row _).mpr ⟨e, at_, rfl⟩, rfl, rfl, rfl⟩⟩ (.of_rows (congrArg (·.rows) host))
    ⟨⟨rows, (tcpSockets_rows_of_host host).trans counted, count⟩, ⟨es', read', length'.trans length⟩, small⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ program.limit program.anyIp
    program.now program.addrs program.given (program.tcpNow.trans (congrArg (·.val) clock.symm))
    (by intro polled last; rw [settled] at last; cases last)
  · obtain ⟨e, at_, rfl⟩ := (tcpEntryAt_shown written row e').mp at'
    refine ⟨e, at_, rfl, rfl, rfl, ?_⟩
    dsimp only
    split
    next same =>
      obtain rfl := Library.ok_inj (showed.symm.trans (at_.shown_at same))
      exact le
    · exact le_rfl
  · rintro h e' ⟨minted, at', tag⟩
    obtain ⟨e, at_, rfl⟩ := (tcpEntryAt_shown written _ e').mp at'
    have was := program.tcp h e ⟨minted, at_, tag⟩
    exact ⟨was.named, was.nm, was.listens, was.icmp, was.abandoned, was.options, was.room.trans
      (by show _ = if e.room_epoch = next.epoch then _ else _; rw [epoch]),
      fun some_ => (was.dated some_).trans_eq (congrArg (·.val) epoch.symm)⟩

#print axioms ProgramOf.tcp_shown

end StackAccept
