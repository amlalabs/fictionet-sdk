import StackProofs.Top.Accept.TcpReportsWritten
import StackProofs.Top.Accept.TcpRowWritten
import StackProofs.Top.Glue.PollPublicListenerSteps
import StackProofs.Top.Glue.PollPublicTcpReportReadsAgain

/-! # Which socket of a listener comes next, in the table and in the ledger

`set_next` writes one field of the entry that the handle selects, and nothing where the handle is refused. The ledger
with the same written is true of the table after it (`ProgramOf.tcp_linked`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}
  {h : sockets.TcpHandle} {next : Option sockets.TcpHandle} {table : p.TcpTable}

/-- What `set_next` leaves of the table. -/
theorem tcpSockets_set_next_cases (ran : sockets.tcp_calls.TcpSockets.set_next p.tcp before.sockets.tcp h next = ok table) :
    (sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp h = ok (.Err ()) ∧ table = before.sockets.tcp) ∨
      ∃ slot entry, StackGlue.Poll.TcpEntryAt p.tcp before.sockets.tcp h slot entry ∧
        TcpEntryWritten p.tcp before.sockets.tcp table slot entry { entry with next } := by
  unfold sockets.tcp_calls.TcpSockets.set_next at ran
  rcases tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp h with refused | ⟨slot, entry, selected⟩
  · simp only [refused, Std.bind_ok] at ran
    exact .inl ⟨refused, (Library.ok_inj ran).symm⟩
  · obtain ⟨entries, back, lent, here, written⟩ := tcpEntry_write p.storage.tcpEntries selected { entry with next }
    simp only [selected.selected, lent, core.slice.Slice.get_mut, here, Std.bind_ok, uncurry_apply_pair] at ran
    exact .inr ⟨slot, entry, selected, Library.ok_inj ran ▸ written⟩

/-- The entry of a socket after the write is the one before it, with the ledger's `next` in it. -/
private theorem TcpNamed.unlinked {slot : Usize} {entry e : sockets.TcpEntry} {k : sockets.TcpHandle}
    (selected : StackGlue.Poll.TcpEntryAt p.tcp before.sockets.tcp h slot entry)
    (written : TcpEntryWritten p.tcp before.sockets.tcp table slot entry { entry with next })
    (named : TcpNamed (before.withTcp table).sockets k e) :
    ∃ was, TcpNamed before.sockets k was ∧ e = { was with next := put (fun _ => was.next) h next k } := by
  obtain ⟨old, new, read, read', -, now, others⟩ := written.other
  obtain ⟨minted, at_, tag⟩ := named
  rw [tcpEntryAt_iff read'] at at_
  have place : slot = UScalar.cast .Usize h.row := UScalar.eq_of_val_eq (selected.row.trans (handleRow_val _).symm)
  by_cases row : k.row = h.row
  · rw [row, ← place, now] at at_
    cases at_
    obtain rfl : k = h := by
      have := tag.symm.trans selected.tag
      cases k; cases h; simp_all
    exact ⟨entry, tcpNamed_of_selected minted selected, by simp [put]⟩
  · rw [others _ fun is => row (UScalar.eq_of_val_eq (by rw [← handleRow_val, is, selected.row]))] at at_
    exact ⟨e, ⟨minted, (tcpEntryAt_iff read).mpr at_, tag⟩, by
      simp [put, show k ≠ h from fun is => row (is ▸ rfl)]⟩

/-- The wake of the stack does not read the entries of TCP. -/
private theorem wake_selected_entries {entries} {wake : U64} :
    PublicWakeSelected p.tcp p.udp before.ifaceState
        { before.sockets with tcp := { before.sockets.tcp with entries } } wake ↔
      PublicWakeSelected p.tcp p.udp before.ifaceState before.sockets wake := by
  have same : sockets.upper.SocketSet.wake p.tcp p.udp
      { before.sockets with tcp := { before.sockets.tcp with entries } } =
        sockets.upper.SocketSet.wake p.tcp p.udp before.sockets := by
    simp only [sockets.upper.SocketSet.wake, sockets.tcp.TcpSockets.live, Std.bind_ok]
    split <;> simp only [Std.bind_assoc, Std.bind_ok, uncurry_apply_pair]
  constructor <;> rintro ⟨layers⟩ <;> exact ⟨by simpa only [same] using layers⟩

/-- **The ledger with the write is true of the table with it.** -/
theorem ProgramOf.tcp_linked (program : ProgramOf o s before g r)
    (ran : sockets.tcp_calls.TcpSockets.set_next p.tcp before.sockets.tcp h next = ok table) :
    ProgramOf o s (before.withTcp table) { g with follows := put g.follows h next } r := by
  rcases tcpSockets_set_next_cases ran with ⟨refused, rfl⟩ | ⟨slot, entry, selected, written⟩
  · have other (k e) (named : TcpNamed before.sockets k e) : k ≠ h := by
      rintro rfl
      exact program.tcp_not_refused ((program.tcps k).mpr ⟨e, named⟩) refused
    exact { program with
      tcp := fun k e named => { program.tcp k e named with
        follows := (program.tcp k e named).follows.trans (ite_eq_right (other k e named)).symm }
      udp := fun k e named => { program.udp k e named with }
      given := program.given.frame rfl rfl rfl }
  · have rows := sameTcpRows_of_written written rfl rfl rfl le_rfl
    have entries := fun k e => TcpNamed.unlinked (k := k) (e := e) selected written
    obtain ⟨last, rfl⟩ : ∃ last, table = { before.sockets.tcp with entries := last } := ⟨_, set_next_only ran⟩
    refine program.frame_tcp rfl rows (.refl _) { Program.SameButTcpSockets.refl g with } (fun k e named => ?_)
      program.limit program.anyIp program.now program.addrs (program.given.frame rfl rfl rfl) program.tcpNow
      fun polled last => (program.settled polled last).imp_right fun later wake selects =>
        later wake (wake_selected_entries.mp selects)
    obtain ⟨was, held, rfl⟩ := entries k e named
    have is := program.tcp k was held
    exact { is with follows := by simp only [put]; split <;> [rfl; exact is.follows] }

end StackAccept
