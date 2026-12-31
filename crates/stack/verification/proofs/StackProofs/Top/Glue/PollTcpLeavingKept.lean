import StackProofs.Effect.Sockets.FinishEgressPoll
import StackProofs.Top.Glue.PollClosingSweep
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPollWhole
import StackProofs.Top.Glue.PollTcpLeavingSwept
import StackProofs.Top.Glue.PollTcpSeated

/-! # What stands between two calls of the rows that sockets left

`TcpLeavingKept`: with the mark `touched` off no such row is over, and with the mark `pending` off there is none. A poll
keeps it (`TcpTablePolled.leaving_kept`): a phase that ends a connection marks the table touched, and the sweep that
takes the mark back settles the rows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpLayerTopInv (SlotSome TcpStorageLaws)

open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {one two : sockets.tcp.TcpSockets TM TE B G C O}
  {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

structure TcpLeavingKept (tcp : sockets.TcpMemory TM TE B G C O) (table : sockets.tcp.TcpSockets TM TE B G C O) :
    Prop where
  left : table.touched = false → TcpLeavingLeft tcp table
  gone : table.pending = false → ∀ i, sockets.tcp.TcpSockets.leaving tcp table i ≠ ok true

/-- Where no socket left a row. -/
theorem TcpLeavingKept.of_none (none_ : ∀ i, sockets.tcp.TcpSockets.leaving tcp one i ≠ ok true) :
    TcpLeavingKept tcp one :=
  ⟨fun _ i _ leaves => (none_ i leaves).elim, fun _ => none_⟩

/-- The frame: no socket leaves, no mark is taken back, and with `touched` off no row that leaves is ended. -/
theorem TcpLeavingKept.step (kept : TcpLeavingKept tcp one)
    (back : ∀ i, sockets.tcp.TcpSockets.leaving tcp two i = ok true →
      sockets.tcp.TcpSockets.leaving tcp one i = ok true)
    (pending : two.pending = false → one.pending = false) (touched : two.touched = false → one.touched = false)
    (over : two.touched = false → ∀ i row, sockets.tcp.TcpSockets.leaving tcp one i = ok true →
      SlotSome Mem two.host i row → TcpTop.RowOver row → ∃ old, SlotSome Mem one.host i old ∧ TcpTop.RowOver old) :
    TcpLeavingKept tcp two where
  left off i row leaves slot is := by
    obtain ⟨old, held, was⟩ := over off i row (back i leaves) slot is
    exact kept.left (touched off) i old (back i leaves) held was
  gone off i leaves := kept.gone (pending off) i (back i leaves)

/-- No entry leaves that the table was asked for. -/
theorem TcpSeated.none_leaving (seated : TcpSeated tcp one)
    (none_ : sockets.tcp.TcpSockets.any_leaving tcp one = ok false) (i : Usize) :
    sockets.tcp.TcpSockets.leaving tcp one i ≠ ok true := by
  intro leaves
  obtain ⟨es, e, read, here, left⟩ := leaving_entry.mp leaves
  obtain ⟨rows, count, asked⟩ := StackEffect.tcpSockets_any_leaving_iff.mp none_
  rw [StackEffect.tcpSockets_rows_eq] at count
  obtain ⟨_, _, counted, inside, _⟩ := seated.row es read i e here
  obtain rfl := Library.ok_inj (count.symm.trans counted)
  rcases asked with ⟨empty, _⟩ | ⟨_, again, all⟩
  · omega
  · obtain rfl := Library.ok_inj (read.symm.trans again)
    rw [slice_getElem?_eq_val] at here
    have member : e ∈ es.val.take rows.val :=
      List.mem_of_getElem? (i := i.val) (by rw [List.getElem?_take, ite_eq_left inside]; exact here)
    exact Bool.false_ne_true (all.trans (List.any_eq_true.mpr ⟨e, member, by rw [StackEffect.isLeaving, left]⟩))

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

/-- Entries that make none leave. -/
theorem leaving_of_entries (rel : TcpEntriesRel tcp (fun e e' => e'.state = .Leaving → e.state = .Leaving) one two)
    {i : Usize} (leaves : sockets.tcp.TcpSockets.leaving tcp two i = ok true) :
    sockets.tcp.TcpSockets.leaving tcp one i = ok true := by
  obtain ⟨es, _, read, _⟩ := tcpEntries one.entries
  obtain ⟨_, read', length, back⟩ := rel es read
  obtain ⟨_, e', again, here', left⟩ := leaving_entry.mp leaves
  obtain rfl := Library.ok_inj (read'.symm.trans again)
  obtain ⟨e, here⟩ : ∃ e, es[i]? = some e := by
    rw [slice_getElem?_eq_val] at here' ⊢
    exact ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp here').1 length)⟩
  exact leaving_entry.mpr ⟨es, e, read, here, back i e e' here here' left⟩

theorem leaving_of_meta (same : TcpEntriesMetaEq tcp one two) {i : Usize}
    (leaves : sockets.tcp.TcpSockets.leaving tcp two i = ok true) :
    sockets.tcp.TcpSockets.leaving tcp one i = ok true :=
  leaving_of_entries tcpEntries (fun es read =>
    have ⟨es', read', length, states⟩ := same es read
    ⟨es', read', length, fun i e e' here here' => ((states i e e' here here').1 ▸ ·)⟩) leaves

variable (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
include laws

theorem TcpSocketsPolled.leaving_kept {reads : U64} (moved : TcpSocketsPolled tcp reads one two)
    (kept : TcpLeavingKept tcp one) : TcpLeavingKept tcp two :=
  kept.step (fun _ => leaving_of_meta tcpEntries moved.entries) moved.pending (fun off => (moved.untouched laws off).1)
    fun off i row _ => (moved.untouched laws off).2 i row

/-- The sweep that ends a poll. -/
theorem finish_egress_poll_leaving (memory : TcpMemoryLaws tcp) {swept : Bool}
    (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp before = ok (swept, after))
    (seated : TcpSeated tcp after.tcp)
    (told : after.tcp.host.reports_owed = false → ∀ i row, SlotSome Mem after.tcp.host i row →
      row.reports.pending = false)
    (kept : TcpLeavingKept tcp before.tcp) : TcpLeavingKept tcp after.tcp := by
  have marks := finish_egress_poll_bookkeeping laws.rows sweep
  replace sweep := StackEffect.socketSet_finish_egress_poll_ran sweep
  obtain ⟨_, _, sweep, -, -, rfl⟩ := sweep
  unfold sockets.upper.SocketSet.finish_tcp_poll at sweep
  cases touched : before.tcp.touched with
  | false =>
    rw [touched, ite_eq_right Bool.false_ne_true] at sweep
    cases Library.ok_inj sweep
    exact kept
  | true =>
    rw [touched, ite_eq_left rfl] at sweep
    obtain ⟨⟨_, _, _⟩, ended, sweep⟩ := Library.bind_ok_inv sweep
    simp only [Std.uncurry_apply_pair] at sweep
    cases pending : before.tcp.pending with
    | false =>
      rw [pending, ite_eq_right Bool.false_ne_true] at sweep
      cases Library.ok_inj sweep
      exact .of_none fun i leaves => kept.gone pending i
        (leaving_of_meta tcpEntries (roomsEnded_metaEq tcpEntries (StackEffect.rooms_ended ended)) leaves)
    | true =>
      rw [pending, ite_eq_left rfl] at sweep
      obtain ⟨⟨_, _⟩, settle, sweep⟩ := Library.bind_ok_inv sweep
      cases Library.ok_inj sweep
      exact ⟨fun _ => settle_pending_left laws tcpEntries memory settle
          (told (tcp_settle_pending_reports laws.rows memory settle)),
        fun off => seated.none_leaving (marks.pendingWake touched pending off).1⟩

/-- A poll. -/
theorem TcpTablePolled.leaving_kept {reads : U64} (moved : TcpTablePolled tcp udp reads one after)
    (memory : TcpMemoryLaws tcp)
    (seated : TcpSeated tcp after.tcp)
    (told : after.tcp.host.reports_owed = false → ∀ i row, SlotSome Mem after.tcp.host i row →
      row.reports.pending = false)
    (kept : TcpLeavingKept tcp one) : TcpLeavingKept tcp after.tcp := by
  cases moved with
  | polled phases => exact phases.leaving_kept tcpEntries laws kept
  | swept phases sweep same_ =>
    rw [same_] at seated told ⊢
    exact finish_egress_poll_leaving tcpEntries laws memory sweep seated told (phases.leaving_kept tcpEntries laws kept)

#print axioms TcpTablePolled.leaving_kept

end StackGlue.Poll
