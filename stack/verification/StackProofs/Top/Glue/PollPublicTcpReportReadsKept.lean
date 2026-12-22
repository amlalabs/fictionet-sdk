import StackProofs.Top.Glue.PollPublicTcpReportReadsAgain
import FictionetStack.Groups.sockets_tcp_icmp_message
import FictionetStack.Groups.sockets_tcp_TcpSockets_keep_report

/-! # A report that arrives between two reads

`TcpSockets.keep_report` is the native write behind both reads. It writes only
the entry whose `opened` is the connection the report names. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage
open fictionet_interface_streams.tcp (TcpName TcpReport)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The entry after native TCP kept `report` for the connection `connection`. An
ICMP message replaces the one before it. Octets abandoned add to the count, up
to the largest `U64`. -/
def tcpEntryKept (entry : sockets.TcpEntry) (connection : U64) (report : TcpReport) : sockets.TcpEntry :=
  if entry.opened = some connection then
    match report with
    | .Icmp _ kind code => { entry with icmp := some ⟨kind, code, Array.repeat 4#usize 0#u8⟩ }
    | .Abandoned octets => { entry with abandoned := core.num.U64.saturating_add entry.abandoned octets }
    | _ => entry
  else entry

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst

/-- A handle selects one row and one entry. -/
theorem TcpEntryAt.unique {table : TcpSocks} {handle : sockets.TcpHandle} {slot slot' : Usize}
    {entry entry' : sockets.TcpEntry} (one : TcpEntryAt tcp table handle slot entry)
    (two : TcpEntryAt tcp table handle slot' entry') : slot = slot' ∧ entry = entry' := by
  obtain rfl := UScalar.eq_of_val_eq (one.row.trans two.row.symm)
  obtain ⟨_, read, at_⟩ := one.read
  obtain ⟨_, read', at'⟩ := two.read
  obtain rfl := Library.ok_inj (read.symm.trans read')
  exact ⟨rfl, Option.some.inj (at_.symm.trans at')⟩

/-- What native `keep_report` writes on the row a handle selects. -/
theorem tcpSockets_keep_report_at (law : SliceLawful EntriesRef EntriesMut) {table kept : TcpSocks}
    {handle : sockets.TcpHandle} {entry : sockets.TcpEntry} {socketName : TcpName} {report : TcpReport}
    (selected : TcpEntryAt tcp table handle socketName.row entry)
    (ran : sockets.tcp.TcpSockets.keep_report tcp table socketName report = ok kept) :
    TcpEntryWritten tcp table kept socketName.row entry (tcpEntryKept entry socketName.generation report) := by
  obtain ⟨entries, back, write, read, _⟩ := tcpEntry_write law selected entry
  have wrote : ∀ next, kept = { table with entries := back (entries.set_opt socketName.row (some next)) } →
      TcpEntryWritten tcp table kept socketName.row entry next := by
    rintro next rfl
    obtain ⟨_, _, write', _, written⟩ := tcpEntry_write law selected next
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (write.symm.trans write')
    exact written
  apply wrote
  unfold sockets.tcp.TcpSockets.keep_report at ran
  simp only [write, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut, read] at ran
  unfold tcpEntryKept
  cases opened : entry.opened with
  | none =>
    simp only [opened, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at ran
    simpa using (Library.ok_inj ran).symm
  | some generation =>
    by_cases same : generation = socketName.generation
    · simp only [opened, same, ↓reduceIte, Std.bind_ok] at ran
      cases report <;> simp only [sockets.tcp.icmp_message, lift, Std.bind_ok] at ran <;>
        simpa [same] using (Library.ok_inj ran).symm
    · simp only [opened, same, ↓reduceIte, Std.bind_ok, Bool.false_eq_true] at ran
      simpa [same] using (Library.ok_inj ran).symm

/-- A message kept after a read is the next read's answer. The first answer does
not matter, so a repeat finds nothing only when no report came between. -/
theorem TcpIcmpErrorRead.then_kept (law : SliceLawful EntriesRef EntriesMut) {before after kept : TcpSocks}
    {handle : sockets.TcpHandle} {answer} {slot : Usize} {entry : sockets.TcpEntry}
    {connection : U64} {hard : Bool} {kind code : U8}
    (read : TcpIcmpErrorRead tcp before handle answer after)
    (selected : TcpEntryAt tcp before handle slot entry) (opened : entry.opened = some connection)
    (ran : sockets.tcp.TcpSockets.keep_report tcp after ⟨slot, connection⟩ (.Icmp hard kind code) = ok kept) :
    ∃ last, sockets.tcp_calls.TcpSockets.take_icmp_error tcp kept handle =
      ok (.Ok (some ⟨kind, code, Array.repeat 4#usize 0#u8⟩), last) := by
  have keep : ∀ {held : sockets.TcpEntry}, TcpEntryAt tcp after handle slot held → held.opened = some connection →
      ∃ last, sockets.tcp_calls.TcpSockets.take_icmp_error tcp kept handle =
        ok (.Ok (some ⟨kind, code, Array.repeat 4#usize 0#u8⟩), last) := by
    intro held at_ own
    have written := tcpSockets_keep_report_at law at_ ran
    simp only [tcpEntryKept, own, ↓reduceIte] at written
    obtain ⟨last, again, _⟩ := tcpSockets_take_icmp_error_at law (written.selects at_ rfl)
    exact ⟨last, again⟩
  cases read with
  | invalid refused => cases Library.ok_inj (refused.symm.trans selected.selected)
  | empty at_ _ written =>
    obtain ⟨rfl, rfl⟩ := at_.unique selected
    exact keep (written.selects at_ rfl) opened
  | report at_ _ written =>
    obtain ⟨rfl, rfl⟩ := at_.unique selected
    exact keep (written.selects at_ rfl) opened

/-- Octets abandoned after a read are the next read's answer, and only those: the
read before took what there was. -/
theorem TcpAbandonedRead.then_kept (law : SliceLawful EntriesRef EntriesMut) {before after kept : TcpSocks}
    {handle : sockets.TcpHandle} {answer} {slot : Usize} {entry : sockets.TcpEntry}
    {connection octets : U64}
    (read : TcpAbandonedRead tcp before handle answer after)
    (selected : TcpEntryAt tcp before handle slot entry) (opened : entry.opened = some connection)
    (ran : sockets.tcp.TcpSockets.keep_report tcp after ⟨slot, connection⟩ (.Abandoned octets) = ok kept) :
    ∃ last, sockets.tcp_calls.TcpSockets.take_abandoned tcp kept handle = ok (.Ok octets, last) := by
  have keep : ∀ {held : sockets.TcpEntry}, TcpEntryAt tcp after handle slot held → held.opened = some connection →
      held.abandoned = 0#u64 →
      ∃ last, sockets.tcp_calls.TcpSockets.take_abandoned tcp kept handle = ok (.Ok octets, last) := by
    intro held at_ own zero
    have written := tcpSockets_keep_report_at law at_ ran
    simp only [tcpEntryKept, own, ↓reduceIte] at written
    obtain ⟨last, again, _⟩ := tcpSockets_take_abandoned_at law (written.selects at_ rfl)
    have sum : core.num.U64.saturating_add held.abandoned octets = octets := by
      rw [zero]
      apply UScalar.eq_of_val_eq
      rw [core.num.U64.saturating_add_val_eq]
      scalar_tac
    exact ⟨last, by rw [again, sum]⟩
  cases read with
  | invalid refused => cases Library.ok_inj (refused.symm.trans selected.selected)
  | zero at_ held written =>
    obtain ⟨rfl, rfl⟩ := at_.unique selected
    exact keep (written.selects at_ rfl) opened held
  | count at_ _ _ written =>
    obtain ⟨rfl, rfl⟩ := at_.unique selected
    exact keep (written.selects at_ rfl) opened rfl

/-- A report of another connection that had the row reaches neither read. -/
theorem tcpEntryKept_other_connection {entry : sockets.TcpEntry} {connection : U64} {report : TcpReport}
    (other : entry.opened ≠ some connection) : tcpEntryKept entry connection report = entry :=
  ite_eq_right other

end StackGlue.Poll
