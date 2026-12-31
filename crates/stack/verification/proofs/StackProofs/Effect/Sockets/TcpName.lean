import FictionetStack.Groups.sockets_tcp_TcpSockets_name
import StackProofs.Lemmas.SliceWritten
import StackProofs.Top.Glue.PollPublicUdpLifecycleReuse
import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage
import StorageLaws

/-! # `TcpSockets.name`, the one place proofs read it

It writes the entry of a new socket, and answers its handle. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackGlue.Poll

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "Table" => sockets.tcp.TcpSockets TM TE B G C O

/-- The entry of a row just taken: a new socket's, under its generation and its handle's tag. -/
def newTcpEntry (generation : U32) (tag : U64) : sockets.TcpEntry :=
  { sockets.TcpEntry.EMPTY with tag, generation, state := .Named }

/-- A new socket has the settings every socket starts with. -/
theorem newTcpEntry_settings (generation : U32) (tag : U64) :
    (newTcpEntry generation tag).settings = sockets.tcp.Settings.NEW := by
  simp [newTcpEntry, sockets.TcpEntry.EMPTY]

/-- No OPEN has named the row of a new socket. -/
theorem newTcpEntry_opened (generation : U32) (tag : U64) : (newTcpEntry generation tag).opened = none := by
  simp [newTcpEntry, sockets.TcpEntry.EMPTY]

/-- `name` of the row at `at_`, whose entry was among `entries`. -/
inductive TcpRowNamed (tcp : sockets.TcpMemory TM TE B G C O) (before : Table) (entries : Slice sockets.TcpEntry)
    (at_ : Usize) : core.result.Result sockets.TcpHandle sockets.Full → Table → Prop
  /-- The row has an entry, and a handle can name it. -/
  | named {h old generation last final count} (row : at_ = UScalar.cast .Usize h.row)
      (tag : h.tag ≠ 0#u64) (tagged : sockets.tag_of before.set generation = ok h.tag)
      (was : entries[at_]? = some old) (grown : generation.val = old.generation.val + 1)
      (left : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref last = ok final)
      (now : final.val = entries.val.set at_.val (newTcpEntry generation h.tag))
      (more : count.val = before.count.val + 1) :
      TcpRowNamed tcp before entries at_ (.Ok h) { before with entries := last, count }
  /-- It has none, or none can: the entries are as they were. -/
  | unnamed {last} (none_ : entries[at_]? = none ∨ sockets.row_u32 at_ = ok none)
      (left : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref last = ok entries) :
      TcpRowNamed tcp before entries at_ (.Err ()) { before with entries := last }

theorem tcpSockets_name_ran (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) {before after : Table} {at_ : Usize} {answer}
    (ran : sockets.tcp.TcpSockets.name tcp before at_ = ok (answer, after)) :
    ∃ entries, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.entries = ok entries ∧
      TcpRowNamed tcp before entries at_ answer after := by
  unfold sockets.tcp.TcpSockets.name at ran
  obtain ⟨entries, back, read, lent, view⟩ := entriesLaw before.entries
  refine ⟨entries, read, ?_⟩
  simp only [lent, core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair] at ran
  obtain ⟨row, width, ran⟩ := Library.bind_ok_inv ran
  have left := (view (entries.set_opt at_ entries[at_]?) (by simp [Slice.length])).trans
    (congrArg ok (slice_set_opt_same entries at_))
  cases was : entries[at_]? with
  | none =>
    simp only [was] at ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .unnamed (.inl was) (was ▸ left)
  | some old =>
    simp only [was] at ran
    cases row with
    | none =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact .unnamed (.inr width) (was ▸ left)
    | some row =>
      obtain ⟨generation, grown, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨tag, tagged, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨count, more, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      have sum := Library.add_val grown
      exact .named (row_u32_cast_back width) (tag_of_ne_zero tagged fun zero => by
          rw [zero] at sum
          exact absurd sum (Nat.succ_ne_zero _).symm) tagged was sum (view _ (by simp [Slice.length]))
        (by rw [Slice.set_opt_val_eq, list_set_opt_some]; rfl) (Library.add_val more)

end StackEffect
