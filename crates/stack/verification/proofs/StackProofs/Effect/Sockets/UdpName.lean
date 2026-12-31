import FictionetStack.Groups.sockets_udp_UdpSockets_name
import StackProofs.Lemmas.SliceWritten
import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage
import StackProofs.Top.Glue.PollPublicUdpLifecycleReuse
import StorageLaws

/-! # `UdpSockets.name`, the one place proofs read it

It writes the entry of a new socket, and answers its handle. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackGlue.Poll

set_option autoImplicit false

namespace StackEffect

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Table" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The entry of a row just taken: a new socket's, under its generation and its handle's tag. -/
def newUdpEntry (generation : U32) (tag : U64) : sockets.UdpEntry :=
  { sockets.UdpEntry.EMPTY with tag, generation, state := .Named }

/-- `name` of the row at `at_`, whose entry was among `entries`. -/
inductive UdpRowNamed (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : Table) (entries : Slice sockets.UdpEntry)
    (at_ : Usize) : core.result.Result sockets.UdpHandle sockets.Full → Table → Prop
  /-- The row has an entry, and a handle can name it. -/
  | named {h old generation last count} (row : at_ = UScalar.cast .Usize h.row)
      (tag : h.tag ≠ 0#u64) (tagged : sockets.tag_of before.set generation = ok h.tag)
      (was : entries[at_]? = some old) (grown : generation.val = old.generation.val + 1)
      (left : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref last =
        ok (entries.set_opt at_ (some (newUdpEntry generation h.tag))))
      (more : count.val = before.count.val + 1) :
      UdpRowNamed udp before entries at_ (.Ok h) { before with entries := last, count }
  /-- It has none, or none can: the entries are as they were. -/
  | unnamed {last} (none_ : entries[at_]? = none ∨ sockets.row_u32 at_ = ok none)
      (left : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref last = ok entries) :
      UdpRowNamed udp before entries at_ (.Err ()) { before with entries := last }

theorem udpSockets_name_ran (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) {before after : Table} {at_ : Usize} {answer}
    (ran : sockets.udp.UdpSockets.name udp before at_ = ok (answer, after)) :
    ∃ entries, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries ∧
      UdpRowNamed udp before entries at_ answer after := by
  unfold sockets.udp.UdpSockets.name at ran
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
        (Library.add_val more)

end StackEffect
