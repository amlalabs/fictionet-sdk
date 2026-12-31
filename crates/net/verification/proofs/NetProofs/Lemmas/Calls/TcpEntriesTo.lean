import NetProofs.Lemmas.Calls.Between
import NetProofs.Lemmas.SliceIndex
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Glue.PollTcpEntriesMetaEq
import StackProofs.Top.Glue.PollTcpNewEntry
import StackProofs.Top.Glue.PollTcpRowGiven
import StackProofs.Top.Glue.PollTcpTableGrown

/-! # The entries of the TCP sockets over a call that may add some

`EntriesTo one two rel`: each entry of `two` is in `rel` to the one it was in `one`, or to an empty one where the table
grew. `rel` is told the number of the row too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackEffect StackAccept NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {one two three : p.TcpTable} {first second all : Nat → sockets.TcpEntry → sockets.TcpEntry → Prop}

local notation "Entries" => p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref

/-- The entry has the state, tag and generation it had. -/
def EntryStays (old new : sockets.TcpEntry) : Prop :=
  new.state = old.state ∧ new.tag = old.tag ∧ new.generation = old.generation

/-- A free entry was given to a socket. -/
def EntryTaken (old new : sockets.TcpEntry) : Prop :=
  old.state = .Free ∧ new.state = .Named ∧ new.generation.val = old.generation.val + 1

theorem EntryStays.trans {old mid new : sockets.TcpEntry} (first : EntryStays old mid) (second : EntryStays mid new) :
    EntryStays old new :=
  ⟨second.1.trans first.1, second.2.1.trans first.2.1, second.2.2.trans first.2.2⟩

theorem EntryStays.taken {old mid new : sockets.TcpEntry} (first : EntryStays old mid) (second : EntryTaken mid new) :
    EntryTaken old new := ⟨first.1.symm.trans second.1, second.2.1, first.2.2 ▸ second.2.2⟩

theorem EntryTaken.stays {old mid new : sockets.TcpEntry} (first : EntryTaken old mid) (second : EntryStays mid new) :
    EntryTaken old new := ⟨first.1, second.1.trans first.2.1, second.2.2 ▸ first.2.2⟩

def EntriesTo (one two : p.TcpTable) (rel : Nat → sockets.TcpEntry → sockets.TcpEntry → Prop) : Prop :=
  ∃ was now, Entries one.entries = ok was ∧ Entries two.entries = ok now ∧ was.length ≤ now.length ∧
    (p.tcp.AT_OPEN = ok false → now.length = was.length) ∧
    ∀ (r : Nat) new, now.val[r]? = some new → rel r (was.val[r]?.getD .EMPTY) new

/-- `past`: an entry the second call found no place for. -/
theorem EntriesTo.trans (before : EntriesTo one two first) (after : EntriesTo two three second)
    (step : ∀ r old mid new, first r old mid → second r mid new → all r old new)
    (past : ∀ es r new, Entries two.entries = ok es → es.length ≤ r → second r .EMPTY new → all r .EMPTY new) :
    EntriesTo one three all := by
  obtain ⟨was, mid, read, readMid, grows, stays, each⟩ := before
  obtain ⟨_, now, again, readNow, grows', stays', each'⟩ := after
  cases Library.ok_inj (readMid.symm.trans again)
  refine ⟨was, now, read, readNow, grows.trans grows', fun keeps => (stays' keeps).trans (stays keeps), fun r new here => ?_⟩
  have last := each' r new here
  cases there : mid.val[r]? with
  | some e => exact step _ _ _ _ (each r e there) (by rwa [there] at last)
  | none =>
    have outside : mid.length ≤ r := List.getElem?_eq_none_iff.mp there
    rw [there] at last
    rw [List.getElem?_eq_none (grows.trans outside)]
    exact past mid r new readMid outside last

theorem EntriesTo.mono (moved : EntriesTo one two first) (rel : ∀ r old new, first r old new → all r old new) :
    EntriesTo one two all :=
  have ⟨was, now, read, readNow, grows, stays, each⟩ := moved
  ⟨was, now, read, readNow, grows, stays, fun r new here => rel r _ new (each r new here)⟩

/-- An entry in use of `one` is in use in `two`, where the call takes none away. -/
theorem EntriesTo.in_use (moved : EntriesTo one two first) (keeps : ∀ r old new, first r old new → old.state ≠ .Free → new.state ≠ .Free)
    {i : Usize} (used : TcpEntryInUse p.tcp one i) : TcpEntryInUse p.tcp two i := by
  obtain ⟨was, now, read, readNow, grows, -, each⟩ := moved
  intro es again
  cases Library.ok_inj (readNow.symm.trans again)
  obtain ⟨old, here, state⟩ := used was read
  rw [slice_getElem?_eq_val] at here ⊢
  have inside := (List.getElem?_eq_some_iff.mp here).1
  have there := List.getElem?_eq_getElem (inside.trans_le grows)
  have rel := each _ _ there
  rw [here] at rel
  exact ⟨_, there, keeps _ _ _ rel state⟩

/-- What the call did to the entry of a socket that the table after it has. -/
theorem EntriesTo.named (moved : EntriesTo one two first) {h : sockets.TcpHandle}
    (row : sockets.tcp.TcpSockets.row_of p.tcp two h = ok (.Ok (UScalar.cast .Usize h.row))) :
    ∃ was now new, Entries one.entries = ok was ∧ Entries two.entries = ok now ∧
      now[UScalar.cast .Usize h.row]? = some new ∧ first h.row.val (was.val[h.row.val]?.getD .EMPTY) new := by
  obtain ⟨was, now, read, readNow, -, -, each⟩ := moved
  obtain ⟨_, new, again, -, here, -⟩ := tcpSockets_row_of_ok_iff.mp row
  cases Library.ok_inj (readNow.symm.trans again)
  have rel := each _ new ((slice_getElem?_eq_val _ _).symm.trans here)
  rw [handleRow_val] at rel
  exact ⟨was, now, new, read, readNow, here, rel⟩

theorem EntriesTo.of_meta (same : TcpEntriesMetaEq p.tcp one two) : EntriesTo one two fun _ => EntryStays := by
  obtain ⟨was, _, read, -⟩ := p.storage.tcpEntries one.entries
  obtain ⟨now, readNow, length, each⟩ := same was read
  refine ⟨was, now, read, readNow, length.ge, fun _ => length, fun r new here => ?_⟩
  obtain ⟨i, rfl⟩ := index_of here
  rw [← slice_getElem?_eq_val] at here
  obtain ⟨old, there⟩ := beside length.symm here
  rw [(slice_getElem?_eq_val was i).symm.trans there]
  exact each i old new there here

theorem EntriesTo.refl (table : p.TcpTable) : EntriesTo table table fun _ => EntryStays := .of_meta (.refl _ _)

/-- After a call that leaves the entries, the entries are what they were before it. -/
theorem EntriesTo.stays (before : EntriesTo one two first) (after : TcpEntriesMetaEq p.tcp two three)
    (same : ∀ r old mid new, first r old mid → EntryStays mid new → first r old new) : EntriesTo one three first := by
  obtain ⟨was, mid, read, readMid, grows, stays, each⟩ := before
  obtain ⟨now, readNow, length, each'⟩ := after mid readMid
  refine ⟨was, now, read, readNow, grows.trans length.ge, fun keeps => length.trans (stays keeps), fun r new here => ?_⟩
  obtain ⟨i, rfl⟩ := index_of here
  rw [← slice_getElem?_eq_val] at here
  obtain ⟨e, there⟩ := beside length.symm here
  exact same _ _ _ _ (each _ e ((slice_getElem?_eq_val _ _).symm.trans there)) (each' i e new there here)

/-- An entry of a table that grew was there, or it is the new one at the end, which is empty. -/
theorem grown_entry {was now : List sockets.TcpEntry} {more : Bool} {r : Nat} {old : sockets.TcpEntry}
    (is : now = was ++ List.replicate more.toNat .EMPTY) (here : now[r]? = some old) :
    r ≤ was.length ∧ was[r]?.getD .EMPTY = old := by
  subst is
  rw [List.getElem?_append] at here
  split at here
  next inside => exact ⟨inside.le, by rw [here]; rfl⟩
  next outside =>
    have most := (List.getElem?_eq_some_iff.mp here).1
    rw [List.length_replicate] at most
    have := Bool.toNat_le more
    exact ⟨by omega, by rw [List.getElem?_eq_none (by omega)]; exact (List.eq_of_mem_replicate (List.mem_of_getElem? here)).symm⟩

section
variable {state : p.State} {m : PublicModel p} {next : p.Sockets} {buffers : TcpBuffers}

private theorem grown_to {more : Bool} (grown : TcpTableGrown p.tcp one two more) :
    EntriesTo one two fun _ => EntryStays := by
  obtain ⟨was, _, read, -⟩ := p.storage.tcpEntries one.entries
  obtain ⟨now, readNow, is⟩ := grown.storage.entries was read
  have length : now.length = was.length + more.toNat := by
    rw [Slice.length, is, List.length_append, List.length_replicate]
  refine ⟨was, now, read, readNow, by omega, fun keeps => ?_, fun r new here => ?_⟩
  · cases more with
    | false => exact length
    | true => cases Library.ok_inj (keeps.symm.trans (grown.gives rfl))
  · rw [(grown_entry is here).2]
    exact ⟨rfl, rfl, rfl⟩

theorem add_tcp_to {h : sockets.TcpHandle} (table : PublicTcpTableKept p state.sockets.tcp)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp state.sockets buffers = ok (.Ok h, next)) :
    EntriesTo state.sockets.tcp next.tcp fun r old new => if r = h.row.val then EntryTaken old new else EntryStays old new := by
  have sized := table.seated.sized
  obtain ⟨larger, _, looked, -, es, final, old, generation, taken⟩ :=
    add_tcp_taken p.storage.tcpLayer p.storage.tcpMemory p.storage.tcpEntries sized add
  obtain ⟨_, grown, -, -⟩ := looked.took p.storage.tcpLayer p.storage.tcpMemory sized
  refine (grown_to grown).trans (second := fun r old new => if r = h.row.val then EntryTaken old new else EntryStays old new)
    ⟨es, final, taken.read, taken.left, taken.length.ge, fun _ => taken.length, fun r new here => ?_⟩
    (fun r _ mid new stays => ?_) fun _ _ _ _ _ => id
  · obtain ⟨i, rfl⟩ := index_of here
    rw [← slice_getElem?_eq_val] at here ⊢
    split
    next at_ =>
      obtain rfl : i = UScalar.cast .Usize h.row := UScalar.eq_of_val_eq (at_.trans (handleRow_val _).symm)
      cases here.symm.trans taken.now
      rw [taken.was]
      exact ⟨taken.free, rfl, taken.grown⟩
    next other =>
      rw [taken.others i fun is => other ((congrArg _ is).trans (handleRow_val _))] at here
      rw [here]
      exact ⟨rfl, rfl, rfl⟩
  · split
    · exact stays.taken
    · exact stays.trans

theorem add_tcp_refused_to {e} (table : PublicTcpTableKept p state.sockets.tcp)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp state.sockets buffers = ok (.Err e, next)) :
    EntriesTo state.sockets.tcp next.tcp fun _ => EntryStays := by
  have sized := table.seated.sized
  obtain ⟨_, looked⟩ := add_tcp_refused p.storage.tcpLayer p.storage.tcpMemory p.storage.tcpEntries sized add
  obtain ⟨_, grown, given, -⟩ := looked.took p.storage.tcpLayer p.storage.tcpMemory sized
  obtain ⟨was, now, read, readNow, rest⟩ := grown_to grown
  exact ⟨was, now, read, given.entries ▸ readNow, rest⟩

/-- `add_tcp` queues no reset, and the host counts no name for it. -/
theorem Between.add_tcp_host (stands : Between state m) {answer}
    (add : sockets.SocketSet.add_tcp p.tcp p.udp state.sockets buffers = ok (answer, next)) :
    next.tcp.host.owed_len = state.sockets.tcp.host.owed_len ∧ next.tcp.host.generation = state.sockets.tcp.host.generation := by
  obtain ⟨_, _, _, _, grown, given, is, -⟩ := public_tcp_add_entries p.storage.tcpLayer p.storage.tcpMemory
    p.storage.tcpEntries stands.table.seated.sized add
  rw [is, given.only_rows (stands.reached.tcpLive.grown grown)
    (stands.table.toTcpRowsNumbered.grown p.storage.tcpLayer p.storage.tcpEntries grown), grown.fields]
  exact ⟨rfl, rfl⟩

end

end NetAccept
