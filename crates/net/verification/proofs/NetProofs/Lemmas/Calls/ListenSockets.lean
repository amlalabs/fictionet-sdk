import NetProofs.Lemmas.Calls.ListenFresh
import StackProofs.Top.Glue.PollPublicNetListenerCases
import StackProofs.Top.Glue.PollTcpNextWritten
import StackProofs.Top.Glue.PollTcpNoRoom

/-! # The sockets of a listener while `listen` takes them

`ListenSockets n dev asked back hs ss`: the sockets `hs` were taken since the network was `n`, they listen as `asked` says, each
names the next, and nothing else of `n` changed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackAccept (handleRow_val)
open StackGlue.Poll StackEffect NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n : NetOf p} {dev : p.D} {asked : sockets.listener.Listening} {back : Prop}
  {hs : List sockets.TcpHandle} {ss mid : p.Sockets} {h : sockets.TcpHandle}

/-- A free entry was given to a socket and is free again. -/
def EntryBack (old new : sockets.TcpEntry) : Prop :=
  old.state = .Free ∧ new.state = .Free ∧ new.generation.val = old.generation.val + 1

/-- An entry of `rows` was given to a socket, and any other is as it was or, where `back` allows it, was given and is free. -/
def EntryTook (back : Prop) (rows : List Nat) (r : Nat) (old new : sockets.TcpEntry) : Prop :=
  if r ∈ rows then EntryTaken old new else EntryStays old new ∨ back ∧ EntryBack old new

theorem EntryTook.stays {rows : List Nat} {r : Nat} {old mid new : sockets.TcpEntry} (took : EntryTook back rows r old mid)
    (stays : EntryStays mid new) : EntryTook back rows r old new := by
  unfold EntryTook at took ⊢
  split at took
  · rw [ite_eq_left ‹_›]; exact took.stays stays
  · rw [ite_eq_right ‹_›]
    exact took.imp (·.trans stays) (.imp_right fun back => ⟨back.1, stays.1.trans back.2.1, stays.2.2 ▸ back.2.2⟩)

theorem EntryTook.of_stays {rows : List Nat} {r : Nat} {old new : sockets.TcpEntry} (away : r ∉ rows)
    (stays : EntryStays old new) : EntryTook back rows r old new := (ite_eq_right away).mpr (.inl stays)

structure ListenSockets (n : NetOf p) (dev : p.D) (asked : sockets.listener.Listening) (back : Prop)
    (hs : List sockets.TcpHandle) (ss : p.Sockets) : Prop where
  stands : ∃ m, Between (stateOf (withSockets n ss) dev) m
  passed : Passed (TcpEntryInUse p.tcp n.sockets.tcp) n.sockets ss
  entries : EntriesTo n.sockets.tcp ss.tcp (EntryTook back (hs.map (·.row.val)))
  nodup : (hs.map (·.row.val)).Nodup
  listens : ∀ h ∈ hs, Listens n asked.«local» asked.buffers asked.options h ss
  next : ∀ i h, hs[i]? = some h → sockets.tcp_calls.TcpSockets.next_of p.tcp ss.tcp h = ok hs[i + 1]?

theorem ListenSockets.start {m : PublicModel p} (stands : Between (stateOf n dev) m) : ListenSockets n dev asked back [] n.sockets where
  stands := ⟨m, stands⟩
  passed := .refl _ _
  entries := (EntriesTo.refl _).mono fun _ _ _ => .of_stays List.not_mem_nil
  nodup := .nil
  listens := nofun
  next := nofun

theorem ListenSockets.used (held : ListenSockets n dev asked back hs ss) (mem : h ∈ hs) :
    TcpEntryInUse p.tcp ss.tcp (UScalar.cast .Usize h.row) := by
  obtain ⟨_, now, new, -, read, here, rel⟩ := held.entries.named (held.listens h mem).row
  intro es again
  cases Library.ok_inj (read.symm.trans again)
  rw [EntryTook, ite_eq_left (List.mem_map_of_mem mem)] at rel
  exact ⟨new, here, by rw [rel.2.1]; nofun⟩

/-- What was in use before is in use still. -/
theorem ListenSockets.still_used (held : ListenSockets n dev asked back hs ss) {i : Usize}
    (used : TcpEntryInUse p.tcp n.sockets.tcp i) : TcpEntryInUse p.tcp ss.tcp i :=
  held.entries.in_use (fun r old new rel inUse => by
    unfold EntryTook at rel
    split at rel
    · rw [rel.2.1]; nofun
    · exact rel.elim (fun stays => stays.1.symm ▸ inUse) fun gone => (inUse gone.2.1).elim) used

/-- The rows of the sockets were free in `n`, or `n` had no such row. -/
theorem ListenSockets.free (held : ListenSockets n dev asked back hs ss) (mem : h ∈ hs) : TcpRowOpen p.tcp n.sockets.tcp h := by
  obtain ⟨was, now, read, readNow, -, length, each⟩ := held.entries
  obtain ⟨new, here, -⟩ := held.used mem now readNow
  rw [slice_getElem?_eq_val] at here
  have rel := each _ new here
  rw [handleRow_val, EntryTook, ite_eq_left (List.mem_map_of_mem mem), ← handleRow_val] at rel
  refine ⟨was, read, ?_⟩
  rw [slice_getElem?_eq_val]
  cases there : was.val[(UScalar.cast .Usize h.row : Usize).val]? with
  | some e => exact .inl ⟨e, rfl, by rw [there] at rel; exact rel.1⟩
  | none =>
    have past := List.getElem?_eq_none_iff.mp there
    obtain ⟨_ | _, is⟩ := p.storage.tcpMemory.atOpen
    · exact absurd ((List.getElem?_eq_some_iff.mp here).1.trans_eq (length is)) (not_lt.mpr past)
    · exact .inr ⟨past, is⟩

/-- Two sockets of the listener stand on two rows. -/
theorem ListenSockets.apart (held : ListenSockets n dev asked back hs ss) {i j : Nat} {k : sockets.TcpHandle}
    (at_i : hs[i]? = some h) (at_j : hs[j]? = some k) (other : i ≠ j) :
    (UScalar.cast .Usize h.row : Usize) ≠ UScalar.cast .Usize k.row := fun same =>
  other <| (List.nodup_iff_getElem?_ne_getElem?.mp held.nodup |> fun apart => by
    by_contra not
    have rows : h.row.val = k.row.val := by simpa only [handleRow_val] using congrArg (·.val) same
    rcases Nat.lt_or_gt_of_ne not with less | less
    · exact apart _ _ less (by simpa using (List.getElem?_eq_some_iff.mp at_j).1) (by simp [at_i, at_j, rows])
    · exact apart _ _ less (by simpa using (List.getElem?_eq_some_iff.mp at_i).1) (by simp [at_i, at_j, rows]))

/-- No socket stands past the end of the table. -/
theorem ListenSockets.absent (held : ListenSockets n dev asked back hs ss) {es : Slice sockets.TcpEntry} {r : Nat}
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es) (outside : es.length ≤ r) :
    r ∉ hs.map (·.row.val) := fun there => by
  obtain ⟨_, mem, rfl⟩ := List.mem_map.mp there
  obtain ⟨_, here, -⟩ := held.used mem es read
  rw [slice_getElem?_eq_val, handleRow_val] at here
  exact absurd (List.getElem?_eq_some_iff.mp here).1 (not_lt.mpr outside)

/-- A call that takes no row and none of the sockets away. -/
theorem ListenSockets.pass (held : ListenSockets n dev asked back hs ss)
    (stands : ∃ m, Between (stateOf (withSockets n mid) dev) m) (passed : Passed (TcpEntryInUse p.tcp ss.tcp) ss mid)
    (entries : EntriesTo ss.tcp mid.tcp fun _ => EntryStays)
    (same : ∀ k slot, sockets.tcp.TcpSockets.row_of p.tcp ss.tcp k = ok (.Ok slot) → TcpEntryInUse p.tcp ss.tcp slot →
      TcpSocketSame p.tcp p.udp k ss mid) : ListenSockets n dev asked back hs mid where
  stands
  passed := held.passed.trans (passed.mono fun _ => held.still_used)
  entries := held.entries.trans entries (fun _ _ _ _ took => took.stays) fun _ _ _ read outside =>
    .of_stays (held.absent read outside)
  nodup := held.nodup
  listens k mem := (held.listens k mem).still (same k _ (held.listens k mem).row (held.used mem)).toTcpSocketStill
  next i k here :=
    have mem := List.mem_of_getElem? here
    (same k _ (held.listens k mem).row (held.used mem)).next_of.trans (held.next i k here)

end NetAccept
