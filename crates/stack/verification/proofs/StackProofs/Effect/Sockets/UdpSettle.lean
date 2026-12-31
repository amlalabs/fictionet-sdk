import CoreProofs.Lemmas.Loop.For
import FictionetStack.Groups.sockets_udp_UdpSockets_free_if_settled
import FictionetStack.Groups.sockets_udp_UdpSockets_sweep_leaving_loop
import StackProofs.Acceptance.PublicProfile
import StackProofs.Lemmas.SliceWritten
import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage
import UdpLayer.Top.RefitRow

/-! # `UdpSockets.free_if_settled` and the sweep, the one place proofs read them

A closed socket whose last datagram has gone leaves its row, which is then free. Where a row takes its queues at an open,
it gives them back. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackGlue.Poll UdpLayerTop UdpLayerSim
open StackEffect.StorageSliceVec (UdpMemoryLaws UdpStorageLaws)
open fictionet_layer_udp.memory (QueueSizes)

set_option autoImplicit false

namespace StackEffect

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Table" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Layer" => Udp UM U P Rows Addr

/-- The row at `at_`, which is idle, was left: its queues are given back, or stay where rows keep them. -/
inductive UdpRowSettled (udp : sockets.UdpMemory UM UE U P Rows Addr) (at_ : Usize) (before after : Layer) : Prop
  | keeps (keeps : udp.AT_OPEN = ok false) (fields : after = { before with rows := after.rows })
      (count : (udpRowsOf udp).count after.rows = (udpRowsOf udp).count before.rows)
      (others : ∀ i, i ≠ at_ → (udpRowsOf udp).row after.rows i = (udpRowsOf udp).row before.rows i)
      (here : ∀ old, (udpRowsOf udp).row before.rows at_ = ok old →
        (udpRowsOf udp).row after.rows at_ = ok (old.map fun row => { row with waiting := 0#usize }))
  | gives {done} (gives : udp.AT_OPEN = ok true) (refit : TableRefit (udpMemOf udp) .NONE at_ done before after)
      (bound : done = false → ∀ old, (udpRowsOf udp).row before.rows at_ = ok (some old) →
        old.port ≠ 0#u16 ∨ old.tx.len ≠ 0#usize)

/-- `free_if_settled` at `at_`, where the table has the entries `entries`. -/
inductive UdpSettled (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : Table) (entries : Slice sockets.UdpEntry)
    (at_ : Usize) : Table → Prop
  /-- No socket is leaving there, or it has a datagram to send. -/
  | kept (why : (∀ e, entries[at_]? = some e → e.state ≠ .Leaving) ∨
      ∃ old, (udpRowsOf udp).row before.udp.rows at_ = ok (some old) ∧ old.tx.len ≠ 0#usize) :
      UdpSettled udp before entries at_ before
  | freed {entry host last} (was : entries[at_]? = some entry) (leaving : entry.state = .Leaving)
      (idle : ∀ old, (udpRowsOf udp).row before.udp.rows at_ = ok (some old) → old.tx.len = 0#usize)
      (settled : UdpRowSettled udp at_ before.udp host)
      (left : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref last =
        ok (entries.set_opt at_ (some { entry with state := .Free })))
      (writes : ∀ {α : Type} {part : Rows → α}, WritesKeep (udpRowsOf udp) part → part host.rows = part before.udp.rows) :
      UdpSettled udp before entries at_ { before with
        udp := host, entries := last, count := core.num.Usize.saturating_sub before.count 1#usize
        leaving := core.num.Usize.saturating_sub before.leaving 1#usize }

theorem udpSockets_is_leaving {table : Table} {at_ : Usize} {entries : Slice sockets.UdpEntry}
    (read : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok entries) :
    ∃ yes, sockets.udp.UdpSockets.is_leaving udp table at_ = ok yes ∧
      (yes = true ↔ ∃ e, entries[at_]? = some e ∧ e.state = .Leaving) := by
  unfold sockets.udp.UdpSockets.is_leaving
  simp only [read, core.slice.Slice.get, Std.bind_ok]
  cases entries[at_]? with
  | none => exact ⟨false, rfl, by simp⟩
  | some e => cases state : e.state <;> simp [state]

variable (layer : UdpStorageLaws (udpMemOf udp))
  (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
    udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (memory : UdpMemoryLaws udp)

include layer memory in
/-- The row's part of it. -/
private theorem row_settles {whether : Bool} (atOpen : udp.AT_OPEN = ok whether) (host : Layer) (at_ : Usize) : ∃ next, (
      if whether then do
        let (o, t) ← udp.row_memory host.rows .NONE
        match o with
        | none =>
          let (o1, row_mut_back) ← (udpRowsOf udp).row_mut t at_
          let t1 ← match o1 with
            | none => ok (row_mut_back none)
            | some row => ok (row_mut_back (some { row with waiting := 0#usize }))
          ok { host with rows := t1 }
        | some none1 =>
          let (_, u1) ← Udp.refit (udpMemOf udp) { host with rows := t } at_ none1
          ok u1
      else do
        let (o, row_mut_back) ← (udpRowsOf udp).row_mut host.rows at_
        let t ← match o with
          | none => ok (row_mut_back none)
          | some row => ok (row_mut_back (some { row with waiting := 0#usize }))
        ok { host with rows := t }) = ok next ∧ UdpRowSettled udp at_ host next ∧
      ∀ {α : Type} {part : Rows → α}, WritesKeep (udpRowsOf udp) part → part next.rows = part host.rows := by
  cases whether with
  | true =>
    obtain ⟨given, rows, asked, agree, has, always⟩ := memory.rowMemory host.rows .NONE
    obtain ⟨some_, same_⟩ := always atOpen rfl
    obtain ⟨queues, rfl⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨done, next, ran⟩ := refit_answers layer.metas layer.payload layer.rows { host with rows } at_ queues
    have ⟨refit, bound⟩ := refit_row layer.rows .none agree (has _ rfl) ran
    exact ⟨next, by simp only [↓reduceIte, asked, ran, Std.bind_ok, uncurry_apply_pair], .gives atOpen refit bound,
      fun kept => (refit_keeps layer.metas layer.payload layer.rows kept ran).trans (congrArg _ same_)⟩
  | false =>
    obtain ⟨old, back, read, write⟩ := layer.rows.1 host.rows at_
    simp only [Bool.false_eq_true, ↓reduceIte, write, Std.bind_ok, uncurry_apply_pair]
    cases old with
    | none =>
      rw [layer.rows.2.2.2 _ _ _ write]
      refine ⟨host, by simp only [Std.bind_ok], .keeps atOpen rfl rfl (fun _ _ => rfl) fun old again => ?_, fun _ => rfl⟩
      cases Library.ok_inj (read.symm.trans again)
      exact read
    | some row =>
      have wrote := layer.rows.2.1 _ _ _ _ write { row with waiting := 0#usize }
      refine ⟨{ host with rows := _ }, by simp only [Std.bind_ok], .keeps atOpen rfl wrote.1 (fun i other => (wrote.2 i).trans (ite_eq_right other))
        fun old again => ?_, fun kept => kept _ _ _ _ _ write⟩
      cases Library.ok_inj (read.symm.trans again)
      exact (wrote.2 at_).trans (ite_eq_left rfl)

include layer entriesLaw memory in
/-- `free_if_settled` answers. -/
theorem udpSockets_free_if_settled_spec (before : Table) (at_ : Usize) : ∃ entries after,
    udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries ∧
      sockets.udp.UdpSockets.free_if_settled udp before at_ = ok after ∧ UdpSettled udp before entries at_ after := by
  obtain ⟨entries, back, readEntries, lent, view⟩ := entriesLaw before.entries
  refine ⟨entries, ?_⟩
  obtain ⟨yes, asked, leaving⟩ := udpSockets_is_leaving (at_ := at_) readEntries
  unfold sockets.udp.UdpSockets.free_if_settled
  simp only [asked, Std.bind_ok]
  cases yes with
  | false => exact ⟨before, readEntries, rfl, .kept (.inl fun e found is => nomatch leaving.mpr ⟨e, found, is⟩)⟩
  | true =>
    obtain ⟨entry, was, state⟩ := leaving.mp rfl
    obtain ⟨old, _, read, -⟩ := layer.rows.1 before.udp.rows at_
    have length : sockets.udp.UdpSockets.tx_len udp before at_ = ok ((old.map (·.tx.len)).getD 0#usize) := by
      unfold sockets.udp.UdpSockets.tx_len
      rw [read, Std.bind_ok]
      cases old <;> rfl
    simp only [↓reduceIte, length, Std.bind_ok]
    split
    · next busy =>
      refine ⟨before, readEntries, rfl, .kept (.inr ?_)⟩
      cases old with
      | none => exact absurd busy (lt_irrefl _)
      | some old => exact ⟨old, read, fun idle => absurd (idle ▸ busy) (lt_irrefl _)⟩
    · next idle =>
      obtain ⟨whether, atOpen⟩ := memory.atOpen
      obtain ⟨host, ran, settled, writes⟩ := row_settles layer memory atOpen before.udp at_
      refine ⟨_, readEntries, ?_, .freed was state (fun row again => ?_) settled
        (view (entries.set_opt at_ (some { entry with state := .Free })) (by simp [Slice.length])) writes⟩
      · rw [atOpen, Std.bind_ok]
        erw [ran]
        simp only [Std.bind_ok, lent, core.slice.Slice.get_mut, was, uncurry_apply_pair, lift]
      · cases Library.ok_inj (read.symm.trans again)
        exact UScalar.eq_of_val_eq (by simpa using idle)

omit layer entriesLaw memory in
theorem UdpRowSettled.others {at_ i : Usize} {before after : Layer} (settled : UdpRowSettled udp at_ before after)
    (other : i ≠ at_) : (udpRowsOf udp).row after.rows i = (udpRowsOf udp).row before.rows i := by
  cases settled with
  | keeps _ _ _ others => exact others i other
  | gives _ refit => exact refit.others i other

/-- A closed socket at `i` has a datagram to send. -/
def UdpLeavingWaits (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : Table) (i : Usize) : Prop :=
  ∀ entries e, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok entries →
    entries[i]? = some e → e.state = .Leaving →
      ∃ old, (udpRowsOf udp).row table.udp.rows i = ok (some old) ∧ old.tx.len ≠ 0#usize

omit layer entriesLaw memory in
/-- So it is at `at_` after `free_if_settled`, and wherever it was so. -/
private theorem UdpSettled.waits {before after : Table} {entries : Slice sockets.UdpEntry} {at_ i : Usize}
    (read : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries)
    (settled : UdpSettled udp before entries at_ after) (was : i ≠ at_ → UdpLeavingWaits udp before i) :
    UdpLeavingWaits udp after i := by
  intro now e readNow here leaving
  cases settled with
  | kept why =>
    by_cases other : i = at_
    · subst other
      cases Library.ok_inj (read.symm.trans readNow)
      exact why.resolve_left fun none_ => none_ e here leaving
    · exact was other now e readNow here leaving
  | freed found _ _ settled left =>
    cases Library.ok_inj (left.symm.trans readNow)
    by_cases other : i = at_
    · subst other
      rw [slice_set_opt_some_getElem?_self _ _ _ (List.getElem?_eq_some_iff.mp found).1] at here
      cases here
      cases leaving
    · rw [slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm other)] at here
      rw [settled.others other]
      exact was other entries e read here leaving

include layer entriesLaw memory in
/-- The sweep answers. It frees one row after the other, and every closed socket that is left has a datagram to send. -/
theorem udpSockets_sweep_leaving_spec {before : Table} {rows : Usize}
    (counted : sockets.udp.UdpSockets.rows udp before = ok rows) : ∃ after,
    sockets.udp.UdpSockets.sweep_leaving udp before = ok after ∧
      Relation.ReflTransGen (fun a b => ∃ at_, sockets.udp.UdpSockets.free_if_settled udp a at_ = ok b) before after ∧
      ∀ i : Usize, i.val < rows.val → UdpLeavingWaits udp after i := by
  have walk (at_ : Usize) (table : Table) (done : ∀ i : Usize, i.val < at_.val → UdpLeavingWaits udp table i) : ∃ after,
      sockets.udp.UdpSockets.sweep_leaving_loop udp table rows at_ = ok after ∧
        Relation.ReflTransGen (fun a b => ∃ at_, sockets.udp.UdpSockets.free_if_settled udp a at_ = ok b) table after ∧
        ∀ i : Usize, i.val < rows.val → UdpLeavingWaits udp after i := by
    generalize distance : rows.val - at_.val = left
    induction left using Nat.strong_induction_on generalizing at_ table with
    | _ left ih =>
    subst left
    rw [sockets.udp.UdpSockets.sweep_leaving_loop.eq_def]
    split
    · next inside =>
      obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next at_ rows inside
      obtain ⟨_, mid, read, ran, settled⟩ := udpSockets_free_if_settled_spec layer entriesLaw memory table at_
      have inside : at_.val < rows.val := inside
      obtain ⟨after, rest, steps, all⟩ := ih _ (by omega) next mid (fun i before => settled.waits read fun other =>
        done i (by have := mt UScalar.eq_of_val_eq other; omega)) rfl
      exact ⟨after, by simp only [ran, added, rest, Std.bind_ok], .head ⟨at_, ran⟩ steps, all⟩
    · next past =>
      have past : ¬ at_.val < rows.val := past
      exact ⟨table, rfl, .refl, fun i inside => done i (by omega)⟩
  unfold sockets.udp.UdpSockets.sweep_leaving
  rw [counted, Std.bind_ok]
  exact walk _ _ fun _ before => absurd before (Nat.not_lt_zero _)

include layer entriesLaw memory in
/-- The sweep leaves what no write of a socket changes. -/
theorem udpSockets_sweep_leaving_keeps {α : Type} {part : Rows → α} (kept : WritesKeep (udpRowsOf udp) part)
    {before after : Table} {rows : Usize} (counted : sockets.udp.UdpSockets.rows udp before = ok rows)
    (ran : sockets.udp.UdpSockets.sweep_leaving udp before = ok after) : part after.udp.rows = part before.udp.rows := by
  obtain ⟨_, again, steps, -⟩ := udpSockets_sweep_leaving_spec layer entriesLaw memory counted
  cases Library.ok_inj (ran.symm.trans again)
  clear ran again counted
  induction steps with
  | refl => rfl
  | @tail mid _ _ step ih =>
    obtain ⟨at_, step⟩ := step
    obtain ⟨_, _, -, again, settled⟩ := udpSockets_free_if_settled_spec layer entriesLaw memory mid at_
    cases Library.ok_inj (step.symm.trans again)
    cases settled with
    | kept => exact ih
    | freed _ _ _ _ _ writes => exact (writes kept).trans ih

end StackEffect
