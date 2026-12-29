import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeAdd
import UdpLayer.Top.QueuesFit

/-! # Why `add` found no place for a UDP socket

It asked the storage for one more row, and the storage refused. Or it did not ask, since no handle could name the row,
or no block is as long as its queues. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr α : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr} {part : Rows → α}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- `part` of the rows stays when a socket is written in its place. -/
def UdpWritesKeep (udp : sockets.UdpMemory UM UE U P Rows Addr) (part : Rows → α) : Prop :=
  ∀ t i row back row', (udpRowsOf udp).row_mut t i = ok (some row, back) → part (back (some row')) = part t

private theorem reclaim_keeps (rows : RowsLawful (udpRowsOf udp)) (kept : UdpWritesKeep udp part) {before after : UdpSocks}
    {slot : Usize} (ran : sockets.udp.UdpSockets.free_if_settled udp before slot = ok after) :
    part after.udp.rows = part before.udp.rows := by
  obtain ⟨row, back, -, lent⟩ := rows.1 before.udp.rows slot
  unfold sockets.udp.UdpSockets.free_if_settled at ran
  obtain ⟨leaving, -, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · obtain ⟨waits, -, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · cases Library.ok_inj ran; rfl
    · rw [lent, Std.bind_ok] at ran
      obtain ⟨_, wrote, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      cases row with
      | none => cases Library.ok_inj wrote; exact congrArg part (rows.2.2.2 _ _ _ lent)
      | some row => cases Library.ok_inj wrote; exact kept _ _ _ _ _ lent
  · cases Library.ok_inj ran; rfl

/-- The search for a free row leaves what no write of a socket changes. -/
private theorem scan_keeps (rows : RowsLawful (udpRowsOf udp)) (kept : UdpWritesKeep udp part) {capacity at_ : Usize}
    {before after : UdpSocks} {answer} (scan : UdpAddScan udp capacity before at_ answer after) :
    part after.udp.rows = part before.udp.rows := by
  induction scan with
  | end_ => rfl
  | passed _ _ reclaim _ fields _ ih =>
    exact ih.trans ((congrArg (part ·.udp.rows) fields).trans (reclaim_keeps rows kept reclaim))
  | unrepresentable _ _ reclaim _ mint _ ih =>
    exact ih.trans ((congrArg (part ·.udp.rows) mint.fields).trans (reclaim_keeps rows kept reclaim))
  | returned _ reclaim _ mint =>
    exact (congrArg (part ·.udp.rows) mint.fields).trans (reclaim_keeps rows kept reclaim)

/-- **`Full` is an answer of the storage**, which was asked with rows that are the table's but for writes of sockets. -/
theorem UdpTableAdd.refused_by (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (kept : UdpWritesKeep udp part) {capacity larger : Usize}
    {before after : UdpSocks} (add : UdpTableAdd udp capacity before larger (.Err ()) after) :
    sockets.row_u32 capacity = ok none ∨ Usize.max / 2 < before.queue_entries.val ∨
      Usize.max / 2 < before.queue_bytes.val ∨
      ∃ asked entries config read, part asked = part before.udp.rows ∧ (udpRowsOf udp).count asked = ok capacity ∧
        udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref entries = ok read ∧ read.length = capacity.val ∧
        udp.grow asked entries config = ok (false, after.udp.rows, after.entries) := by
  cases add with
  | full scan searched _ refused =>
    obtain ⟨entries, octets⟩ := (scan.added rows entriesLaw).sizes
    obtain ⟨half, halved, is⟩ := half_max
    unfold sockets.udp.UdpSockets.grow sockets.udp.UdpSockets.rows at refused
    simp only [halved, searched.rowCount, Std.bind_ok] at refused
    obtain ⟨width, named, refused⟩ := Library.bind_ok_inv refused
    split at refused
    next wide =>
      simp only [core.option.Option.is_none, Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt, UScalar.lt_equiv, is,
        entries, octets] at wide
      rcases wide with (unnamed | long) | long
      · cases width with
        | none => exact .inl named
        | some => cases unnamed
      · exact .inr (.inl long)
      · exact .inr (.inr (.inl long))
    next =>
      obtain ⟨⟨_, _, _⟩, asked, refused⟩ := Library.bind_ok_inv refused
      cases Library.ok_inj refused
      obtain ⟨read, seen, length, -⟩ := searched.backing
      exact .inr (.inr (.inr ⟨_, _, _, read, scan_keeps rows kept scan, searched.rowCount, seen, length, asked⟩))

#print axioms UdpTableAdd.refused_by

end StackGlue.Poll
