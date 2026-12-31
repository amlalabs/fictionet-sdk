import CoreProofs.Lemmas.RowsAgree
import UdpLayer.Lemmas.Matched
import UdpLayer.Top.Form.WritesKeep
import UdpLayer.Top.RowsOk
import UdpLayer.Top.UnboundRow

/-! # What `Udp::refit` leaves of the table

`refit_row` is about queues of a size that a socket can have. A socket that is bound to nothing and has nothing to send
gets them, and every other stays as it was. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

local notation "rowOf" => fictionet_core.layer.Rows.row mem.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "countOf" => fictionet_core.layer.Rows.count mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The queues of a socket can have this size. -/
structure SizesFit (sizes : memory.QueueSizes) : Prop where
  size : SizeFits sizes.entries.val sizes.payload_bytes.val
  entries : sizes.entries.val ≤ Usize.max / 2
  octets : sizes.payload_bytes.val ≤ Usize.max / 2

theorem SizesFit.none : SizesFit memory.QueueSizes.NONE := by
  constructor <;> simp [memory.QueueSizes.NONE, SizeFits]

/-- `fit` says yes of the sizes with a place among these. -/
theorem sizes_fit_iff (sizes : memory.QueueSizes) :
    ∃ yes, memory.QueueSizes.fit sizes = ok yes ∧ (yes = true ↔ sizes.entries ≠ 0#usize ∧ SizesFit sizes) := by
  obtain ⟨half, halves, most⟩ := half_max
  simp only [memory.QueueSizes.fit, halves, Std.bind_ok]
  refine ⟨_, rfl, ?_⟩
  have least := min_receive_buffer_val
  simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, UScalar.le_equiv, ge_iff_le,
    gt_iff_lt, least, most]
  constructor
  · rintro ⟨⟨⟨some_, _⟩, _⟩, _⟩
    exact ⟨by simpa using Nat.ne_of_gt some_, by constructor <;> grind [SizeFits]⟩
  · rintro ⟨some_, size, _, _⟩
    grind [SizeFits]

/-- `Udp::queue_sizes` answers. -/
theorem queue_sizes_answers
    (metas : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) (s : Udp X M P R AD) (slot : Usize) :
    ∃ held, Udp.queue_sizes mem s slot = ok held := by
  obtain ⟨_ | row, _, read, -⟩ := rows.1 s.rows slot
  · exact ⟨_, by rw [Udp.queue_sizes, read, Std.bind_ok]⟩
  · obtain ⟨_, _, met, -⟩ := metas row.rx.meta
    obtain ⟨_, _, pay, -⟩ := payloads row.rx.payload
    exact ⟨_, by simp only [Udp.queue_sizes, read, Queue.sizes, met, pay, Std.bind_ok]; rfl⟩

/-- `next` is the socket `old`, bound to nothing and with nothing to send, on empty queues of the size `sizes`. -/
structure RowRefit (sizes : memory.QueueSizes) (old next : Socket M P) : Prop where
  port : old.port = 0#u16
  idle : old.tx.len = 0#usize
  is : next = { old with waiting := 0#usize, rx := UdpQueue.cleared next.rx, tx := UdpQueue.cleared next.tx }
  queues : ∃ slices, QueuesFit mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst next
    sizes.entries.val sizes.payload_bytes.val (Usize.max / 2) slices

/-- The row at `slot` of `before` was offered queues of the size `sizes`, and has them in `after` if `done`. -/
structure TableRefit (sizes : memory.QueueSizes) (slot : Usize) (done : Bool) (before after : Udp X M P R AD) : Prop where
  fields : after = { before with rows := after.rows }
  count : countOf after.rows = countOf before.rows
  others : ∀ i, i ≠ slot → rowOf after.rows i = rowOf before.rows i
  here : if done then ∃ old next, rowOf before.rows slot = ok (some old) ∧ rowOf after.rows slot = ok (some next) ∧
      RowRefit mem sizes old next
    else rowOf after.rows slot = rowOf before.rows slot

variable {mem} {sizes sizes' : memory.QueueSizes}

theorem RowRefit.off {old next : Socket M P} (refit : RowRefit mem sizes old next) :
    next.port = 0#u16 ∧ next.tx.len = 0#usize := by
  rw [refit.is]
  exact ⟨refit.port, rfl⟩

/-- The last queues count. -/
theorem RowRefit.trans {a b c : Socket M P} (first : RowRefit mem sizes a b) (second : RowRefit mem sizes' b c) :
    RowRefit mem sizes' a c where
  port := first.port
  idle := first.idle
  is := second.is.trans (by rw [first.is])
  queues := second.queues

/-- A socket bound to nothing stays so. -/
theorem _root_.UdpLayerSim.UnboundRow.refit {old next : Socket M P}
    (unbound : UnboundRow mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sizes old)
    (refit : RowRefit mem sizes' old next) :
    UnboundRow mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sizes' next where
  unbound := refit.is.trans (by rw [unbound.unbound]; rfl)
  queues := ⟨_, refit.queues⟩

/-- `Udp::refit`, on rows that read as those of `before`. A row that is idle gets the queues. -/
theorem refit_row (law : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) (size : SizesFit sizes)
    {before after : Udp X M P R AD} {rows : R}
    (agree : Machines.Storage.RowsAgree mem.fictionet_corelayerRowsSelf_RowsSocketInst rows before.rows) {slot : Usize}
    {queues : memory.RowMemory M P} {done : Bool}
    (has : HasSizes mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst queues
      sizes.entries.val sizes.payload_bytes.val) (ran : Udp.refit mem { before with rows } slot queues = ok (done, after)) :
    TableRefit mem sizes slot done before after ∧
      (done = false → ∀ old, rowOf before.rows slot = ok (some old) → old.port ≠ 0#u16 ∨ old.tx.len ≠ 0#usize) := by
  obtain ⟨o, reads, fit, entries, octets⟩ := has.fits size.size size.entries size.octets
  have law := (rows_ok law).law
  obtain ⟨_, _, again, does⟩ := refit_returns (rows_ok ‹_›) { before with rows } slot reads
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans again)
  cases does with
  | unfit unfit => exact absurd fit unfit
  | absent _ read =>
    have none_ := (agree.row slot).symm.trans read
    exact ⟨⟨rfl, agree.count, fun i _ => agree.row i, by simpa using agree.row slot⟩,
      fun _ _ again => nomatch Library.ok_inj (none_.symm.trans again)⟩
  | @busy old _ _ read write busy =>
    have wrote := law.write _ _ _ _ write old
    have was := (agree.row slot).symm.trans read
    refine ⟨⟨rfl, wrote.count.trans agree.count, fun i other => ?_, ?_⟩, fun _ old again => ?_⟩
    · rw [wrote.rows, ite_eq_right other, agree.row]
    · simp [wrote.rows, was]
    · cases Library.ok_inj (was.symm.trans again)
      exact busy
  | @done old _ _ read write port idle =>
    have wrote := law.write _ _ _ _ write (refitted old queues)
    refine ⟨⟨rfl, wrote.count.trans agree.count, fun i other => ?_, _, _, (agree.row slot).symm.trans read,
      by rw [wrote.rows, ite_eq_left rfl], port, idle, rfl, o, ?_⟩, nofun⟩
    · rw [wrote.rows, ite_eq_right other, agree.row]
    · exact entries ▸ octets ▸ .of_fit (sock := refitted old queues) reads.cleared fit

/-- `Udp::refit` answers. -/
theorem refit_answers
    (metas : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) (s : Udp X M P R AD) (slot : Usize)
    (queues : memory.RowMemory M P) : ∃ done after, Udp.refit mem s slot queues = ok (done, after) := by
  obtain ⟨_, reads⟩ := ReadAs.of_lawful metas payloads queues.rx queues.tx
  obtain ⟨_, _, ran, -⟩ := refit_returns (rows_ok rows) s slot reads
  exact ⟨_, _, ran⟩

/-- `Udp::refit` leaves what no write of a socket changes. -/
theorem refit_keeps {α : Type} {part : R → α}
    (metas : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (kept : WritesKeep mem.fictionet_corelayerRowsSelf_RowsSocketInst part) {s after : Udp X M P R AD} {slot : Usize}
    {queues : memory.RowMemory M P} {done : Bool} (ran : Udp.refit mem s slot queues = ok (done, after)) :
    part after.rows = part s.rows := by
  obtain ⟨_, reads⟩ := ReadAs.of_lawful metas payloads queues.rx queues.tx
  obtain ⟨_, _, again, does⟩ := refit_returns (rows_ok rows) s slot reads
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans again)
  cases does with
  | unfit | absent => rfl
  | busy _ _ write | done _ _ write => exact kept _ _ _ _ _ write

end UdpLayerTop
