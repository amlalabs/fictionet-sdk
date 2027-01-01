import UdpLayer.Top.QueuesWithin
import UdpLayer.Lemmas.QueueEntries
import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Top.BusyRow

/-! # What the layers below put off

A socket's oldest datagrams, `waiting` of them, are the ones put off. `PutOffOnly mem t Q s`: `Q` holds of the source, the
destination and the type of service octet of every datagram put off at `t`.
A call that puts off nothing keeps it (`PutOffOnly.kept`, from `PutsOffNone`). What the steps on one socket keep is in
`Top/PutOffRows.lean`, the calls are in `Top/PutOffCalls.lean`. -/

open Aeneas Aeneas.Std Result fictionet_core.addresses fictionet_layer_udp
open UdpLayerRfc UdpLayerSim UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The type of service octet of a datagram to send. -/
def tosOf (m : Meta) : U8 :=
  match m.entry with
  | .Outbound _ _ tos _ _ _ => tos
  | .Datagram _ _ _ => 0#u8

/-- The two datagrams go between the same addresses, with the same type of service octet. -/
structure SameWay (m m' : Meta) : Prop where
  source : m'.local = m.local
  destination : m'.remote = m.remote
  tos : tosOf m' = tosOf m

/-- `off` are the datagrams of `sock` that are put off: the oldest ones it has to send. -/
def ArePutOff (sock : Socket M P) (off : List Meta) : Prop :=
  ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay ∧
    sock.waiting.val ≤ es.length ∧ off = es.take sock.waiting.val

/-- A datagram is put off only while UDP keeps the time it was put off. -/
def Timed (s : Udp X M P R AD) : Prop :=
  ∀ i sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) → sock.waiting ≠ 0#usize →
    s.deferred_at ≠ core.num.U64.MAX

/-- `Q` holds of the ends of each datagram put off at `t`. -/
structure PutOffOnly (t : Nat) (Q : Address → Address → U8 → Prop) (s : Udp X M P R AD) : Prop where
  timed : Timed mem s
  rows : ∀ {i sock}, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) → sock.waiting ≠ 0#usize →
    ∃ off, ArePutOff mem sock off ∧ (s.deferred_at.val = t → ∀ m ∈ off, Q m.local m.remote (tosOf m))

/-- Each datagram put off in `new` was put off in `old`. -/
structure RowPutOffKept (old new : Socket M P) : Prop where
  was : old.waiting ≠ 0#usize
  kept : ∀ {off}, ArePutOff mem old off → ∃ off', ArePutOff mem new off' ∧ ∀ m' ∈ off', ∃ m ∈ off, SameWay m m'

/-- From `old` to `new` the send queue keeps its size, and nothing is put off. -/
structure RowSendsKept (old new : Socket M P) : Prop where
  room : SameRoom mem old new
  putOff : new.waiting ≠ 0#usize → RowPutOffKept mem old new

/-- From `s` to `s'` each send queue keeps its size, and nothing is put off. -/
def SendsKept (s s' : Udp X M P R AD) : Prop :=
  ∀ i new, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i = ok (some new) →
    ∃ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some old) ∧ SameRoom mem old new ∧
      (new.waiting ≠ 0#usize → s'.deferred_at = s.deferred_at ∧ RowPutOffKept mem old new)

/-- From `s` to `s'` nothing is put off: what is put off in `s'` was so in `s`. -/
def PutsOffNone (s s' : Udp X M P R AD) : Prop :=
  ∀ i new, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i = ok (some new) → new.waiting ≠ 0#usize →
    ∃ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some old) ∧
      s'.deferred_at = s.deferred_at ∧ RowPutOffKept mem old new

variable {mem} {t : Nat} {Q Q' : Address → Address → U8 → Prop} {s s' s'' : Udp X M P R AD}

/-- The send queue and how many of its datagrams wait are the same. -/
theorem RowPutOffKept.same {old new : Socket M P} (on : new.waiting ≠ 0#usize) (waiting : new.waiting = old.waiting)
    (tx : new.tx = old.tx) : RowPutOffKept mem old new :=
  ⟨waiting ▸ on, fun {off} put => ⟨off, by unfold ArePutOff; rw [tx, waiting]; exact put, fun m here => ⟨m, here, rfl, rfl, rfl⟩⟩⟩

theorem RowPutOffKept.trans {old mid new : Socket M P} (first : RowPutOffKept mem old mid) (second : RowPutOffKept mem mid new) :
    RowPutOffKept mem old new where
  was := first.was
  kept put :=
    have ⟨_, put, from_⟩ := first.kept put
    have ⟨off, put, from_'⟩ := second.kept put
    ⟨off, put, fun m here =>
      have ⟨_, here, a⟩ := from_' m here
      have ⟨m, here, b⟩ := from_ _ here
      ⟨m, here, a.source.trans b.source, a.destination.trans b.destination, a.tos.trans b.tos⟩⟩

theorem RowSendsKept.same {old new : Socket M P} (waiting : new.waiting = old.waiting) (tx : new.tx = old.tx) :
    RowSendsKept mem old new :=
  ⟨.of_tx tx, fun on => .same on waiting tx⟩

theorem RowSendsKept.trans {old mid new : Socket M P} (first : RowSendsKept mem old mid) (second : RowSendsKept mem mid new) :
    RowSendsKept mem old new where
  room := first.room.trans second.room
  putOff on :=
    have kept := second.putOff on
    (first.putOff kept.was).trans kept

/-- The rows read the same. -/
theorem SendsKept.of_reads (time : s'.deferred_at = s.deferred_at)
    (rows : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i = mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i) : SendsKept mem s s' :=
  fun i new read => ⟨new, (rows i).symm.trans read, .of_tx rfl, fun on => ⟨time, .same on rfl rfl⟩⟩

theorem SendsKept.of_rows (time : s'.deferred_at = s.deferred_at) (rows : s'.rows = s.rows) : SendsKept mem s s' :=
  .of_reads time fun _ => by rw [rows]

theorem SendsKept.trans (first : SendsKept mem s s') (second : SendsKept mem s' s'') : SendsKept mem s s'' :=
  fun _ _ read =>
    have ⟨_, before, room, putOff⟩ := second _ _ read
    have ⟨old, before', room', putOff'⟩ := first _ _ before
    ⟨old, before', room'.trans room, fun on =>
      have ⟨time, kept⟩ := putOff on
      have ⟨time', kept'⟩ := putOff' kept.was
      ⟨time.trans time', kept'.trans kept⟩⟩

/-- One row reads anew. -/
theorem SendsKept.row {i old new} (time : s'.deferred_at = s.deferred_at)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some old))
    (rows : ∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows j =
      if j = i then ok (some new) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j)
    (kept : RowSendsKept mem old new) : SendsKept mem s s' := by
  intro j _ there
  rw [rows] at there
  split at there
  · next here =>
    obtain rfl := Option.some.inj (Library.ok_inj there)
    exact ⟨old, here ▸ read, kept.room, fun on => ⟨time, kept.putOff on⟩⟩
  · exact ⟨_, there, .of_tx rfl, fun on => ⟨time, .same on rfl rfl⟩⟩

/-- One row is written. -/
theorem SendsKept.write (law : RowsLaw mem.fictionet_corelayerRowsSelf_RowsSocketInst) {i old new back}
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows i = ok (some old, back))
    (rows : s'.rows = back (some new)) (time : s'.deferred_at = s.deferred_at)
    (kept : RowSendsKept mem old new) : SendsKept mem s s' := by
  obtain ⟨_, _, access⟩ := law.agree s.rows i
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (access.row_mut.symm.trans row)
  exact .row time access.row (rows ▸ (law.write _ _ _ _ row new).rows) kept

theorem SendsKept.putsOffNone (kept : SendsKept mem s s') : PutsOffNone mem s s' := fun _ _ read on =>
  have ⟨old, before, _, putOff⟩ := kept _ _ read
  ⟨old, before, putOff on⟩

theorem Timed.kept (timed : Timed mem s) (kept : PutsOffNone mem s s') : Timed mem s' := fun _ _ read on =>
  have ⟨_, before, time, row⟩ := kept _ _ read on
  time ▸ timed _ _ before row.was

/-- Nothing was put off: each datagram to send may go. -/
theorem Timed.may_go (timed : Timed mem s) (cleared : s.deferred_at = core.num.U64.MAX) {n i sock}
    (busy : BusyRow mem s.rows n i sock) : sock.waiting.val < sock.tx.len.val := by
  have none_ : sock.waiting = 0#usize := by_contra fun on => timed _ _ busy.row on cleared
  rw [none_]
  exact Nat.pos_of_ne_zero fun empty => busy.nonempty (UScalar.eq_of_val_eq empty)

/-- **A call that puts off nothing keeps it.** -/
theorem PutOffOnly.kept (put : PutOffOnly mem t Q s) (kept : PutsOffNone mem s s') : PutOffOnly mem t Q s' where
  timed := put.timed.kept kept
  rows read on := by
    obtain ⟨_, before, time, row⟩ := kept _ _ read on
    obtain ⟨_, off, holds⟩ := put.rows before row.was
    obtain ⟨_, off', from_⟩ := row.kept off
    refine ⟨_, off', fun now_ m' here => ?_⟩
    obtain ⟨m, here, alike⟩ := from_ m' here
    rw [alike.source, alike.destination, alike.tos]
    exact holds (time ▸ now_) m here

theorem PutOffOnly.weaker (put : PutOffOnly mem t Q s) (weaker : ∀ source destination tos, Q source destination tos → Q' source destination tos) :
    PutOffOnly mem t Q' s where
  timed := put.timed
  rows read on :=
    have ⟨off, are, holds⟩ := put.rows read on
    ⟨off, are, fun now_ m here => weaker _ _ _ (holds now_ m here)⟩

/-- No more datagrams wait than are queued. -/
theorem PutOffOnly.within (put : PutOffOnly mem t Q s) {i sock}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock)) :
    sock.waiting.val ≤ sock.tx.len.val := by
  by_cases on : sock.waiting = 0#usize
  · simp [on]
  · obtain ⟨_, ⟨_, _, _, view, most, -⟩, -⟩ := put.rows read on
    exact view.len ▸ most

/-- What was put off before `t'` was not put off at `t'`. -/
theorem PutOffOnly.earlier (put : PutOffOnly mem t Q s) {t' : Nat}
    (past : s.deferred_at ≠ core.num.U64.MAX → s.deferred_at.val < t') : PutOffOnly mem t' Q' s where
  timed := put.timed
  rows read on :=
    have ⟨off, are, _⟩ := put.rows read on
    ⟨off, are, fun now_ => absurd now_ (past (put.timed _ _ read on)).ne⟩

/-- Nothing put off: a new UDP, and one told to go on. -/
theorem PutOffOnly.none_ (free : ∀ {i sock}, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
    sock.waiting = 0#usize) : PutOffOnly mem t Q s where
  timed _ _ read on := absurd (free read) on
  rows read on := absurd (free read) on

/-- **The reading.** `Q` holds of the ends of each datagram that was put off at `t`. -/
theorem PutOffOnly.row (put : PutOffOnly mem t Q s) (now_ : s.deferred_at.val = t) {i sock}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock)) {m es met pay}
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (off : m ∈ es.take sock.waiting.val) : Q m.local m.remote (tosOf m) := by
  have on : sock.waiting ≠ 0#usize := fun none_ => by simp [none_] at off
  obtain ⟨_, ⟨_, _, _, here, -, rfl⟩, holds⟩ := put.rows read on
  obtain ⟨rfl, -⟩ := view_det view here
  exact holds now_ m off

/-- `Q` holds of the ends of the oldest datagram of a socket that put one off at `t`. -/
theorem PutOffOnly.oldest (put : PutOffOnly mem t Q s) (now_ : s.deferred_at.val = t) {i sock}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock)) {m es met pay}
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: es) met pay)
    (on : sock.waiting ≠ 0#usize) : Q m.local m.remote (tosOf m) := by
  obtain ⟨k, more⟩ := Nat.exists_eq_succ_of_ne_zero fun none_ => on (UScalar.eq_of_val_eq none_)
  exact put.row now_ read view (more ▸ List.mem_cons_self)

end UdpLayerTop
