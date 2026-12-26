import UdpLayer.Lemmas.QueueEntries
import UdpLayer.Lemmas.Sim.Bind

/-! # What the layers below put off

`PutOffOnly mem t Q s`: `Q` holds of the source and the destination of the first datagram of every row put off at `t`.
A call that puts off nothing keeps it (`PutOffOnly.kept`, from `PutOffKept`). The calls are in `Top/PutOffCalls.lean`. -/

open Aeneas Aeneas.Std Result fictionet_core.addresses fictionet_layer_udp
open UdpLayerRfc UdpLayerSim UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The first datagram `sock` has to send goes from `source` to `destination`. -/
def HeadGoes (sock : Socket M P) (source destination : Address) : Prop :=
  ∃ m later met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx
    (m :: later) met pay ∧ m.local = source ∧ m.remote = destination

/-- A row is put off only while UDP keeps the time it was put off. -/
def Timed (s : Udp X M P R AD) : Prop :=
  ∀ i sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) → sock.deferred = true →
    s.deferred_at ≠ core.num.U64.MAX

/-- A row put off has a first datagram whose lookup has not failed, and, put off at `t`, `Q` holds of its ends. -/
structure PutOffOnly (t : Nat) (Q : Address → Address → Prop) (s : Udp X M P R AD) : Prop where
  timed : Timed mem s
  rows : ∀ {i sock}, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) → sock.deferred = true →
    sock.wait_v6 ≠ .Failed ∧ ∃ source destination, HeadGoes mem sock source destination ∧ (s.deferred_at.val = t → Q source destination)

/-- `new` is put off only if `old` was, with the same first datagram unless its lookup had failed. -/
structure RowPutOffKept (old new : Socket M P) : Prop where
  was : old.deferred = true
  failed : new.wait_v6 = .Failed → old.wait_v6 = .Failed
  head : old.wait_v6 ≠ .Failed → ∀ {source destination}, HeadGoes mem old source destination → HeadGoes mem new source destination

/-- From `s` to `s'` nothing is put off. -/
def PutOffKept (s s' : Udp X M P R AD) : Prop :=
  ∀ i new, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i = ok (some new) → new.deferred = true →
    s'.deferred_at = s.deferred_at ∧
      ∃ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some old) ∧ RowPutOffKept mem old new

variable {mem} {t : Nat} {Q Q' : Address → Address → Prop} {s s' s'' : Udp X M P R AD}

/-- The send queue and the lookup of its head are the same. -/
theorem RowPutOffKept.same {old new : Socket M P} (on : new.deferred = true) (flag : new.deferred = old.deferred)
    (tx : new.tx = old.tx) (wait : new.wait_v6 = old.wait_v6) : RowPutOffKept mem old new :=
  ⟨flag ▸ on, (wait ▸ ·), fun _ _ _ head => by unfold HeadGoes; rw [tx]; exact head⟩

theorem RowPutOffKept.trans {old mid new : Socket M P} (first : RowPutOffKept mem old mid) (second : RowPutOffKept mem mid new) :
    RowPutOffKept mem old new :=
  ⟨first.was, first.failed ∘ second.failed, fun live _ _ => second.head (live ∘ first.failed) ∘ first.head live⟩

theorem PutOffKept.of_rows (time : s'.deferred_at = s.deferred_at) (rows : s'.rows = s.rows) : PutOffKept mem s s' :=
  fun _ _ read on => ⟨time, _, rows ▸ read, .same on rfl rfl rfl⟩

theorem PutOffKept.trans (first : PutOffKept mem s s') (second : PutOffKept mem s' s'') : PutOffKept mem s s'' :=
  fun _ _ read on =>
    have ⟨time, _, before, kept⟩ := second _ _ read on
    have ⟨time', old, before', kept'⟩ := first _ _ before kept.was
    ⟨time.trans time', old, before', kept'.trans kept⟩

/-- One row is written. -/
theorem PutOffKept.write (law : RowsLaw mem.fictionet_corelayerRowsSelf_RowsSocketInst) {i old new back}
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows i = ok (some old, back))
    (rows : s'.rows = back (some new)) (time : s'.deferred_at = s.deferred_at)
    (kept : new.deferred = true → RowPutOffKept mem old new) : PutOffKept mem s s' := by
  intro j _ read on
  rw [rows, (law.write _ _ _ _ row new).rows j] at read
  split at read
  · next here =>
    obtain rfl := Option.some.inj (Library.ok_inj read)
    obtain ⟨_, _, access⟩ := law.agree s.rows i
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj (access.row_mut.symm.trans row))
    exact ⟨time, old, here ▸ access.row, kept on⟩
  · exact ⟨time, _, read, .same on rfl rfl rfl⟩

theorem Timed.kept (timed : Timed mem s) (kept : PutOffKept mem s s') : Timed mem s' := fun _ _ read on =>
  have ⟨time, _, before, row⟩ := kept _ _ read on
  time ▸ timed _ _ before row.was

/-- **A call that puts off nothing keeps it.** -/
theorem PutOffOnly.kept (put : PutOffOnly mem t Q s) (kept : PutOffKept mem s s') : PutOffOnly mem t Q s' where
  timed := put.timed.kept kept
  rows read on := by
    obtain ⟨time, _, before, row⟩ := kept _ _ read on
    obtain ⟨live, source, destination, head, holds⟩ := put.rows before row.was
    exact ⟨live ∘ row.failed, source, destination, row.head live head, time ▸ holds⟩

theorem PutOffOnly.weaker (put : PutOffOnly mem t Q s) (weaker : ∀ source destination, Q source destination → Q' source destination) :
    PutOffOnly mem t Q' s where
  timed := put.timed
  rows read on :=
    have ⟨live, source, destination, head, holds⟩ := put.rows read on
    ⟨live, source, destination, head, weaker _ _ ∘ holds⟩

/-- What was put off before `t'` was not put off at `t'`. -/
theorem PutOffOnly.earlier (put : PutOffOnly mem t Q s) {t' : Nat}
    (past : s.deferred_at ≠ core.num.U64.MAX → s.deferred_at.val < t') : PutOffOnly mem t' Q' s where
  timed := put.timed
  rows read on :=
    have ⟨live, source, destination, head, _⟩ := put.rows read on
    ⟨live, source, destination, head, fun now_ => absurd now_ (past (put.timed _ _ read on)).ne⟩

/-- Nothing put off: a new UDP, and one told to go on. -/
theorem PutOffOnly.none_ (free : ∀ {i sock}, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
    sock.deferred = false) : PutOffOnly mem t Q s where
  timed _ _ read on := nomatch (free read).symm.trans on
  rows read on := nomatch (free read).symm.trans on

/-- **The reading.** `Q` holds of the ends of the first datagram of a row that was put off at `t`. -/
theorem PutOffOnly.row (put : PutOffOnly mem t Q s) (now_ : s.deferred_at.val = t) {i sock}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock)) (on : sock.deferred = true)
    {m later met pay} (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: later) met pay) : Q m.local m.remote := by
  obtain ⟨-, _, _, ⟨_, _, _, _, here, rfl, rfl⟩, holds⟩ := put.rows read on
  obtain ⟨heads, -⟩ := view_det view here
  exact (List.cons.inj heads).1 ▸ holds now_

end UdpLayerTop
