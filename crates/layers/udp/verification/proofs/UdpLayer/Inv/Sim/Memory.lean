import UdpLayer.Lemmas.QueueSizes
import UdpLayer.Top.EachRow

/-! # The memory of the sockets, after a step

`Sim.sockets` says which sockets `rfc/udp` has. They are the same after a step that keeps the port and the sizes of the
queues of each socket (`SocketsAre.each`, `SocketsAre.kept`). `RowsAre.replaced` is for a step that changes one. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- `new` is bound as `old` is, and its queues have the sizes of those of `old`. -/
structure KeepsMemory (mem : memory.Memory X M P R AD) (old new : Socket M P) : Prop extends SameMemory mem old new where
  port : new.port = old.port := by rfl
  address : new.address = old.address := by rfl
  remote : new.remote = old.remote := by rfl

theorem HasSize.same_ {refM : core.convert.AsRef M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {old new : Queue M P} {size : Udp.Host.QueueSize} (has : HasSize refM refP old size)
    (sizes : SameSizes refM refP old new) : HasSize refM refP new size :=
  have ⟨_, _, places, list, many, length⟩ := has
  have ⟨_, places', many'⟩ := sizes.places.read places
  have ⟨_, list', length'⟩ := sizes.octets.read list
  ⟨_, _, places', list', many'.trans many, length'.trans length⟩

/-- A queue has one size. -/
theorem HasSize.unique {refM : core.convert.AsRef M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)} {queue : Queue M P}
    {one two : Udp.Host.QueueSize} (first : HasSize refM refP queue one) (second : HasSize refM refP queue two) : one = two := by
  obtain ⟨places, list, metas, octets, many, long⟩ := first
  obtain ⟨_, _, metas', octets', many', long'⟩ := second
  cases Library.ok_inj (metas.symm.trans metas')
  cases Library.ok_inj (octets.symm.trans octets')
  cases one; cases two
  exact Udp.Host.QueueSize.mk.injEq .. ▸ ⟨many.symm.trans many', long.symm.trans long'⟩

/-- A queue has no place exactly when it has no octet. -/
theorem _root_.Udp.Host.HoldsLeast.none_iff {size : Udp.Host.QueueSize} (least : Udp.Host.HoldsLeast size) :
    size.datagrams = 0 ↔ size.octets = 0 := by
  simp only [Udp.Host.HoldsLeast, Udp.Host.minReceiveBuffer, Bool.false_eq_true, ↓reduceIte] at least
  omega

theorem SocketIs.same_ {old new : Socket M P} {memory : Udp.Host.SocketMemory}
    (is : SocketIs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst old memory)
    (sizes : SameMemory mem old new) (port : new.port = old.port) (bound : portOfSock new = portOfSock old) :
    SocketIs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst new memory where
  rx := is.rx.same_ sizes.rx
  tx := is.tx.same_ sizes.tx
  port := by rw [port, bound]; exact is.port
  least := is.least
  bound := port ▸ is.bound

theorem KeepsMemory.socket {old new : Socket M P} (keeps : KeepsMemory mem old new) {memory : Udp.Host.SocketMemory}
    (is : SocketIs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst old memory) :
    SocketIs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst new memory :=
  is.same_ keeps.toSameMemory keeps.port (by simp only [portOfSock, keeps.port, keeps.address, keeps.remote])

variable {α : Type} {Is : Socket M P → α → Prop} {list : List α} {t t' : R}

/-- A step on each socket that keeps what its entry says of it. -/
theorem RowsAre.each {E : Socket M P → Socket M P → Prop} (are : RowsAre mem Is t list)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (each : EachRow mem E t t')
    (keeps : ∀ {old new entry}, E old new → Is old entry → Is new entry) : RowsAre mem Is t' list where
  socket read :=
    have ⟨_, was, kept⟩ := each.back laws read
    have ⟨entry, at_, is⟩ := are.socket was
    ⟨entry, at_, keeps kept is⟩
  none {i} read := by
    obtain ⟨slot, _, access⟩ := laws.law.agree t i
    cases slot with
    | none => exact are.none access.row
    | some old =>
      obtain ⟨_, now_, _⟩ := each.some_ i old access.row
      cases Library.ok_inj (now_.symm.trans read)

/-- The same rows. -/
theorem RowsAre.congr (are : RowsAre mem Is t list)
    (same_ : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' i = mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i) :
    RowsAre mem Is t' list :=
  ⟨fun read => are.socket ((same_ _).symm.trans read), fun read => are.none ((same_ _).symm.trans read)⟩

variable {at_ : Usize} {old new : Socket M P}

/-- A step on one socket. -/
theorem RowsAre.replaced (are : RowsAre mem Is t list)
    (was : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok (some old))
    (now_ : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' i =
      if i = at_ then ok (some new) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i)
    {change : α → α} (is : ∀ {entry}, Is old entry → Is new (change entry)) :
    RowsAre mem Is t' (list.modify at_.val change) where
  socket {i sock} read := by
    rw [now_] at read
    split at read
    · next here =>
      obtain rfl := Option.some.inj (Library.ok_inj read)
      obtain ⟨entry, there, before⟩ := are.socket was
      exact ⟨_, by rw [here, List.getElem?_modify, there]; simp, is before⟩
    · next other =>
      obtain ⟨entry, there, before⟩ := are.socket read
      have apart : at_.val ≠ i.val := fun same_ => other (UScalar.eq_of_val_eq same_.symm)
      exact ⟨entry, by rw [List.getElem?_modify, there]; simp [apart], before⟩
  none {i} read := by
    rw [now_] at read
    split at read
    · cases Library.ok_inj read
    · rw [List.getElem?_modify, are.none read]; rfl

variable {sockets : Udp.Host.Sockets}

/-- A step on each socket that keeps its memory. -/
theorem SocketsAre.each (are : SocketsAre mem t sockets) (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (each : EachRow mem (KeepsMemory mem) t t') : SocketsAre mem t' sockets :=
  RowsAre.each are laws each fun keeps is => keeps.socket is

/-- A step on one socket that keeps its memory. -/
theorem SocketsAre.kept (are : SocketsAre mem t sockets)
    (was : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok (some old))
    (now_ : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' i =
      if i = at_ then ok (some new) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i)
    (keeps : KeepsMemory mem old new) : SocketsAre mem t' sockets := by
  simpa using are.replaced (change := id) was now_ keeps.socket

end UdpLayerSim
