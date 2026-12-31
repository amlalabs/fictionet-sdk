import FictionetLayerUdp
import Library

/-! # A socket on queues of the sizes they had

`SameSizes q q'`: the queue `q'` has as many places and as many octets as `q`. `SameMemory` says it of both queues of a socket. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpQueue

variable {X T M P : Type}

/-- The storage `y` reads as a slice as long as that of `x`. -/
structure SameLength (r : core.convert.AsRef X (Slice T)) (x y : X) : Prop where
  read : ∀ {s}, r.as_ref x = ok s → ∃ s', r.as_ref y = ok s' ∧ s'.length = s.length

theorem SameLength.refl {r : core.convert.AsRef X (Slice T)} (x : X) : SameLength r x x := ⟨fun read => ⟨_, read, rfl⟩⟩

theorem SameLength.trans {r : core.convert.AsRef X (Slice T)} {x y z : X} (first : SameLength r x y)
    (second : SameLength r y z) : SameLength r x z where
  read was :=
    have ⟨_, read, same_⟩ := first.read was
    have ⟨s, read', same_'⟩ := second.read read
    ⟨s, read', same_'.trans same_⟩

variable {refM : core.convert.AsRef M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}

variable (refM refP) in
/-- `q'` has as many places and octets as `q`. -/
structure SameSizes (q q' : Queue M P) : Prop where
  places : SameLength refM q.meta q'.meta
  octets : SameLength refP q.payload q'.payload

theorem SameSizes.refl (q : Queue M P) : SameSizes refM refP q q := ⟨.refl _, .refl _⟩

theorem SameSizes.trans {q q' q'' : Queue M P} (first : SameSizes refM refP q q') (second : SameSizes refM refP q' q'') :
    SameSizes refM refP q q'' := ⟨first.places.trans second.places, first.octets.trans second.octets⟩

/-- Two queues whose storage reads as slices of the same lengths. -/
theorem SameSizes.of_reads {q q' : Queue M P} {met met' : Slice Meta} {pay pay' : Slice U8}
    (hmeta : refM.as_ref q.meta = ok met) (hpay : refP.as_ref q.payload = ok pay)
    (hmeta' : refM.as_ref q'.meta = ok met') (hpay' : refP.as_ref q'.payload = ok pay')
    (places : met'.length = met.length) (octets : pay'.length = pay.length) : SameSizes refM refP q q' where
  places := ⟨fun read => ⟨met', hmeta', Library.ok_inj (hmeta.symm.trans read) ▸ places⟩⟩
  octets := ⟨fun read => ⟨pay', hpay', Library.ok_inj (hpay.symm.trans read) ▸ octets⟩⟩

end UdpQueue

namespace UdpLayerSim

open UdpQueue

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- The queues of `new` have the sizes of those of `old`. -/
structure SameMemory (mem : memory.Memory X M P R AD) (old new : Socket M P) : Prop where
  rx : SameSizes mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst old.rx new.rx := by
    exact .refl _
  tx : SameSizes mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst old.tx new.tx := by
    exact .refl _

theorem SameMemory.refl (sock : Socket M P) : SameMemory mem sock sock := {}

theorem SameMemory.trans {a b c : Socket M P} (first : SameMemory mem a b) (second : SameMemory mem b c) :
    SameMemory mem a c := ⟨first.rx.trans second.rx, first.tx.trans second.tx⟩

end UdpLayerSim
