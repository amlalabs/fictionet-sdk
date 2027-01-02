import StorageLaws
import TcpLayer.Effect.Ring.Reset
import TcpLayer.Effect.Ring.Room
import TcpLayer.Inv.TopInv.OfFrame

/-! # The ring on a row's memory: as an OPEN lays it, and what it has room for -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv (RingWf)

set_option autoImplicit false

namespace TcpTop

variable {B : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  (law : PoolProofs.Lawful bR bM)

/-- A ring without an octet that has all of `memory`. -/
noncomputable def emptyRing (memory : B) : ring.Ring B where
  storage := memory
  size := Slice.len (law.view memory)
  start := 0#usize
  len := 0#usize

theorem emptyRing_wf {memory : B} (fits : (law.view memory).length ≤ Usize.max / 2) : RingWf law (emptyRing law memory) where
  sized := ⟨by rw [emptyRing, Slice.len_val]; exact fits, Nat.zero_le _, id, fun _ => ⟨rfl, rfl⟩⟩
  stored := (Slice.len_val _).symm

/-- `Ring::reset` keeps the memory and takes all of it. -/
theorem reset_ring (r : ring.Ring B) : ring.Ring.reset bR bM r = ok (emptyRing law r.storage) :=
  TcpEffect.ring_reset_eq bR bM (law.as_ref r.storage)

variable {law} {r : ring.Ring B}

/-- A ring that begins at the start of its memory, has all of it, and holds no more than fits. -/
theorem ring_wf (memory : (law.view r.storage).length = r.size.val) (fits : r.size.val ≤ Usize.max / 2)
    (start : r.start = 0#usize) (len : r.len.val ≤ r.size.val) : RingWf law r where
  sized := ⟨fits, len, by rw [start]; exact id, fun none_ => ⟨by rw [start]; rfl, Nat.le_zero.mp (none_ ▸ len)⟩⟩
  stored := memory

/-- A ring has all of its memory. -/
theorem ring_memory (wf : RingWf law r) : (law.view r.storage).length = r.size.val := wf.stored

/-- Its octets may lie in other memory of the same length. -/
theorem ring_other_memory (wf : RingWf law r) {memory : B} (size : (law.view memory).length = (law.view r.storage).length) :
    RingWf law { r with storage := memory } := ⟨wf.sized, size.trans wf.stored⟩

/-- `Ring::room` is what the ring holds less than its size. -/
theorem ring_room {free : Usize} (len : r.len.val ≤ r.size.val) (left : free.val = r.size.val - r.len.val) :
    ring.Ring.room bR bM r = ok free := by
  obtain ⟨_, run, value, _⟩ := Library.ok_of_spec (Usize.sub_spec len)
  rw [TcpEffect.room_eq, run, UScalar.eq_of_val_eq (value.trans left.symm)]

end TcpTop
