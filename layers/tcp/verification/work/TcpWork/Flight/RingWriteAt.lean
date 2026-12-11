import FictionetLayerTcpCounted.ring_Ring_write_at
import CoreProofs.Lemmas.CountedBound

/-! # Work of `ring.Ring.write_at`

The step, three storage callbacks, `ring.wrap` and two copies that together
copy `data`: `7` steps and one a byte. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem ring.Ring.write_at.work {B : Type _}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)) (self : ring.Ring B)
    (offset : Std.Usize) (data : Slice Std.U8) :
    Bounded (ring.Ring.write_at coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst self
      offset data) (7 + data.length) := by
  unfold ring.Ring.write_at
  bound_done

/-- The same by a bound on `data`'s length, for a caller whose `data` is a
piece it cut. -/
theorem ring.Ring.write_at.work_le {B : Type _}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)) (self : ring.Ring B)
    (offset : Std.Usize) (data : Slice Std.U8) (X : Nat) (h : data.length ≤ X) :
    Bounded (ring.Ring.write_at coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst self
      offset data) (7 + X) :=
  (ring.Ring.write_at.work coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst self offset
    data).mono (by omega)

end fictionet_layer_tcp.Counted
