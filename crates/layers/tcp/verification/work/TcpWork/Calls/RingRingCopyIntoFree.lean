import FictionetLayerTcpCounted.ring_Ring_copy_into_free
import CodecWork.Copy

/-! # The work of `ring.Ring.copy_into_free`

The data copied (and summed) into the ring's free tail, in at most two runs:
twice the data's length, and a fixed number of steps. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem ring.Ring.copy_into_free.work {B : Type _}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (self : ring.Ring B) (sum : fictionet_codec.checksum.Internet) (data : Slice Std.U8) :
    Bounded (ring.Ring.copy_into_free coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      self sum data) (ring.wrap.cost + 2 * data.length + 610) := by
  unfold ring.Ring.copy_into_free
  bound_done

end fictionet_layer_tcp.Counted
