import FictionetLayerTcpCounted.ring_wrap
import CoreProofs.Lemmas.CountedBound

/-! # The work of `ring.Ring.write`

The storage read, the write position wrapped, and `data` copied in at most
two pieces: a few steps and one an octet of `data`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem ring.Ring.write.work {B : Type _}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)) (self : ring.Ring B)
    (data : Slice Std.U8) :
    Bounded (ring.Ring.write coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst self data)
      (6 + ring.wrap.cost + data.length) := by
  unfold ring.Ring.write
  bound_done_split

end fictionet_layer_tcp.Counted
