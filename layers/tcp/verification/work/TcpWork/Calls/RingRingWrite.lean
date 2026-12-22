import FictionetLayerTcpCounted.ring_wrap
import CoreProofs.Lemmas.CountedBound
import FictionetLayerTcpCounted.ring_Ring_write

/-! # The work of `ring.Ring.write`

The storage read, the write position wrapped, and `data` copied in at most
two pieces: a few steps and at most two an octet of `data` (each piece
by `data`'s length). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem ring.Ring.write.work {B : Type _}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)) (self : ring.Ring B)
    (data : Slice Std.U8) :
    Bounded (ring.Ring.write coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst self data)
      (6 + ring.wrap.cost + 2 * data.length) := by
  unfold ring.Ring.write
  bound_walk
  bound_prep
  -- The second piece's copy is bounded by `data`'s length.
  all_goals (try (show _ ≤ data.length; scalar_tac))
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
