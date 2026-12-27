import FictionetProtoTcpCounted.segment_put32
import CoreProofs.Lemmas.CountedBound

/-! # Work of `segment.put32`

The call, and the copy of the four octets: at most `6` steps. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

theorem segment.put32_work (bytes : Slice Std.U8) («at» : Std.Usize) (value : Std.U32) :
    Bounded (segment.put32 bytes «at» value) 6 := by
  unfold segment.put32
  bound_done

end fictionet_proto_tcp.Counted
