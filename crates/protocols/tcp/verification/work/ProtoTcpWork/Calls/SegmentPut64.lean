import FictionetProtoTcpCounted.segment_put64
import CoreProofs.Lemmas.CountedBound

/-! # Work of `segment.put64`

The call and the copy of the eight octets: at most `10` steps. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

theorem segment.put64.work (bytes : Slice Std.U8) («at» : Std.Usize) (value : Std.U64) :
    Bounded (segment.put64 bytes «at» value) 10 := by
  unfold segment.put64
  bound_done

end fictionet_proto_tcp.Counted
