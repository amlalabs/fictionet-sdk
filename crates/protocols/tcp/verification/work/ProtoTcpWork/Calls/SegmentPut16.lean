import FictionetProtoTcpCounted.segment_put16
import CoreProofs.Lemmas.CountedBound

/-! # Work of `segment.put16`

The call and the copy of the two octets: at most `4` steps. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

theorem segment.put16.work (bytes : Slice Std.U8) («at» : Std.Usize) (value : Std.U16) :
    Bounded (segment.put16 bytes «at» value) 4 := by
  unfold segment.put16
  bound_done

end fictionet_proto_tcp.Counted
