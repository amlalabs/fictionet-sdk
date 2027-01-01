import FictionetLayerTcpCounted.conn_Conn_reset_closed_in_place

/-! # Work of `conn.Conn.reset_closed_in_place`

The empty incarnation (one step, a new congestion state and a new RTT
estimator), two ring resets, two run clears and a flight clear: the same for
every row. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B : Type _} {E : Type _}

theorem conn.Incarnation.EMPTY.work :
    Bounded conn.Incarnation.EMPTY
      (1 + congestion.Congestion.new.cost + fictionet_core.Counted.rtt.Tcp.new.cost) := by
  unfold conn.Incarnation.EMPTY
  bound_done

theorem conn.Conn.reset_closed_in_place.work
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8))
    (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8))
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) :
    Bounded (conn.Conn.reset_closed_in_place coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst
      self)
      (2 + congestion.Congestion.new.cost + fictionet_core.Counted.rtt.Tcp.new.cost +
        2 * ring.Ring.reset.cost + 2 * assemble.Runs.clear.cost + flight.Flight.clear.cost) := by
  unfold conn.Conn.reset_closed_in_place
  bound_done

end fictionet_layer_tcp.Counted
