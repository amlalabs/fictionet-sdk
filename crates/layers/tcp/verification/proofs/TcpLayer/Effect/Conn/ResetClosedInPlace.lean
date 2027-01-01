module

public import FictionetLayerTcp.Groups.conn_Conn_reset_closed_in_place
import all FictionetLayerTcp.Groups.conn_Conn_reset_closed_in_place

/-! # `Conn::reset_closed_in_place`, the one place proofs read it

Reinitializes the row while retaining its backing allocations.

`reset_closed_in_place_eq` states what the translation computes, exactly. It
is the only proof that unfolds `conn.Conn.reset_closed_in_place`; every
other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::reset_closed_in_place`. -/
theorem conn.Conn.reset_closed_in_place_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.reset_closed_in_place coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  let i ← conn.Incarnation.EMPTY
  let r ←
    ring.Ring.reset coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      self.send_buffer
  let r1 ←
    ring.Ring.reset coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      self.recv_buffer
  let r2 ←
    assemble.Runs.clear coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst self.early
  let r3 ←
    assemble.Runs.clear coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst self.sacked
  let f ← flight.Flight.clear self.flight
  ok
    {
      incarnation := i,
      recovery_exit := none,
      settings := conn.Settings.DEFAULT,
      next_rtt_config := fictionet_core.rtt.TcpConfig.DEFAULT,
      orphaned := false,
      owes := false,
      changed := false,
      now := 0#u64,
      bound := conn.Bound.Any,
      listener_port := none,
      reset := conn.Reset.None,
      generation := 0#u64,
      reports := conn.Reports.EMPTY,
      reopen := conn.ReopenState.NONE,
      sacked := r3,
      flight := f,
      send_buffer := r,
      recv_buffer := r1,
      early := r2
    }) := by
  unfold conn.Conn.reset_closed_in_place; rfl

end fictionet_layer_tcp

end
