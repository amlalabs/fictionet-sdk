module

public import FictionetLayerTcp.Groups.flight_PacketRun_EMPTY

/-! # `Conn::closed`, the one place proofs read it

A closed row on the buffers `rx` and `tx` and the run tables `early` (the
early text held) and `sacked` (the scoreboard), with no storage for the flight
table (`Flight::new(None)`).

`closed_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.Conn.closed`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::closed`. -/
theorem conn.Conn.closed_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (rx : B) (tx : B) (early : E) (sacked : E) :
  conn.Conn.closed coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst rx tx early sacked = (do
  let r ←
    ring.Ring.new coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst tx
  let r1 ←
    ring.Ring.new coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst rx
  let r2 ←
    assemble.Runs.new coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst early
  let r3 ←
    assemble.Runs.new coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst sacked
  let f ← flight.Flight.new none
  let i ← conn.Incarnation.EMPTY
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
  unfold conn.Conn.closed conn.Conn.with_flight_arena; rfl

end fictionet_layer_tcp

end
