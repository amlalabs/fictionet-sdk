module

public import FictionetLayerTcp.Groups.conn_COLD_DEFERRED

/-! # `Conn::refresh_cold_mask`, the one place proofs read it

`refresh_cold_mask_eq` states what the translation computes, exactly. It is
the only proof that unfolds `conn.Conn.refresh_cold_mask`; every other proof
rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::refresh_cold_mask`. -/
theorem conn.Conn.refresh_cold_mask_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.refresh_cold_mask coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  let (r, in_fast) ←
    match self.incarnation.congestion.recovery with
    | congestion.Recovery.None => ok (congestion.Recovery.None, false)
    | congestion.Recovery.Fast => ok (congestion.Recovery.Fast, true)
    | congestion.Recovery.Timeout => ok (congestion.Recovery.Timeout, false)
  let in_timeout ←
    match r with
    | congestion.Recovery.None => ok false
    | congestion.Recovery.Fast => ok false
    | congestion.Recovery.Timeout => ok true
  let (o, b) ←
    match self.settings.hop_limit with
    | none => ok (none, false)
    | some _ => ok (self.settings.hop_limit, true)
  let (e, b1) ←
    match self.incarnation.ecn.enabled with
    | conn.Ecn.Off => ok (conn.Ecn.Off, false)
    | conn.Ecn.On => ok (conn.Ecn.On, true)
  let (e1, b2) ←
    match self.incarnation.agreed.ecn with
    | conn.Ecn.Off => ok (conn.Ecn.Off, false)
    | conn.Ecn.On => ok (conn.Ecn.On, true)
  let (s, b3) ←
    match self.incarnation.state with
    | conn.State.Closed => ok (conn.State.Closed, true)
    | conn.State.Listen => ok (conn.State.Listen, true)
    | conn.State.SynSent => ok (conn.State.SynSent, true)
    | conn.State.SynReceived => ok (conn.State.SynReceived, false)
    | conn.State.Established => ok (conn.State.Established, false)
    | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
    | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
    | conn.State.CloseWait => ok (conn.State.CloseWait, false)
    | conn.State.Closing => ok (conn.State.Closing, false)
    | conn.State.LastAck => ok (conn.State.LastAck, false)
    | conn.State.TimeWait => ok (conn.State.TimeWait, false)
  let (s1, b4) ←
    match self.incarnation.agreed.stamps with
    | conn.Stamps.Off => ok (conn.Stamps.Off, false)
    | conn.Stamps.On => ok (conn.Stamps.On, true)
  let (a, b5) ←
    match self.settings.algorithm with
    | congestion.Algorithm.Reno => ok (congestion.Algorithm.Reno, true)
    | congestion.Algorithm.Cubic => ok (congestion.Algorithm.Cubic, false)
  let b6 ← match e1 with
             | conn.Ecn.Off => ok false
             | conn.Ecn.On => ok true
  let b7 ←
    match a with
    | congestion.Algorithm.Reno => ok true
    | congestion.Algorithm.Cubic => ok false
  let i ←
    lift (UScalar.cast_fromBool .U8 (((((((((((((((self.settings.tos != 0#u8)
      || b) || b1) || b2) || self.incarnation.ecn.timer_hold) ||
      self.incarnation.ecn.ece_owed) || self.incarnation.ecn.cwr_owed) ||
      self.incarnation.send_cold.urgent_active) ||
      (self.incarnation.send_cold.prev_loss_end != 0#u64)) || in_fast) ||
      in_timeout) || ((¬ b3) && (self.incarnation.send.window = 0#u64))) ||
      (self.early.len > 0#usize)) || b4) || (¬ b5)))
  let i1 ←
    lift (UScalar.cast_fromBool .U8
      (((((((((self.incarnation.send_cold.urgent_active ||
      (self.incarnation.send_cold.prev_loss_end != 0#u64)) || in_fast) ||
      (self.sacked.len > 0#usize)) || self.reopen.from_tw) ||
      self.incarnation.retrans.r1_advised) || self.incarnation.ecn.timer_hold)
      || b6) || (¬ b7)) || self.incarnation.recv_cold.urgent_signaled))
  let i2 ← i1 <<< 1#i32
  let i3 ← lift (i ||| i2)
  let i4 ← lift (conn.COLD_DEFERRED ||| conn.COLD_IW)
  let i5 ← lift (i4 ||| conn.COLD_LIMITED)
  let i6 ← lift (self.incarnation.cold_mask &&& i5)
  let i7 ← lift (i3 ||| i6)
  ok
    {
      self
        with
        incarnation :=
          {
            self.incarnation
              with
              state := s,
              cold_mask := i7,
              agreed :=
                { self.incarnation.agreed with stamps := s1, ecn := e1 },
              congestion := { self.incarnation.congestion with recovery := r },
              ecn := { self.incarnation.ecn with enabled := e }
          },
        settings := { self.settings with hop_limit := o, algorithm := a }
    }) := by
  unfold conn.Conn.refresh_cold_mask; rfl

end fictionet_layer_tcp

end
