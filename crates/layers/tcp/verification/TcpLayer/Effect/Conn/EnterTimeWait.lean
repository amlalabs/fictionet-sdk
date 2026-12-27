module

public import FictionetLayerTcp.Groups.conn_MSL_MS
import all FictionetLayerTcp.Groups.conn_MSL_MS

/-! # `Conn::enter_time_wait`, the one place proofs read it

Sets the 2 MSL deadline and stops the others (section 3.10.7.4, eighth
check: "turn off the other timers").

`enter_time_wait_eq` states what the translation computes, exactly. It is
the only proof that unfolds `conn.Conn.enter_time_wait`; every other proof
rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::enter_time_wait`. -/
theorem conn.Conn.enter_time_wait_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (now : Std.U64) :
  conn.Conn.enter_time_wait coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self now = (do
  let i ← 2#u64 * conn.MSL_MS
  let i1 ← lift (core.num.U64.saturating_add now i)
  let i2 ← seq.FAR - i
  let t ← conn.Timers.settle { conn.Timers.NONE with time_wait := i1 }
  ok
    {
      self
        with
        incarnation :=
          {
            self.incarnation
              with
              state := conn.State.TimeWait,
              timers := t,
              tw_at_far := (now = i2),
              keep_alive_at := seq.FAR,
              user_timeout_at := seq.FAR
          },
        changed := true
    }) := by
  unfold conn.Conn.enter_time_wait; rfl

end fictionet_layer_tcp

end
