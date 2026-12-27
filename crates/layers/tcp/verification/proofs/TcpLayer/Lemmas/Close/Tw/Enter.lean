import TcpProtoSpec.Endpoint
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Conn.EnterTimeWait
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTimeWait

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem enter_time_wait_spec (c : conn.Conn B E) (now : U64) :
    ∃ tm : conn.Timers,
      conn.Conn.enter_time_wait iR iM eR eM c now =
        ok { c with
          incarnation.state := conn.State.TimeWait,
          changed := true,
          incarnation.timers := tm,
          incarnation.keep_alive_at := seq.FAR,
          incarnation.user_timeout_at := seq.FAR,
          incarnation.tw_at_far := decide (now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
      tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
      tm.time_wait.val = min (now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      tm.wake = tm.time_wait := by
  rewrite [conn.Conn.enter_time_wait_eq]
  have h2msl : (2#u64 * conn.MSL_MS) = ok 240000#u64 := by rewrite [conn.MSL_MS_eq]; rfl
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  have hsub : seq.FAR - 240000#u64 = ok 18446744073709311615#u64 := by
    have : seq.FAR = 18446744073709551615#u64 := UScalar.eq_of_val_eq hfar
    rw [this]; rfl
  let i1 := core.num.U64.saturating_add now 240000#u64
  have hi1v : i1.val = min (now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val := by
    have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
      rw [UScalar.max_def]; simp [UScalarTy.numBits]
    have hsat : i1.val = min 18446744073709551615 (now.val + 240000) := by
      dsimp only [i1]; rw [core.num.U64.saturating_add_val_eq, hmax]; rfl
    have hmsl : TcpProtoSpec.mslMs = 120000 := rfl
    rw [hsat, hmsl, hfar]; omega
  obtain ⟨w, hw, hwv⟩ := TcpEffect.settle_exists { conn.Timers.NONE with time_wait := i1 }
  have hw_eq : w = i1 := by
    apply UScalar.eq_of_val_eq
    have hi1_le : i1.val ≤ seq.FAR.val := by
      have hb := i1.hBounds; change i1.val < 2 ^ 64 at hb; omega
    simp only [conn.Timers.NONE_eq] at hwv
    omega
  subst hw_eq
  have htw_far : decide (now = 18446744073709311615#u64) =
      decide (now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) := by
    have hmsl : TcpProtoSpec.mslMs = 120000 := rfl
    simp only [decide_eq_decide]
    constructor
    · intro h; subst h; rw [hmsl, hfar]; rfl
    · intro h; apply UScalar.eq_of_val_eq; rw [hmsl, hfar] at h; change now.val = 18446744073709311615; omega
  refine ⟨{ conn.Timers.NONE with time_wait := i1, wake := i1 }, ?_,
    by simp [conn.Timers.NONE_eq], by simp [conn.Timers.NONE_eq], by simp [conn.Timers.NONE_eq],
    by simp [conn.Timers.NONE_eq], hi1v, rfl⟩
  simp only [h2msl, bind_ok, lift, hsub, hw, htw_far, i1]

end TcpLayerTimeWait
