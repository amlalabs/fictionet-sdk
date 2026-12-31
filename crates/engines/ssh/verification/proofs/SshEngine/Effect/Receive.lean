import SshEngine.Effect.Skip

/-! # Deadlines and transmission reports cannot start a second initial exchange -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.StrictRun

variable {B W A N M : Type}
variable {read : B → Slice U8} {peer own msg : types.KexInit B}
  {chosen first : Option (types.KexInit B)} {sent outs xs : List (types.Msg B N)}
  {s next : engine.Server B W A N M} {buf : world.Bytes B} {w : world.World W B N M}
  {a : world.Accounts A B}


open ReceiveBufferProofs (bind_ok_inv)

theorem Seen.due {deadline} (h : Seen read peer chosen first s outs) (live : s.closed = false)
    (time : engine.Server.rekey_deadline buf w a s = ok deadline)
    (due : fictionet_core.Time.due deadline s.now = ok true)
    (start : engine.Server.begin_exchange buf w a s = ok next) :
    Seen read peer chosen first next outs := by
  have keyed : ¬ (view s).plain := by
    intro plain
    rw [engine.Server.rekey_deadline, show s.send_material = none from plain] at time
    have no : ok none = ok deadline := time
    cases Result.ok.injEq.mp no
    cases Result.ok.injEq.mp due
  obtain ⟨sent, output, stage⟩ := h
  cases stage with
  | cold _ _ _ plain | lists _ _ plain => exact absurd plain keyed
  | talking _ talk => exact absurd talk.plain keyed
  | stopped closed => exact absurd (show s.closed = true from closed) (by simp [live])
  | free safe => exact .extend (output.begin start).1 safe

theorem Seen.tick {did} (h : Seen read peer chosen first s outs) (live : s.closed = false)
    (run : engine.Server.tick buf w a s = ok (did, next)) :
    Seen read peer chosen first next outs := by
  rw [engine.Server.tick] at run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨expired, -, run⟩ := bind_ok_inv run
  cases expired with
  | true =>
    obtain ⟨_, close, done⟩ := bind_ok_inv run
    cases (Prod.mk.inj (Result.ok.injEq.mp done)).2
    exact h.disconnect live close
  | false =>
    obtain ⟨deadline, time, run⟩ := bind_ok_inv run
    obtain ⟨due, check, run⟩ := bind_ok_inv run
    cases due with
    | true =>
      obtain ⟨_, begin, done⟩ := bind_ok_inv run
      cases (Prod.mk.inj (Result.ok.injEq.mp done)).2
      exact h.due live time check begin
    | false => cases (Prod.mk.inj (Result.ok.injEq.mp run)).2; exact h

theorem Seen.transmitted {epoch bytes}
    (h : Seen read peer chosen first s outs) (live : s.closed = false)
    (run : engine.Server.impl.transmitted buf w a s epoch bytes = ok next) :
    Seen read peer chosen first next outs := by
  rw [engine.Server.impl.transmitted] at run
  obtain ⟨n, -, run⟩ := bind_ok_inv run
  obtain ⟨deadline, time, run⟩ := bind_ok_inv run
  obtain ⟨due, check, run⟩ := bind_ok_inv run
  have kept : Seen read peer chosen first {s with unaccounted := none, transmitted := n} outs :=
    h.frame rfl rfl rfl
  cases due with
  | true => exact kept.due live time check run
  | false => cases Result.ok.injEq.mp run; exact kept

theorem Seen.receive {m payload} (h : Seen read peer chosen first s outs)
    (hr : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))
    (copies : ∀ b copy, buf.corecloneCloneInst.clone b = ok copy → read copy = read b)
    (enabled : step.Server.packets_enabled buf w a s = ok true)
    (possible : incoming first m = none ∨ incoming first m = some peer)
    (run : engine.Server.receive buf w a s m payload = ok next) :
    Seen read peer chosen (incoming first m) next outs := by
  rw [step.Server.packets_enabled] at enabled
  split at enabled
  · simp at enabled
  split at enabled
  case isFalse => simp at enabled
  rename_i live id
  rw [engine.Server.receive] at run
  obtain ⟨mid, packet, run⟩ := bind_ok_inv run
  have after := h.packet hr copies (Bool.eq_false_iff.mpr live) id possible packet
  split at run
  · cases Result.ok.injEq.mp run; exact after
  rename_i active
  obtain ⟨deadline, time, run⟩ := bind_ok_inv run
  obtain ⟨due, check, run⟩ := bind_ok_inv run
  cases due with
  | true => exact after.due (Bool.eq_false_iff.mpr active) time check run
  | false => cases Result.ok.injEq.mp run; exact after

end SshEngine.StrictRun
