import SshEngine.Effect.Peer

/-! # Receiving keys cannot end an exchange before our own NEWKEYS -/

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

theorem Seen.finish (h : Seen read peer chosen first s outs)
    (run : engine.Server.finish_exchange buf w a s = ok next) :
    Seen read peer chosen first next outs := by
  rw [engine.Server.finish_exchange] at run
  obtain ⟨o, done, check, run⟩ := pair_ok run
  have checked : o = s.exchange ∧ (done = true →
      ∃ x, s.exchange = some x ∧ x.sent_newkeys = true) := by
    cases cur : s.exchange with
    | none =>
      simp only [cur] at check
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp check)
      simp
    | some x =>
      simp only [cur] at check
      obtain ⟨d, test, check⟩ := bind_ok_inv check
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.injEq.mp check)
      refine ⟨rfl, fun yes => ⟨x, rfl, ?_⟩⟩
      split at test
      · assumption
      · simp [yes] at test
  obtain ⟨rfl, complete⟩ := checked
  cases done with
  | false =>
    cases Result.ok.injEq.mp run
    exact h
  | true =>
    cases Result.ok.injEq.mp run
    obtain ⟨x, cur, sent⟩ := complete rfl
    have current : (view s).exchange = some x := cur
    obtain ⟨_, out, stage⟩ := h
    refine ⟨_, out.frame rfl rfl, ?_⟩
    cases stage with
    | cold _ _ _ _ _ idle | lists _ _ _ _ idle => simp [current] at idle
    | stopped closed safe => exact .stopped closed safe
    | free safe => exact .free safe
    | talking _ talk =>
      cases Option.some.inj (talk.current.symm.trans current)
      exact absurd sent (by simp [talk.keys])

theorem Seen.newkeys (h : Seen read peer chosen first s outs) (live : s.closed = false)
    (run : engine.Server.receive_newkeys buf w a s = ok next) :
    Seen read peer chosen first next outs := by
  rw [engine.Server.receive_newkeys] at run
  obtain ⟨o, keys, check, run⟩ := pair_ok run
  have same : o = s.exchange := by
    split at check
    · rename_i cur
      exact (Prod.mk.inj (Result.ok.injEq.mp check)).1.symm.trans cur.symm
    · obtain ⟨_, -, check⟩ := bind_ok_inv check
      exact (Prod.mk.inj (Result.ok.injEq.mp check)).1.symm
  subst o
  cases keys with
  | none => exact h.disconnect live run
  | some keys =>
    iterate 3 obtain ⟨_, -, run⟩ := bind_ok_inv run
    obtain ⟨o, update, run⟩ := bind_ok_inv run
    have after : Seen read peer chosen first {s with exchange := o} outs := by
      cases cur : s.exchange with
      | none =>
        simp only [cur] at update
        cases Result.ok.injEq.mp update
        rw [← cur]
        exact h
      | some x =>
        simp only [cur] at update
        cases Result.ok.injEq.mp update
        exact h.update_exchange cur x.pending_dh true
    apply Seen.finish _ run
    exact after.frame rfl rfl rfl

end SshEngine.StrictRun
