import SshEngine.Effect.Flight

/-! # The output half of a scheduler step -/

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

structure Settled (read : B → Slice U8) (peer own : types.KexInit B) (s : engine.Server B W A N M)
    (outs sent : List (types.Msg B N)) : Prop where
  out : Output s outs sent
  safe : Free read peer own sent

theorem Seen.released (h : Seen read peer chosen first s outs) {plan}
    (selected : step.Server.flush_plan buf w a s = ok (some plan))
    (other : plan ≠ .Transport) (sends : ¬ aborts plan) (live : s.closed = false) :
    ∃ own sent, chosen = some own ∧ Settled read peer own s outs sent := by
  have keys : ¬ (view s).plain := by
    intro plain
    have guard := (transport_only buf w a s plain plan sends selected).1
    exact other (SshEngine.selected buf w a s true plan sends guard).transport
  obtain ⟨sent, out, stage⟩ := h
  cases stage with
  | cold _ _ _ no | lists _ _ no => exact absurd no keys
  | talking _ state => exact absurd state.plain keys
  | stopped closed => exact absurd (show s.closed = true from closed) (by simp [live])
  | free safe => exact ⟨_, sent, rfl, {out := out, safe := safe}⟩

theorem Seen.flush (h : Seen read peer chosen first s outs) {did}
    (run : step.Server.flush_one buf w a s = ok (did, next)) :
    Seen read peer chosen first next outs := by
  rw [step.Server.flush_one] at run
  obtain ⟨plan, choose, act⟩ := bind_ok_inv run
  cases plan with
  | none => cases (Prod.mk.inj (Result.ok.injEq.mp act)).2; exact h
  | some plan =>
    have live : s.closed = false := by
      cases closed : s.closed with
      | false => rfl
      | true => simp [step.Server.flush_plan, closed] at choose
    cases plan with
    | Disconnect reason =>
      obtain ⟨_, stop, done⟩ := bind_ok_inv act
      cases (Prod.mk.inj (Result.ok.injEq.mp done)).2
      exact h.disconnect live stop
    | Transport =>
      obtain ⟨_, send, done⟩ := bind_ok_inv act
      cases (Prod.mk.inj (Result.ok.injEq.mp done)).2
      exact h.transport live
        (fun plain => (transport_only buf w a s plain _ (by simp [aborts]) choose).2) send
    | Service =>
      obtain ⟨_, send, done⟩ := bind_ok_inv act
      cases (Prod.mk.inj (Result.ok.injEq.mp done)).2
      obtain ⟨_, _, rfl, kept⟩ := h.released choose (by simp) (by simp [aborts]) live
      exact after_service kept.out kept.safe live send
    | Prefix cut part =>
      obtain ⟨_, -, act⟩ := bind_ok_inv act
      obtain ⟨r, -, act⟩ := bind_ok_inv act
      obtain ⟨_, emit, done⟩ := bind_ok_inv act
      cases (Prod.mk.inj (Result.ok.injEq.mp done)).2
      obtain ⟨_, _, rfl, kept⟩ := h.released choose (by simp) (by simp [aborts]) live
      rcases (Output.emit (kept.out.frame (next := {s with held := r}) rfl rfl) emit).2 with pushed | full
      · exact .extend pushed (kept.safe.append _)
      · exact .extend full.2 kept.safe

end SshEngine.StrictRun
