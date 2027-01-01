import SshEngine.Effect.Output

/-! # State before either identification -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)

namespace SshEngine.StrictRun

variable {B W A N M : Type}

structure Opening (s : engine.Server B W A N M) : Prop where
  output : Output s [] []
  pending : ∃ n, Holds s.transport_ready n []
  inbox : ∃ n, Holds s.inbox n []
  arrivals : ∃ n, Holds s.arrivals n []
  open_ : s.closed = false
  unidentified : s.identification_sent = false
  noOffer : s.first_offer = none
  plain : s.strict = .Off
  inactive : s.exchange = none
  unkeyed : s.send_material = none
  session : s.session_id = none
  epoch : s.send_epoch = 0#u64

theorem made {buf : world.Bytes B} {w : world.World W B N M} {a : world.Accounts A B}
    {setup now} {s : engine.Server B W A N M}
    (call : builder.Builder.build buf w a setup now = ok (.Ok s)) :
    ∃ ends, engine.Server.new buf w a now ends setup.settings setup.services setup.accounts = ok s := by
  rw [builder.Builder.build] at call
  obtain ⟨_, _, call⟩ := bind_ok_inv call
  obtain ⟨_, _, call⟩ := bind_ok_inv call
  rw [lift, bind_ok] at call
  split at call
  · cases Result.ok.injEq.mp call
  · obtain ⟨checks, _, call⟩ := bind_ok_inv call
    obtain ⟨_, flow, call⟩ := bind_ok_inv call
    cases checks <;> cases Result.ok.injEq.mp flow
    · obtain ⟨_, _, call⟩ := bind_ok_inv call
      obtain ⟨ends, _, call⟩ := bind_ok_inv call
      obtain ⟨_, new, call⟩ := bind_ok_inv call
      cases Result.ok.injEq.mp call
      exact ⟨ends, new⟩
    · obtain ⟨_, _, call⟩ := bind_ok_inv call
      cases Result.ok.injEq.mp call

theorem opening {buf : world.Bytes B} {w : world.World W B N M} {a : world.Accounts A B}
    {setup now} {s : engine.Server B W A N M}
    (call : builder.Builder.build buf w a setup now = ok (.Ok s)) :
    Opening s := by
  obtain ⟨_, call⟩ := made call
  rw [engine.Server.new] at call
  iterate 3 rw [lift, bind_ok] at call
  obtain ⟨_, output, call⟩ := bind_ok_inv call
  iterate 2 obtain ⟨_, _, call⟩ := bind_ok_inv call
  obtain ⟨_, ready, call⟩ := bind_ok_inv call
  obtain ⟨_, inbox, call⟩ := bind_ok_inv call
  obtain ⟨_, arrivals, call⟩ := bind_ok_inv call
  iterate 7 obtain ⟨_, _, call⟩ := bind_ok_inv call
  cases Result.ok.injEq.mp call
  refine {
    output := ⟨_, [], { held := Holds.new _ output, fit := ?_, sent_eq := rfl }⟩
    pending := ⟨_, Holds.new _ ready⟩
    inbox := ⟨_, Holds.new _ inbox⟩
    arrivals := ⟨_, Holds.new _ arrivals⟩
    open_ := rfl, unidentified := rfl, noOffer := rfl, plain := rfl,
    inactive := rfl, unkeyed := rfl, session := rfl, epoch := rfl }
  simp only [core.num.Usize.saturating_add_val_eq]
  scalar_tac

end SshEngine.StrictRun
