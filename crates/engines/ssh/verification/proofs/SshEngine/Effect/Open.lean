import SshEngine.Effect.Output

/-! # State before either identification -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)

namespace SshEngine.StrictRun

variable {B W A N M : Type}

structure Opening (s : engine.Ssh B W A N M) : Prop where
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

private theorem pass {P : Prop} [Decidable P] {α : Type} {r : Result (Option α)} {s : α}
    (h : (if P then ok none else r) = ok (some s)) : ¬ P ∧ r = ok (some s) := by
  split at h
  · cases Result.ok.injEq.mp h
  · exact ⟨by assumption, h⟩

private theorem yes {P : Prop} [Decidable P] {α : Type} {r : Result (Option α)} {s : α}
    (h : (if P then r else ok none) = ok (some s)) : P ∧ r = ok (some s) := by
  split at h
  · exact ⟨by assumption, h⟩
  · cases Result.ok.injEq.mp h

theorem opening {buf : world.Bytes B} {w : world.World W B N M} {a : world.Accounts A B}
    {now settings services store} {s : engine.Ssh B W A N M}
    (call : engine.Ssh.new buf w a now settings services store = ok (some s)) :
    Opening s := by
  rw [engine.Ssh.new] at call
  iterate 4
    obtain ⟨_, call⟩ := pass call
  obtain ⟨_, _, call⟩ := bind_ok_inv call
  iterate 9
    obtain ⟨_, call⟩ := pass call
  obtain ⟨_, _, call⟩ := bind_ok_inv call
  obtain ⟨_, call⟩ := yes call
  iterate 3 rw [lift, bind_ok] at call
  obtain ⟨_, output, call⟩ := bind_ok_inv call
  iterate 2 obtain ⟨_, _, call⟩ := bind_ok_inv call
  obtain ⟨_, ready, call⟩ := bind_ok_inv call
  obtain ⟨_, inbox, call⟩ := bind_ok_inv call
  obtain ⟨_, arrivals, call⟩ := bind_ok_inv call
  iterate 7 obtain ⟨_, _, call⟩ := bind_ok_inv call
  cases Option.some.inj (Result.ok.injEq.mp call)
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
