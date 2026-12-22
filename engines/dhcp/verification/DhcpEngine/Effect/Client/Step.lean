import FictionetEngineDhcp.Groups.Client_drain
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_drain_step
import FictionetEngineDhcp.Groups.Client_step

/-! # `Client::step`, the one place proofs read it

Form: Run + iff (`StepRun`, `step_effect`).

`step` runs one action: a tick (`Client.tick`), a received message
(`Client.receive_step`), a probe result (`Client.probe`), a command
(`Client.command`) or a drain (`Client.drain_step`), and turns the answer
into an observation. `step_effect` states a run as `StepRun`, one
constructor per action and answer. It is the only proof that unfolds
`Client.step`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A run of `Client::step`: one constructor per action and answer. -/
inductive StepRun (c : Client B M V D W S OFFERS OUT) (entropy : E) :
    Action B → Observation B × Client B M V D W S OFFERS OUT → Prop
  | ticked {ms : U64} {c₁ : Client B M V D W S OFFERS OUT}
      (tick : Client.tick asRef cl inst EInst c entropy ms = ok (true, c₁)) :
      StepRun c entropy (.Tick ms) (.Consumed, c₁)
  | tick_refused {ms : U64} {c₁ : Client B M V D W S OFFERS OUT}
      (tick : Client.tick asRef cl inst EInst c entropy ms = ok (false, c₁)) :
      StepRun c entropy (.Tick ms) (.Refused, c₁)
  | received {m : Received B} {r : Observation B × Client B M V D W S OFFERS OUT}
      (receive : Client.receive_step asRef cl inst EInst c entropy m = ok r) :
      StepRun c entropy (.Receive m) r
  | probed {addr : U32} {pr : ProbeResult} {c₁ : Client B M V D W S OFFERS OUT}
      (probe : Client.probe asRef cl inst EInst c entropy addr pr = ok (.Consumed, c₁)) :
      StepRun c entropy (.Probe addr pr) (.Consumed, c₁)
  | probe_busy {addr : U32} {pr : ProbeResult} {c₁ : Client B M V D W S OFFERS OUT}
      (probe : Client.probe asRef cl inst EInst c entropy addr pr = ok (.Busy, c₁)) :
      StepRun c entropy (.Probe addr pr) (.Blocked none, c₁)
  | probe_refused {addr : U32} {pr : ProbeResult} {c₁ : Client B M V D W S OFFERS OUT}
      (probe : Client.probe asRef cl inst EInst c entropy addr pr = ok (.Refused, c₁)) :
      StepRun c entropy (.Probe addr pr) (.Refused, c₁)
  | commanded {cmd : Command B} {c₁ : Client B M V D W S OFFERS OUT}
      (command : Client.command asRef cl inst EInst c entropy cmd = ok (.Consumed, c₁)) :
      StepRun c entropy (.Command cmd) (.Consumed, c₁)
  | command_busy {cmd : Command B} {c₁ : Client B M V D W S OFFERS OUT}
      (command : Client.command asRef cl inst EInst c entropy cmd = ok (.Busy, c₁)) :
      StepRun c entropy (.Command cmd) (.Busy, c₁)
  | command_refused {cmd : Command B} {c₁ : Client B M V D W S OFFERS OUT}
      (command : Client.command asRef cl inst EInst c entropy cmd = ok (.Refused, c₁)) :
      StepRun c entropy (.Command cmd) (.Refused, c₁)
  | drained {r : Observation B × Client B M V D W S OFFERS OUT}
      (drain : Client.drain_step asRef cl inst EInst c entropy = ok r) :
      StepRun c entropy .Drain r

/-- The effect lemma of `Client::step`. -/
theorem step_effect (c : Client B M V D W S OFFERS OUT) (entropy : E) (a : Action B)
    (r : Observation B × Client B M V D W S OFFERS OUT) :
    Client.step asRef cl inst EInst c entropy a = ok r ↔
      StepRun asRef cl inst EInst c entropy a r := by
  unfold Client.step
  constructor
  · intro h
    cases a with
    | Tick ms =>
      obtain ⟨⟨b, c₁⟩, ht, h⟩ := bind_eq_ok.mp h
      cases b
      · rw [← ok_inj h]
        exact .tick_refused ht
      · rw [← ok_inj h]
        exact .ticked ht
    | Receive m => exact .received h
    | Probe addr pr =>
      obtain ⟨⟨ans, c₁⟩, hp, h⟩ := bind_eq_ok.mp h
      cases ans with
      | Consumed => rw [← ok_inj h]; exact .probed hp
      | Busy => rw [← ok_inj h]; exact .probe_busy hp
      | Refused => rw [← ok_inj h]; exact .probe_refused hp
    | Command cmd =>
      obtain ⟨⟨ans, c₁⟩, hc, h⟩ := bind_eq_ok.mp h
      cases ans with
      | Consumed => rw [← ok_inj h]; exact .commanded hc
      | Busy => rw [← ok_inj h]; exact .command_busy hc
      | Refused => rw [← ok_inj h]; exact .command_refused hc
    | Drain => exact .drained h
  · intro run
    cases run with
    | ticked ht => exact bind_eq_ok.mpr ⟨_, ht, rfl⟩
    | tick_refused ht => exact bind_eq_ok.mpr ⟨_, ht, rfl⟩
    | received hr => exact hr
    | probed hp => exact bind_eq_ok.mpr ⟨_, hp, rfl⟩
    | probe_busy hp => exact bind_eq_ok.mpr ⟨_, hp, rfl⟩
    | probe_refused hp => exact bind_eq_ok.mpr ⟨_, hp, rfl⟩
    | commanded hc => exact bind_eq_ok.mpr ⟨_, hc, rfl⟩
    | command_busy hc => exact bind_eq_ok.mpr ⟨_, hc, rfl⟩
    | command_refused hc => exact bind_eq_ok.mpr ⟨_, hc, rfl⟩
    | drained hd => exact hd

end DhcpEffect
