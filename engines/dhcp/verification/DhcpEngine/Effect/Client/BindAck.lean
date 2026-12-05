import FictionetEngineDhcp.Groups.Client_bind_ack
import DhcpEngine.Effect.Result

/-! # `Client::bind_ack`, the one place proofs read it

Form: Run + iff (`BindAckRun`, `bind_ack_effect`).

`bind_ack` binds the acknowledged lease: BOUND, the lease held, no
candidate and no timer running, and the configuration notice queued
(`Client.notice` of a clone of the lease's configuration). `bind_ack_effect`
states a run as `BindAckRun`. It is the only proof that unfolds
`Client.bind_ack`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A run of `Client::bind_ack`. -/
inductive BindAckRun (c : Client B M V D W S OFFERS OUT) (l : Lease B) :
    Client B M V D W S OFFERS OUT → Prop
  | run {conf : Configuration B} {c' : Client B M V D W S OFFERS OUT}
      (clone : Configuration.Insts.CoreCloneClone.clone cl l.configuration = ok conf)
      (notice : Client.notice asRef cl inst
        { c with next_at := none, phase := .Bound, lease := some l, candidate := none }
        (.Initialized conf) = ok c') :
      BindAckRun c l c'

/-- The effect lemma of `Client::bind_ack`. -/
theorem bind_ack_effect (c c' : Client B M V D W S OFFERS OUT) (l : Lease B) :
    Client.bind_ack asRef cl inst c l = ok c' ↔ BindAckRun asRef cl inst c l c' := by
  unfold Client.bind_ack
  constructor
  · intro h
    obtain ⟨conf, hc, h⟩ := bind_eq_ok.mp h
    exact .run hc h
  · intro run
    cases run with
    | run hc hn => exact bind_eq_ok.mpr ⟨_, hc, hn⟩

end DhcpEffect
