import FictionetEngineDhcp.Groups.Client_retransmission_xid
import DhcpEngine.Effect.Result

/-! # `Client::retransmission_xid`, the one place proofs read it

Form: Run + iff (`RetransmissionXidRun`, `retransmission_xid_effect`).

The 'xid' of a retransmission, by the configured policy: the outstanding
one, the entropy word at the index, or the next sequential one.
`retransmission_xid_effect` is the only proof that unfolds
`Client.retransmission_xid`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A run of `Client::retransmission_xid`. -/
inductive RetransmissionXidRun (c : Client B M V D W S OFFERS OUT) (entropy : E) : U32 → Prop
  | reuse (policy : c.config.retransmission_identifiers = .Reuse) :
      RetransmissionXidRun c entropy c.xid
  | random {x : U32} (policy : c.config.retransmission_identifiers = .Random)
      (word : EInst.word entropy c.entropy_index = ok x) : RetransmissionXidRun c entropy x
  | sequential (policy : c.config.retransmission_identifiers = .Sequential) :
      RetransmissionXidRun c entropy (core.num.U32.wrapping_add c.xid 1#u32)

/-- The effect lemma of `Client::retransmission_xid`. -/
theorem retransmission_xid_effect (c : Client B M V D W S OFFERS OUT) (entropy : E) (x : U32) :
    Client.retransmission_xid asRef cl inst EInst c entropy = ok x ↔
      RetransmissionXidRun EInst c entropy x := by
  unfold Client.retransmission_xid
  constructor
  · intro h
    cases hp : c.config.retransmission_identifiers <;> rw [hp] at h
    case Random => exact .random hp h
    case Sequential => rw [← ok_inj h]; exact .sequential hp
    case Reuse => rw [← ok_inj h]; exact .reuse hp
  · intro run
    cases run with
    | reuse hp => rw [hp]
    | random hp hw => rw [hp]; exact hw
    | sequential hp => rw [hp]

end DhcpEffect
