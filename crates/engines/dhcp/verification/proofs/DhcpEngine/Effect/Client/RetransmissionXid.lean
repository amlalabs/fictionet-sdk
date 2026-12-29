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

variable {B M O Q V W S E : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- A run of `Client::retransmission_xid`. -/
inductive RetransmissionXidRun (c : Client B M O Q V W S) (entropy : E) : U32 → Prop
  | reuse (policy : c.config.new_identifier_on_retry = false) :
      RetransmissionXidRun c entropy c.xid
  | random {x : U32} (policy : c.config.new_identifier_on_retry = true)
      (random : c.config.sequential_identifiers = false)
      (word : EInst.word entropy c.entropy_index = ok x) : RetransmissionXidRun c entropy x
  | sequential (policy : c.config.new_identifier_on_retry = true)
      (sequential : c.config.sequential_identifiers = true) :
      RetransmissionXidRun c entropy (core.num.U32.wrapping_add c.xid 1#u32)

/-- The effect lemma of `Client::retransmission_xid`. -/
theorem retransmission_xid_effect (c : Client B M O Q V W S) (entropy : E) (x : U32) :
    Client.retransmission_xid asRef cl inst EInst c entropy = ok x ↔
      RetransmissionXidRun EInst c entropy x := by
  unfold Client.retransmission_xid
  constructor
  · intro h
    cases hp : c.config.new_identifier_on_retry <;> simp only [hp] at h
    case false => rw [← ok_inj h]; exact .reuse hp
    case true =>
      cases hs : c.config.sequential_identifiers <;> simp only [hs] at h
      case false => exact .random hp hs h
      case true => rw [← ok_inj h]; exact .sequential hp hs
  · intro run
    cases run with
    | reuse hp => simp [hp]
    | random hp hs hw => simpa [hp, hs] using hw
    | sequential hp hs => simp [hp, hs]

end DhcpEffect
