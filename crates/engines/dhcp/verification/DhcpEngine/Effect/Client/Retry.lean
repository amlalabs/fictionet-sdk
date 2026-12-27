import FictionetEngineDhcp.Groups.Client_renewal_origin
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_retry
import FictionetEngineDhcp.Groups.Client_retry_request_at

/-! # `Client::retry`, the one place proofs read it

Form: Run + iff (`RetryRun`, `retry_effect`).

A retransmission: its 'xid' (`Client.retransmission_xid`), the entropy
words that took (`Client.retransmission_draws`), one more try, the known
server marked tried, the request time (`Client.retry_request_at`), then the
send (`Client.retry_send`). `retry_effect` states a run as `RetryRun`. It
is the only proof that unfolds `Client.retry`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A run of `Client::retry`. -/
inductive RetryRun (c : Client B M V D W S OFFERS OUT) (entropy : E) :
    Client B M V D W S OFFERS OUT → Prop
  | run {x : U32} {used i request index : U64} {c' : Client B M V D W S OFFERS OUT}
      (xid : Client.retransmission_xid asRef cl inst EInst c entropy = ok x)
      (draws : Client.retransmission_draws asRef cl inst c = ok used)
      (tries : i.val = c.tries.val + 1)
      (request_at : Client.retry_request_at asRef cl inst
        { c with xid := x, last_xid := some x, tries := i, known_tried := true } c.xid =
        ok request)
      (index_val : index.val = c.entropy_index.val + used.val)
      (send : Client.retry_send asRef cl inst EInst
        { c with xid := x, last_xid := some x, entropy_index := index, tries := i,
                 request_at := request, known_tried := true } entropy c.xid = ok c') :
      RetryRun c entropy c'

/-- The effect lemma of `Client::retry`. -/
theorem retry_effect (c : Client B M V D W S OFFERS OUT) (entropy : E)
    (c' : Client B M V D W S OFFERS OUT) :
    Client.retry asRef cl inst EInst c entropy = ok c' ↔
      RetryRun asRef cl inst EInst c entropy c' := by
  unfold Client.retry
  constructor
  · intro h
    obtain ⟨x, hx, h⟩ := bind_eq_ok.mp h
    obtain ⟨used, hu, h⟩ := bind_eq_ok.mp h
    obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
    have v1 := add_val hi
    have v2 := add_val hi2
    exact .run hx hu (by rw [v1]; rfl) hi1 v2 h
  · intro run
    cases run with
    | run hx hu hti hi1 hi2 h =>
      rw [hx, bind_ok, hu, bind_ok, (u64_add_iff _ _ _).mpr (by rw [hti]; rfl), bind_ok, hi1,
        bind_ok, (u64_add_iff _ _ _).mpr hi2, bind_ok, h]

end DhcpEffect
