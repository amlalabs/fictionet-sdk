import FictionetEngineDhcp.Groups.Client_transaction_sequence
import DhcpEngine.Effect.Client.SelectXid
import FictionetEngineDhcp.Groups.Client_new_transaction
import FictionetEngineDhcp.Groups.Client_select_xid

/-! # `Client::new_transaction`, the one place proofs read it

Form: Run + iff (`NewTransactionRun`, `new_transaction_effect`).

`new_transaction` picks a new 'xid' (`Client.select_xid`) and starts its
exchange: one try, the request counted from now.
`new_transaction_effect` is the only proof that unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A run of `Client::new_transaction`: the 'xid' `select_xid` picked and
the client it left, with the exchange started. -/
inductive NewTransactionRun (c : Client B M V D W S OFFERS OUT) (entropy : E) :
    Client B M V D W S OFFERS OUT → Prop
  | run {xid : U32} {c1 : Client B M V D W S OFFERS OUT}
      (select : Client.select_xid asRef cl inst EInst c entropy = ok (xid, c1)) :
      NewTransactionRun c entropy { c1 with xid := xid, tries := 1#u64, request_at := c1.now }

/-- The effect lemma of `Client::new_transaction`. -/
theorem new_transaction_effect (c : Client B M V D W S OFFERS OUT) (entropy : E)
    (c' : Client B M V D W S OFFERS OUT) :
    Client.new_transaction asRef cl inst EInst c entropy = ok c' ↔
      NewTransactionRun asRef cl inst EInst c entropy c' := by
  constructor
  · intro h
    unfold Client.new_transaction at h
    obtain ⟨⟨x, c1⟩, hs, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    rw [← ok_inj h]
    exact .run hs
  · intro r
    cases r with
    | run select =>
      unfold Client.new_transaction
      rw [select, bind_ok]
      rfl

/-- A `new_transaction` that answered `ok`, read back: the client records
the pick, one try, the request from now, one word on; the pick as
`select_xid_reads` reads it. -/
theorem new_transaction_reads {c c' : Client B M V D W S OFFERS OUT} {entropy : E}
    (h : Client.new_transaction asRef cl inst EInst c entropy = ok c') :
    ∃ x ei, c' = { c with
        xid := x, last_xid := some x, entropy_index := ei, tries := 1#u64,
        request_at := c.now } ∧
      ei.val = c.entropy_index.val + 1 ∧
      ((c.config.transaction_identifiers ≠ .Sequential ∨ c.last_xid = none) ∧
          EInst.word entropy c.entropy_index = ok x ∨
        (c.config.transaction_identifiers = .Sequential ∧
          ∃ prev, c.last_xid = some prev ∧ x = U32.wrapping_add prev 1#u32)) := by
  cases (new_transaction_effect asRef cl inst EInst c entropy c').mp h with
  | @run x c1 select =>
    obtain ⟨ei, rfl, hei, hx⟩ := select_xid_reads asRef cl inst EInst select
    exact ⟨x, ei, rfl, ⟨hei, hx⟩⟩

end DhcpEffect
