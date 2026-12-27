import FictionetEngineDhcp.Groups.Client_transaction_sequence
import DhcpEngine.Effect.Result
import DhcpEngine.Effect.Client.TransactionSequence
import FictionetEngineDhcp.Groups.Client_select_xid

/-! # `Client::select_xid`, the one place proofs read it

Form: Run + iff (`SelectXidRun`, `select_xid_effect`).

`select_xid` picks the next 'xid': the one after the last it picked when
`transaction_sequence` names one, else the entropy source's word at the
client's index. It records the pick and moves the index one word on.
`select_xid_effect` states a run as `SelectXidRun`; it is the only proof
that unfolds `Client.select_xid`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A run of `Client::select_xid`: the 'xid' picked and the client after. -/
inductive SelectXidRun (c : Client B M V D W S OFFERS OUT) (entropy : E) :
    U32 → Client B M V D W S OFFERS OUT → Prop
  /-- No identifier to follow: the entropy word at the index. -/
  | word {xid : U32} {index : U64}
      (seq : Client.transaction_sequence asRef cl inst c = ok none)
      (word : EInst.word entropy c.entropy_index = ok xid)
      (index_val : index.val = c.entropy_index.val + 1) :
      SelectXidRun c entropy xid { c with last_xid := some xid, entropy_index := index }
  /-- The one after the identifier `transaction_sequence` names. -/
  | next {prev : U32} {index : U64}
      (seq : Client.transaction_sequence asRef cl inst c = ok (some prev))
      (index_val : index.val = c.entropy_index.val + 1) :
      SelectXidRun c entropy (U32.wrapping_add prev 1#u32)
        { c with last_xid := some (U32.wrapping_add prev 1#u32), entropy_index := index }

/-- The effect lemma of `Client::select_xid`. -/
theorem select_xid_effect (c : Client B M V D W S OFFERS OUT) (entropy : E) (xid : U32)
    (c' : Client B M V D W S OFFERS OUT) :
    Client.select_xid asRef cl inst EInst c entropy = ok (xid, c') ↔
      SelectXidRun asRef cl inst EInst c entropy xid c' := by
  have h1 : (1#u64).val = 1 := rfl
  constructor
  · intro h
    unfold Client.select_xid at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨s1, x1⟩, hm, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
    have hv := add_val hi
    cases o with
    | none =>
      obtain ⟨w, hw, hm⟩ := bind_eq_ok.mp hm
      simp only [Result.ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .word ho hw (by omega)
    | some prev =>
      obtain ⟨w, hw, hm⟩ := bind_eq_ok.mp hm
      simp only [Result.ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have hlift : lift (core.num.U32.wrapping_add prev 1#u32) =
          ok (U32.wrapping_add prev 1#u32) := rfl
      rw [hlift] at hw
      obtain rfl := ok_inj hw
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .next ho (by omega)
  · intro r
    cases r with
    | @word x index seq hw hidx =>
      unfold Client.select_xid
      simp only [seq, hw, bind_ok, uncurry_apply_pair]
      rw [(u64_add_iff c.entropy_index 1#u64 index).mpr (by omega), bind_ok]
    | @next prev index seq hidx =>
      have hlift : lift (core.num.U32.wrapping_add prev 1#u32) =
          ok (U32.wrapping_add prev 1#u32) := rfl
      unfold Client.select_xid
      simp only [seq, hlift, bind_ok, uncurry_apply_pair]
      rw [(u64_add_iff c.entropy_index 1#u64 index).mpr (by omega), bind_ok]

/-- A `select_xid` that answered `ok`, read back: the client records the
pick and moves one word on; the pick is the entropy word when no
identifier is followed, else the one after the last picked with sequential
identifiers. -/
theorem select_xid_reads {c c' : Client B M V D W S OFFERS OUT} {entropy : E} {xid : U32}
    (h : Client.select_xid asRef cl inst EInst c entropy = ok (xid, c')) :
    ∃ ei, c' = { c with last_xid := some xid, entropy_index := ei } ∧
      ei.val = c.entropy_index.val + 1 ∧
      ((c.config.transaction_identifiers ≠ .Sequential ∨ c.last_xid = none) ∧
          EInst.word entropy c.entropy_index = ok xid ∨
        (c.config.transaction_identifiers = .Sequential ∧
          ∃ prev, c.last_xid = some prev ∧ xid = U32.wrapping_add prev 1#u32)) := by
  cases (select_xid_effect asRef cl inst EInst c entropy xid c').mp h with
  | @word x index seq hw hidx =>
    rw [DhcpEngineSend.transaction_sequence_eq] at seq
    refine ⟨index, rfl, hidx, Or.inl ⟨?_, hw⟩⟩
    cases hp : c.config.transaction_identifiers
    · exact Or.inl (by simp)
    · rw [hp] at seq; exact Or.inr (ok_inj seq)
    · exact Or.inl (by simp)
  | @next prev index seq hidx =>
    rw [DhcpEngineSend.transaction_sequence_eq] at seq
    refine ⟨index, rfl, hidx, Or.inr ?_⟩
    cases hp : c.config.transaction_identifiers
    · rw [hp] at seq; exact absurd (ok_inj seq) (by simp)
    · rw [hp] at seq; exact ⟨rfl, prev, ok_inj seq, rfl⟩
    · rw [hp] at seq; exact absurd (ok_inj seq) (by simp)

end DhcpEffect
