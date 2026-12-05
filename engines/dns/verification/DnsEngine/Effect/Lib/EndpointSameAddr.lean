import FictionetEngineDns
import DnsEngine.Effect.Lib.EndpointOctets

/-! # `Endpoint::same_addr`, the one place proofs read it

`same_addr` compares two endpoints' addresses: the same family and the same
address octets (the first 4, or 16 for IPv6). Its value is
`endpointSameAddr`: whether the two endpoints' address octets
(`endpointAddrOctets`, the octets the family uses) are equal, which holds
only within one family since the families use different counts.
`endpoint_same_addr_eq` is the only proof that unfolds `Endpoint.same_addr`
or names its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

/-- The address octets an endpoint uses: the first 4, or 16 for IPv6. -/
def endpointAddrOctets (e : Endpoint) : List U8 := e.addr.val.take (endpointOctetCount e)

/-- Whether two endpoints have the same address (family and octets). -/
def endpointSameAddr (a b : Endpoint) : Bool :=
  decide (endpointAddrOctets a = endpointAddrOctets b)

theorem endpointAddrOctets_length (e : Endpoint) :
    (endpointAddrOctets e).length = endpointOctetCount e := by
  have h16 : e.addr.val.length = 16 := e.addr.property
  have hle := endpointOctetCount_le e
  unfold endpointAddrOctets
  rw [List.length_take, h16]; omega

private theorem endpoint_same_addr_index (a : Array U8 16#usize) (i : Usize) (h : i.val < 16) :
    Array.index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact h)) := by
  simp [Array.index_usize, Slice.index_usize,
    List.getElem?_eq_getElem (by rw [a.property]; exact h : i.val < a.val.length)]

/-- The loop of `same_addr`: from `at_` to `count`, it compares the two
address arrays' octets. -/
private theorem endpoint_same_addr_loop_eq (a b : Array U8 16#usize) (count : Usize)
    (hc : count.val ≤ 16) :
    ∀ (k : Nat) (at_ : Usize), at_.val + k = count.val →
      Endpoint.same_addr_loop a b count at_ =
        ok (decide ((a.val.take count.val).drop at_.val = (b.val.take count.val).drop at_.val)) := by
  have ha16 : a.val.length = 16 := a.property
  have hb16 : b.val.length = 16 := b.property
  intro k
  induction k with
  | zero =>
    intro at_ hk
    have hge : ¬ (at_ < count) := by scalar_tac
    have hda : (a.val.take count.val).drop at_.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; omega
    have hdb : (b.val.take count.val).drop at_.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; omega
    unfold Endpoint.same_addr_loop
    simp [hge, hda, hdb]
  | succ k ih =>
    intro at_ hk
    have hlt : at_ < count := by scalar_tac
    have hlt16 : at_.val < 16 := by scalar_tac
    have hca : at_.val < (a.val.take count.val).length := by rw [List.length_take]; omega
    have hcb : at_.val < (b.val.take count.val).length := by rw [List.length_take]; omega
    rw [List.drop_eq_getElem_cons hca, List.drop_eq_getElem_cons hcb]
    simp only [List.getElem_take]
    obtain ⟨at1, hat1, hat1v⟩ : ∃ at1 : Usize, at_ + 1#usize = ok at1 ∧ at1.val = at_.val + 1 := by
      have hs := UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac)
      revert hs
      cases at_ + 1#usize <;> simp_all
    have hr := ih at1 (by omega)
    rw [hat1v] at hr
    by_cases heq : a.val[at_.val]'(by omega) = b.val[at_.val]'(by omega)
    · unfold Endpoint.same_addr_loop
      simp [hlt, endpoint_same_addr_index a at_ hlt16, endpoint_same_addr_index b at_ hlt16,
        heq, hat1, hr]
    · have hneq : (a.val[at_.val]'(by omega)).val ≠ (b.val[at_.val]'(by omega)).val :=
        fun h => heq (UScalar.eq_of_val_eq h)
      unfold Endpoint.same_addr_loop
      simp [hlt, endpoint_same_addr_index a at_ hlt16, endpoint_same_addr_index b at_ hlt16,
        hneq, heq]

/-- The effect lemma of `Endpoint::same_addr`. -/
theorem endpoint_same_addr_eq (a b : Endpoint) :
    Endpoint.same_addr a b = ok (endpointSameAddr a b) := by
  by_cases hw : a.wide = b.wide
  · have hc : (endpointOctets a).val ≤ 16 := by
      rw [endpointOctets_val]; exact endpointOctetCount_le a
    have hr := endpoint_same_addr_loop_eq a.addr b.addr (endpointOctets a) hc
      (endpointOctets a).val 0#usize (by simp)
    have hcount : endpointOctetCount b = endpointOctetCount a := by
      unfold endpointOctetCount; rw [hw]
    unfold Endpoint.same_addr
    simp only [hw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, endpoint_octets_eq,
      bind_ok, hr]
    unfold endpointSameAddr endpointAddrOctets
    rw [endpointOctets_val, hcount]
    simp
  · have hne : endpointSameAddr a b = false := by
      unfold endpointSameAddr
      apply decide_eq_false
      intro h
      have hl := congrArg List.length h
      rw [endpointAddrOctets_length, endpointAddrOctets_length] at hl
      unfold endpointOctetCount at hl
      cases ha : a.wide <;> cases hb : b.wide <;> simp [ha, hb] at hw hl
    have hbne : (a.wide != b.wide) = true := by simpa [bne_iff_ne] using hw
    unfold Endpoint.same_addr
    simp only [hbne, ↓reduceIte, hne]

theorem endpointSameAddr_iff (a b : Endpoint) :
    endpointSameAddr a b = true ↔ endpointAddrOctets a = endpointAddrOctets b := by
  unfold endpointSameAddr; simp

/-- Endpoints with the same address are of one family. -/
theorem endpointSameAddr_wide {a b : Endpoint} (h : endpointSameAddr a b = true) :
    a.wide = b.wide := by
  have hl := congrArg List.length ((endpointSameAddr_iff a b).mp h)
  rw [endpointAddrOctets_length, endpointAddrOctets_length] at hl
  unfold endpointOctetCount at hl
  cases ha : a.wide <;> cases hb : b.wide <;> simp [ha, hb] at hl ⊢

theorem endpointSameAddr_self (e : Endpoint) : endpointSameAddr e e = true := by
  unfold endpointSameAddr; simp

theorem endpointSameAddr_comm (a b : Endpoint) : endpointSameAddr a b = endpointSameAddr b a := by
  unfold endpointSameAddr
  by_cases h : endpointAddrOctets a = endpointAddrOctets b
  · simp [h]
  · simp [h, Ne.symm h]

end DnsEffect.Lib
