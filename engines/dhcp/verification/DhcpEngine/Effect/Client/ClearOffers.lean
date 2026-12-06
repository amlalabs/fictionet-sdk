import FictionetEngineDhcp.Groups.Client_clear_offers_loop
import DhcpEngine.Effect.Result

/-! # `Client::clear_offers`, the one place proofs read it

Form: one outcome, `clear_offers_eq`, since the call always answers.

`clear_offers` empties every slot of the offer table (`clear_offers_loop`)
and sets the offer count to zero; every other field stays. The private
lemmas below are the only proofs that unfold `Client.clear_offers` or name
its loop; `clear_offers_eq` is read from them. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEngineSend

variable {B M V D W S : Type _}

open DhcpEffect (ok_of_spec)

private theorem clear_offers_loop_spec_aux
     {OFFERS OUT : Usize} :
    ∀ (n : Nat) (self : Client B M V D W S OFFERS OUT) (i : Usize)
      (hi : i.val ≤ OFFERS.val),
      OFFERS.val - i.val = n →
      (∀ j (hj : j < i.val), self.offers.val[j]'(by rw [self.offers.property]; omega) = none) →
      ∃ offers',
        Client.clear_offers_loop self i = ok { self with offers := offers' } ∧
        ∀ j (hj : j < offers'.val.length), offers'.val[j] = none := by
  intro n
  induction n with
  | zero =>
    intro self i hi hdiff hprev
    have heq : i.val = OFFERS.val := by omega
    rw [Client.clear_offers_loop]
    have hnotlt : ¬ (i < OFFERS) := by
      simp only [UScalar.lt_equiv]
      omega
    simp only [hnotlt, ↓reduceIte]
    refine ⟨self.offers, rfl, ?_⟩
    intro j hj
    have hj_lt : j < i.val := by rw [self.offers.property] at hj; omega
    exact hprev j hj_lt
  | succ k ih =>
    intro self i hi hdiff hprev
    have hlt_nat : i.val < OFFERS.val := by omega
    have hlt : i < OFFERS := by simpa [UScalar.lt_equiv] using hlt_nat
    have hlt_arr : i.val < self.offers.val.length := by rw [self.offers.property]; exact hlt_nat
    have hidx : Array.index_usize self.offers i = ok (self.offers.val[i.val]'hlt_arr) := by
      simp [Array.index_usize, List.getElem?_eq_getElem hlt_arr]
    have h1 : (1#usize).val = 1 := rfl
    obtain ⟨i1, hi1_eq, hi1_val⟩ :=
      ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi1_nat : i1.val = i.val + 1 := by omega
    let offers1 : Array (Option (Offer B)) OFFERS := self.offers.set i none
    rw [Client.clear_offers_loop]
    simp only [hlt, ↓reduceIte, Array.index_mut_usize, hidx, bind_tc_ok, bind_ok,
      core.option.Option.take, hi1_eq]
    have hprev1 :
        ∀ j (hj : j < i1.val),
          offers1.val[j]'(by rw [offers1.property]; omega) = none := by
      intro j hj
      by_cases hji : j = i.val
      · subst hji
        simp [offers1]
      · have hjlt : j < i.val := by omega
        simp [offers1, List.getElem_set_ne (Ne.symm hji), hprev j hjlt]
    exact ih { self with offers := offers1 } i1 (by omega) (by omega) hprev1

/-- `Client.clear_offers` always succeeds, zeroes all offer slots and
`offer_count`, and leaves every other field of `self` unchanged. -/
private theorem clear_offers_spec
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    ∃ offers',
      Client.clear_offers coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self =
        ok { self with offers := offers', offer_count := 0#usize } ∧
      ∀ j (hj : j < offers'.val.length), offers'.val[j] = none := by
  unfold Client.clear_offers
  obtain ⟨offers', hloop, hnone⟩ :=
    clear_offers_loop_spec_aux OFFERS.val self 0#usize (Nat.zero_le _) (Nat.sub_zero _)
      (fun j hj => absurd hj (Nat.not_lt_zero j))
  refine ⟨offers', ?_, hnone⟩
  rw [hloop, bind_ok]

/-- The effect lemma of `Client::clear_offers`: every offer slot empty, the
count zero. -/
theorem clear_offers_eq
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    Client.clear_offers coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self =
      ok { self with offers := Array.repeat OFFERS none, offer_count := 0#usize } := by
  obtain ⟨offers', h, hnone⟩ :=
    clear_offers_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self
  have he : offers' = Array.repeat OFFERS none := by
    apply Aeneas.Std.Array.ext
    rw [Aeneas.Std.Array.repeat_val]
    apply List.ext_getElem
    · rw [offers'.property, List.length_replicate]
    · intro j h1 _
      rw [hnone j h1, List.getElem_replicate]
  rw [h, he]

end DhcpEngineSend
