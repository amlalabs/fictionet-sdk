import FictionetEngineDhcp.Groups.Client_first_acceptable_loop
import DhcpEngine.Effect.Result

/-! # `Client::first_acceptable` and its loop, the one place proofs read them

Form: Run + iff (`FirstAcceptableRun`, `first_acceptable_effect`).

`first_acceptable` scans the offer rows below `offer_count` from row 0 and
answers the first row holding an acceptable offer, or `OFFERS` when there is
none (`FirstAcceptableRun`, one constructor per row's outcome).
`first_acceptable_effect` states a run. These are the only proofs that
unfold `Client.first_acceptable` and `Client.first_acceptable_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A run of the scan from row `i`, answering `found` when it reaches
`count`. -/
inductive FirstAcceptableRun (a : Array (Option (Offer B)) OFFERS) (count : Usize) :
    Usize → Usize → Usize → Prop
  | done {found i : Usize} (stop : ¬ i < count) : FirstAcceptableRun a count found i found
  | taken {found i r : Usize} {o : Offer B} (more : i < count)
      (row : Array.index_usize a i = ok (some o)) (acceptable : o.acceptable = true)
      (rest : FirstAcceptableRun a count i count r) : FirstAcceptableRun a count found i r
  | empty {found i i₁ r : Usize} (more : i < count) (row : Array.index_usize a i = ok none)
      (next : i + 1#usize = ok i₁) (rest : FirstAcceptableRun a count found i₁ r) :
      FirstAcceptableRun a count found i r
  | refused {found i i₁ r : Usize} {o : Offer B} (more : i < count)
      (row : Array.index_usize a i = ok (some o)) (acceptable : o.acceptable = false)
      (next : i + 1#usize = ok i₁) (rest : FirstAcceptableRun a count found i₁ r) :
      FirstAcceptableRun a count found i r

private theorem to_run (a : Array (Option (Offer B)) OFFERS) (count : Usize) :
    ∀ (n : Nat) (found i r : Usize), count.val - i.val = n →
      Client.first_acceptable_loop a count found i = ok r →
      FirstAcceptableRun a count found i r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro found i r hn h
    rw [Client.first_acceptable_loop] at h
    by_cases hlt : i < count
    · have hilt : i.val < count.val := (UScalar.lt_equiv _ _).1 hlt
      simp only [hlt, ↓reduceIte] at h
      obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
      cases o with
      | none =>
        obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
        obtain rfl := ok_inj hb
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨i₁, hi, h⟩ := bind_eq_ok.mp h
        have hv := add_val hi
        have h1 : (1#usize).val = 1 := rfl
        exact .empty hlt ho hi (ih _ (by omega) _ _ _ rfl h)
      | some o1 =>
        obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
        obtain rfl := ok_inj hb
        cases hacc : o1.acceptable with
        | true =>
          rw [hacc] at h
          simp only [↓reduceIte] at h
          exact .taken hlt ho hacc (ih _ (by omega) _ _ _ rfl h)
        | false =>
          rw [hacc] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨i₁, hi, h⟩ := bind_eq_ok.mp h
          have hv := add_val hi
          have h1 : (1#usize).val = 1 := rfl
          exact .refused hlt ho hacc hi (ih _ (by omega) _ _ _ rfl h)
    · simp only [hlt, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .done hlt

private theorem of_run {a : Array (Option (Offer B)) OFFERS} {count found i r : Usize}
    (run : FirstAcceptableRun a count found i r) :
    Client.first_acceptable_loop a count found i = ok r := by
  induction run with
  | done hs =>
    rw [Client.first_acceptable_loop]
    simp only [hs, ↓reduceIte]
  | taken hm ho hacc _ ih =>
    rw [Client.first_acceptable_loop]
    simp only [hm, ↓reduceIte]
    refine bind_eq_ok.mpr ⟨_, ho, ?_⟩
    simp only [hacc, bind_ok, ↓reduceIte]
    exact ih
  | empty hm ho hi _ ih =>
    rw [Client.first_acceptable_loop]
    simp only [hm, ↓reduceIte]
    refine bind_eq_ok.mpr ⟨_, ho, ?_⟩
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact bind_eq_ok.mpr ⟨_, hi, ih⟩
  | refused hm ho hacc hi _ ih =>
    rw [Client.first_acceptable_loop]
    simp only [hm, ↓reduceIte]
    refine bind_eq_ok.mpr ⟨_, ho, ?_⟩
    simp only [hacc, bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact bind_eq_ok.mpr ⟨_, hi, ih⟩

/-- The effect lemma of `Client::first_acceptable`: a scan of the rows
below `offer_count` from row 0, answering `OFFERS` when none is acceptable. -/
theorem first_acceptable_effect (c : Client B M V D W S OFFERS OUT) (r : Usize) :
    Client.first_acceptable asRef cl inst c = ok r ↔
      FirstAcceptableRun c.offers c.offer_count OFFERS 0#usize r := by
  unfold Client.first_acceptable
  exact ⟨to_run c.offers c.offer_count _ OFFERS 0#usize r rfl, of_run⟩

end DhcpEffect
