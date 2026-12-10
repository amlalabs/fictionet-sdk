import FictionetLayerIp
import Library

/-! # `Ip::addrs_valid`: putting a valid IPv4 list and valid IPv6 addresses together

`addrs_valid` runs its IPv4 loop, then its IPv6 loop. The IPv6 loop keeps
the answer while each address has a prefix of at most 128 and is not
multicast, `::` or `::1` (RFC 4291 sections 2.5 and 2.7), and stops at the
first that is. So an IPv4 list valid on its own and IPv6 addresses each
valid are valid together (`addrs_valid_of_parts`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem addrs_valid_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6) :
    Ip.addrs_valid mem addrs4 addrs6 = (do
      let ok1 ← Ip.addrs_valid_loop0 addrs4 true 0#usize
      Ip.addrs_valid_loop1 addrs6 ok1 0#usize) := by
  rfl

/-- Past the end the IPv6 loop answers what it was given. -/
theorem addrs_valid_loop1_past (addrs6 : Slice Cidr6) (ok1 : Bool) (k : Usize)
    (past : addrs6.length ≤ k.val) :
    Ip.addrs_valid_loop1 addrs6 ok1 k = ok ok1 := by
  rw [Ip.addrs_valid_loop1]
  have hge : ¬ k < Slice.len addrs6 := by scalar_tac
  simp [hge]

private theorem loop1_valid (addrs6 : Slice Cidr6) :
    ∀ (n : Nat) (k : Usize), addrs6.length - k.val ≤ n →
      (∀ e ∈ addrs6.val.drop k.val, e.«prefix».val ≤ 128 ∧
        e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1) →
      Ip.addrs_valid_loop1 addrs6 true k ⦃ b => b = true ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hk _
    rw [Ip.addrs_valid_loop1]
    have hge : ¬ k < Slice.len addrs6 := by scalar_tac
    simp [hge, WP.spec_ok]
  | succ n ih =>
    intro k hk hall
    rw [Ip.addrs_valid_loop1]
    by_cases hlt : k < Slice.len addrs6
    · simp only [hlt, decide_true, Bool.and_true, ↓reduceIte]
      have hklt : k.val < addrs6.length := by scalar_tac
      have hdrop : addrs6.val.drop k.val = addrs6.val[k.val] :: addrs6.val.drop (k.val + 1) :=
        List.drop_eq_getElem_cons (by simpa [Slice.length] using hklt)
      step with Slice.index_usize_spec addrs6 k hklt as ⟨e, he⟩
      step as ⟨top, htop⟩
      have htv : top.val = e.address.val / 2 ^ 120 := by
        rw [htop, Nat.shiftRight_eq_div_pow]
      have hmem : e ∈ addrs6.val.drop k.val := by
        rw [hdrop, he]
        exact List.mem_cons_self
      obtain ⟨hp, h255, h0, h1⟩ := hall e hmem
      have np : ¬ (e.«prefix» > 128#u8) := by scalar_tac
      have n255 : ¬ (top = 255#u128) := fun h => h255 (by rw [← htv, h]; rfl)
      have n0 : ¬ (e.address = 0#u128) := fun h => h0 (by rw [h]; rfl)
      have n1 : ¬ (e.address = 1#u128) := fun h => h1 (by rw [h]; rfl)
      have keep :
          (if (decide (e.«prefix» > 128#u8) || decide (top = 255#u128) || decide (e.address = 0#u128) ||
              decide (e.address = 1#u128)) = true
           then ok false else ok true) = ok true := by
        simp only [np, n255, n0, n1, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rw [keep, bind_ok]
      step as ⟨k1, hk1⟩
      apply ih k1 (by omega)
      intro x hx
      apply hall x
      rw [hdrop]
      apply List.mem_cons_of_mem
      rw [← hk1]
      exact hx
    · simp [hlt, WP.spec_ok]

/-- A list of IPv4 addresses valid on its own, and IPv6 addresses each
valid, are valid together. -/
theorem addrs_valid_of_parts (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice Cidr4) (none6 addrs6 : Slice Cidr6) (empty : none6.val = [])
    (four : Ip.addrs_valid mem addrs4 none6 = ok true)
    (six : ∀ e ∈ addrs6.val, e.«prefix».val ≤ 128 ∧
      e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1) :
    Ip.addrs_valid mem addrs4 addrs6 = ok true := by
  rw [addrs_valid_eq] at four ⊢
  obtain ⟨ok1, h0, h1⟩ := Library.bind_ok_inv four
  rw [addrs_valid_loop1_past none6 ok1 0#usize (by simp [Slice.length, empty])] at h1
  obtain rfl := Result.ok_injective h1
  rw [h0, bind_ok]
  obtain ⟨b, hb, hbt⟩ := ok_of_spec (loop1_valid addrs6 addrs6.length 0#usize (Nat.sub_le _ _)
    (fun e he => six e (List.mem_of_mem_drop he)))
  rw [hb, hbt]

/-- No IPv4 and no IPv6 address are valid. -/
theorem addrs_valid_nil (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6) (none4 : addrs4.val = []) (none6 : addrs6.val = []) :
    Ip.addrs_valid mem addrs4 addrs6 = ok true := by
  have hl0 : Ip.addrs_valid_loop0 addrs4 true 0#usize = ok true := by
    rw [Ip.addrs_valid_loop0]
    simp [Slice.len, none4]
  rw [addrs_valid_eq, hl0, bind_ok]
  exact addrs_valid_loop1_past addrs6 true 0#usize (by simp [Slice.length, none6])

end IpEffect
