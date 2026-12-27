import CidrFacts
import FictionetLayerIp.Groups.given_GivenAddrs_split_loop
import IpLayer.Top.Given.Lists

/-! # An interface's addresses, split by family

`GivenAddrs.split` gives the IPv4 and the IPv6 addresses held, each family in
the order given, as IP holds them: the address as the number its octets spell
big-endian, and the prefix length. Places past each family's count are empty. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpGiven

/-- The IPv4 addresses of `l`, in order, as IP holds them. -/
def fours (l : List fictionet_core.addresses.Cidr) : List Cidr4 :=
  l.filterMap fun c => match c.address with
    | .V4 o => some { address := core.num.U32.from_be_bytes o, «prefix» := c.length }
    | .V6 _ => none

/-- The IPv6 addresses of `l`, in order, as IP holds them. -/
def sixes (l : List fictionet_core.addresses.Cidr) : List Cidr6 :=
  l.filterMap fun c => match c.address with
    | .V4 _ => none
    | .V6 o => some { address := core.num.U128.from_be_bytes o, «prefix» := c.length }

/-- What `split` has after the first entries of a list: each family's
addresses in the first `n` places, empty places after them. -/
private def Filled {α : Type} (v : Std.Array α 8#usize) (n : Usize) (want : List α) (empty : α) :
    Prop :=
  v.val.take n.val = want ∧ (∀ c ∈ v.val.drop n.val, c = empty) ∧ n.val = want.length

private theorem filled_push {α : Type} (v : Std.Array α 8#usize) (n : Usize) (want : List α)
    (empty x : α) (hf : Filled v n want empty) (hn : n.val < 8) (n' : Usize)
    (hn' : n'.val = n.val + 1) :
    Filled (v.set n x) n' (want ++ [x]) empty := by
  obtain ⟨ht, hd, hl⟩ := hf
  have hlen : n.val < v.val.length := by simp; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Array.set_val_eq, hn', take_set_succ _ _ _ hlen, ht]
  · intro c hc
    rw [Array.set_val_eq, hn', List.drop_set_of_lt (by omega)] at hc
    rw [← List.drop_drop] at hc
    exact hd c (List.mem_of_mem_drop hc)
  · simp [hn', hl]

private theorem fours_le (l : List fictionet_core.addresses.Cidr) : (fours l).length ≤ l.length :=
  List.length_filterMap_le _ _

private theorem sixes_le (l : List fictionet_core.addresses.Cidr) : (sixes l).length ≤ l.length :=
  List.length_filterMap_le _ _

private theorem split_loop_spec (own : Slice fictionet_core.addresses.Cidr) (h : own.length ≤ 8) :
    ∀ (n : Nat) (v4 : Std.Array Cidr4 8#usize) (n4 : Usize) (v6 : Std.Array Cidr6 8#usize)
      (n6 : Usize) (i : Usize),
      own.length - i.val ≤ n → i.val ≤ own.length →
      Filled v4 n4 (fours (own.val.take i.val)) NO_CIDR4 →
      Filled v6 n6 (sixes (own.val.take i.val)) NO_CIDR6 →
      given.GivenAddrs.split_loop v4 n4 v6 n6 own i ⦃ r =>
        Filled r.1 r.2.1 (fours own.val) NO_CIDR4 ∧
        Filled r.2.2.1 r.2.2.2 (sixes own.val) NO_CIDR6 ⦄ := by
  intro n
  induction n with
  | zero =>
    intro v4 n4 v6 n6 i hn hle h4 h6
    rw [given.GivenAddrs.split_loop]
    have hge : ¬ i < Slice.len own := by scalar_tac
    have heq : i.val = own.length := by omega
    simp only [hge, ↓reduceIte, WP.spec_ok]
    rw [heq, show own.length = own.val.length from rfl, List.take_length] at h4 h6
    exact ⟨h4, h6⟩
  | succ n ih =>
    intro v4 n4 v6 n6 i hn hle h4 h6
    rw [given.GivenAddrs.split_loop]
    by_cases hlt : i < Slice.len own
    · simp only [hlt, ↓reduceIte]
      have hil : i.val < own.length := by scalar_tac
      have htake : own.val.take (i.val + 1) = own.val.take i.val ++ [own.val[i.val]] :=
        List.take_succ_eq_append_getElem (by simpa [Slice.length] using hil)
      have hti : (own.val.take i.val).length = i.val := by simp [Slice.length] at hil ⊢; omega
      step with Slice.index_usize_spec own i hil as ⟨x, hx⟩
      simp only [CidrFacts.address_eq, CidrFacts.length_eq, bind_ok]
      cases haddr : x.address with
      | V4 o =>
        have hn4 : n4.val < 8 := by
          have := fours_le (own.val.take i.val); rw [h4.2.2]; omega
        have hlt4 : n4 < 8#usize := by scalar_tac
        simp only [addr_count, bind_ok, lift, hlt4, ↓reduceIte, Std.bind_assoc]
        step with Array.update_spec v4 n4 _ (by simp; omega) as ⟨v4', hv4'⟩
        step as ⟨n4', hn4'⟩
        step as ⟨i2, hi2⟩
        apply ih
        · omega
        · omega
        · rw [hv4', hi2, htake, ← hx]
          simp only [fours, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, haddr]
          exact filled_push v4 n4 _ NO_CIDR4 _ h4 hn4 n4' hn4'
        · rw [hi2, htake, ← hx]
          simpa only [sixes, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
            List.append_nil, haddr] using h6
      | V6 o =>
        have hn6 : n6.val < 8 := by
          have := sixes_le (own.val.take i.val); rw [h6.2.2]; omega
        have hlt6 : n6 < 8#usize := by scalar_tac
        simp only [addr_count, bind_ok, lift, hlt6, ↓reduceIte, Std.bind_assoc]
        step with Array.update_spec v6 n6 _ (by simp; omega) as ⟨v6', hv6'⟩
        step as ⟨n6', hn6'⟩
        step as ⟨i2, hi2⟩
        apply ih
        · omega
        · omega
        · rw [hi2, htake, ← hx]
          simpa only [fours, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
            List.append_nil, haddr] using h4
        · rw [hv6', hi2, htake, ← hx]
          simp only [sixes, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, haddr]
          exact filled_push v6 n6 _ NO_CIDR6 _ h6 hn6 n6' hn6'
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have heq : i.val = own.length := by scalar_tac
      rw [heq, show own.length = own.val.length from rfl, List.take_length] at h4 h6
      exact ⟨h4, h6⟩

/-- I5. `split` gives each family's addresses in the order given, in the
first places of its array, with the count, and empty places after them. -/
theorem given_addrs_split_spec (a : given.GivenAddrs) :
    ∃ v4 n4 v6 n6, given.GivenAddrs.split a = ok (v4, n4, v6, n6) ∧
      v4.val.take n4.val = fours a.list ∧ (∀ c ∈ v4.val.drop n4.val, c = NO_CIDR4) ∧
      n4.val = (fours a.list).length ∧
      v6.val.take n6.val = sixes a.list ∧ (∀ c ∈ v6.val.drop n6.val, c = NO_CIDR6) ∧
      n6.val = (sixes a.list).length := by
  obtain ⟨own, hown, hval⟩ := given_addrs_as_slice a
  have hlen : own.length ≤ 8 := by
    show own.val.length ≤ 8
    have size : a.view.val.length = 8 := a.view.property
    rw [hval, given.GivenAddrs.list, List.length_take]; omega
  have h4 : Filled (Array.repeat 8#usize NO_CIDR4) 0#usize (fours (own.val.take (0#usize).val))
      NO_CIDR4 := by
    refine ⟨by simp [fours], ?_, by simp [fours]⟩
    intro c hc
    simp [Array.repeat] at hc
    exact hc
  have h6 : Filled (Array.repeat 8#usize NO_CIDR6) 0#usize (sixes (own.val.take (0#usize).val))
      NO_CIDR6 := by
    refine ⟨by simp [sixes], ?_, by simp [sixes]⟩
    intro c hc
    simp [Array.repeat] at hc
    exact hc
  obtain ⟨r, hr, ⟨f4, f6⟩⟩ := ok_of_spec
    (split_loop_spec own hlen own.length _ _ _ _ 0#usize (by simp) (by simp) h4 h6)
  rcases r with ⟨v4, n4, v6, n6⟩
  refine ⟨v4, n4, v6, n6, ?_, ?_⟩
  · unfold given.GivenAddrs.split
    rw [hown, bind_ok, hr]
  · rw [← hval]
    exact ⟨f4.1, f4.2.1, f4.2.2, f6.1, f6.2.1, f6.2.2⟩

end IpGiven
