import IpLayer.Lemmas.Build
import IpLayer.Inv.Six

/-! # `Ip::apply6`'s loop: installing the addresses the link reported unique

`apply6_loop_spec`: from place `at` on, the loop adds each configured address the link reported
unique (`assignedFrom`), in the order configured, and changes nothing else of the host. A valid
address goes in whenever the table has room (`add6_adds`, `addrs_valid_one`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend

set_option autoImplicit false

namespace IpLayerSix

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Writing the place after the first `n` and reading the first `n + 1`. -/
theorem take_set_succ {α : Type} (l : List α) (n : Nat) (x : α) (h : n < l.length) :
    (l.set n x).take (n + 1) = l.take n ++ [x] := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_set, List.length_append, List.length_singleton]
    omega
  · intro k hk1 hk2
    simp only [List.length_take, List.length_set] at hk1
    rw [List.getElem_take, List.getElem_set]
    by_cases hkeq : k = n
    · subst hkeq
      simp only [↓reduceIte]
      rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
      simp [show k - min k l.length = 0 by omega]
    · have hne : n ≠ k := Ne.symm hkeq
      simp only [hne, ↓reduceIte]
      rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]

/-- `Ip::addrs_valid` takes one IPv6 address a host may hold. -/
theorem addrs_valid_one (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Cidr6)
    (hc : c.«prefix».val ≤ 128 ∧ c.address.val / 2 ^ 120 ≠ 255 ∧ c.address.val ≠ 0 ∧
      c.address.val ≠ 1) :
    Ip.addrs_valid mem (Array.to_slice (Std.Array.empty Cidr4))
      (Array.to_slice (Array.make 1#usize [c])) = ok true := by
  obtain ⟨hp, hf, h0, h1⟩ := hc
  unfold Ip.addrs_valid
  rw [Ip.addrs_valid_loop0]
  have e0 : ¬ ((0#usize : Usize) < Slice.len (Array.to_slice (Std.Array.empty Cidr4))) := by
    simp [Array.to_slice, Std.Array.empty, Slice.len]
  simp only [e0, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
  set sl := Array.to_slice (Array.make 1#usize [c] (by simp))
  have hsl : sl.val = [c] := rfl
  have hl : sl.length = 1 := by simp only [Slice.length, hsl, List.length_singleton]
  clear_value sl
  have spec : Ip.addrs_valid_loop1 sl true 0#usize ⦃ b => b = true ⦄ := by
    rw [Ip.addrs_valid_loop1]
    have l1 : (0#usize < Slice.len sl) := by scalar_tac
    simp only [l1, decide_true, Bool.and_true, ↓reduceIte]
    step as ⟨e, he⟩
    have hec : e = c := he.trans ((List.getElem_of_eq hsl _).trans rfl)
    subst hec
    step as ⟨sh, hsh⟩
    have hshv : sh.val = e.address.val / 2 ^ 120 := by rw [hsh, Nat.shiftRight_eq_div_pow]
    have cond : (decide (e.«prefix» > 128#u8) || decide (sh = 255#u128) || decide (e.address = 0#u128) ||
        decide (e.address = 1#u128)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro hgt
        have : e.«prefix».val > (128#u8 : U8).val := hgt
        have h128 : (128#u8 : U8).val = 128 := rfl
        omega
      · intro e2; apply hf; rw [← hshv, e2]; rfl
      · intro e2; apply h0; rw [e2]; rfl
      · intro e2; apply h1; rw [e2]; rfl
    simp only [cond, Bool.false_eq_true, ↓reduceIte]
    step as ⟨k1, hk1⟩
    rw [Ip.addrs_valid_loop1]
    have l2 : ¬ (k1 < Slice.len sl) := by
      intro hlt
      have h2 : k1.val < (Slice.len sl).val := hlt
      have h3 : (Slice.len sl).val = sl.length := rfl
      have h4 : (0#usize : Usize).val = 0 := rfl
      have h5 : (1#usize : Usize).val = 1 := rfl
      omega
    simp only [l2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  obtain ⟨b, hb, hbt⟩ := ok_of_spec spec
  rw [hb, hbt]

/-- `Host::add6` adds a valid address when the table has room: the arena reads back with it
after the first `v6_len`. -/
theorem add6_adds (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hlaws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Cidr6)
    (hc : c.«prefix».val ≤ 128 ∧ c.address.val / 2 ^ 120 ≠ 255 ∧ c.address.val ≠ 0 ∧
      c.address.val ≠ 1)
    (s6 : Slice Cidr6) (hs6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (arena : h.v6_len.val < s6.length) (limit : h.v6_len.val < h.address_limits.2.val) :
    ∃ (v6' : A6) (n : Usize) (s6' : Slice Cidr6), Host.add6 mem h c = ok (true, { h with v6 := v6', v6_len := n }) ∧
      n.val = h.v6_len.val + 1 ∧
      mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref v6' = ok s6' ∧ s6'.length = s6.length ∧
      s6'.val.take n.val = s6.val.take h.v6_len.val ++ [c] := by
  obtain ⟨back, hmut, hback⟩ := hlaws.mut6 h.v6 s6 hs6
  have full : (decide (h.v6_len >= Slice.len s6) || decide (h.v6_len >= h.address_limits.snd)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    constructor <;> scalar_tac
  obtain ⟨s6', hupd, hs6'_eq⟩ := ok_of_spec (Slice.update_spec s6 h.v6_len c arena)
  have hlen' : s6'.length = s6.length := by rw [hs6'_eq]; simp [Slice.set, Slice.length]
  have hval' : s6'.val = s6.val.set h.v6_len.val c := by
    simp only [hs6'_eq, Slice.set, Slice.setAtNat, Slice.from_val]
  have hadd_spec : h.v6_len + 1#usize ⦃ i1 => i1.val = h.v6_len.val + 1 ⦄ := by
    step as ⟨i1, hi1⟩; omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec hadd_spec
  refine ⟨back s6', i1, s6', ?_, hi1v, hback s6' hlen', hlen', ?_⟩
  · rw [IpEffect.add6_eq, addrs_valid_one mem c hc, bind_ok]
    simp only [↓reduceIte]
    rw [hmut, bind_ok]
    change (if (decide (h.v6_len >= Slice.len s6) ||
        decide (h.v6_len >= h.address_limits.snd)) = true then _ else _) = _
    simp only [full, Bool.false_eq_true, ↓reduceIte, hupd, hi1, bind_ok]
  · rw [hi1v, hval']
    exact take_set_succ s6.val h.v6_len.val c arena

/-- The configured addresses from place `k` on that the link reported unique, in the order
configured: what `Ip::apply6`'s loop installs from `k` on. -/
def assignedFrom (six : Configured6) (k : Nat) : List Cidr6 :=
  ((((six.addresses.val.take six.len.val).zip (six.assigned.val.take six.len.val)).drop k).filter
    (·.2)).map (·.1)

theorem assignedFrom_step (six : Configured6) (k : Nat) (hk : k < six.len.val) (small : six.len.val ≤ 8) :
    assignedFrom six k =
      (if six.assigned.val[k]'(by have h8 := six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega)
        then [six.addresses.val[k]'(by have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; omega)]
        else []) ++ assignedFrom six (k + 1) := by
  have hA : six.addresses.val.length = 8 := by
    have h8 := six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
  have hB : six.assigned.val.length = 8 := by
    have h8 := six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
  unfold assignedFrom
  have hl : k < ((six.addresses.val.take six.len.val).zip (six.assigned.val.take six.len.val)).length := by
    simp [hA, hB]; omega
  rw [List.drop_eq_getElem_cons hl]
  simp only [List.getElem_zip, List.getElem_take, List.filter_cons]
  split <;> simp_all

theorem assignedFrom_end (six : Configured6) (k : Nat) (hk : six.len.val ≤ k) :
    assignedFrom six k = [] := by
  unfold assignedFrom
  rw [List.drop_eq_nil_of_le (by simp; omega)]
  rfl

/-- `Ip::apply6`'s loop from place `at`: it adds each configured address from `at` on that the
link reported unique, in order, and nothing else of the host changes. -/
theorem apply6_loop_spec (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hlaws : MemLaws mem) :
    ∀ (fuel : Nat) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) («at» : Usize) (s6 : Slice Cidr6),
      host.six.len.val ≤ 8 → host.six.len.val - «at».val = fuel → «at».val ≤ host.six.len.val →
      (∀ e ∈ host.six.addresses.val.take host.six.len.val, e.«prefix».val ≤ 128 ∧
        e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1) →
      host.v6_len.val ≤ «at».val → host.six.len.val ≤ host.address_limits.2.val →
      mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 →
      host.six.len.val ≤ s6.length →
      ∃ (v6' : A6) (n : Usize) (s6' : Slice Cidr6),
        Ip.apply6_loop mem host «at» = Ip.apply6_loop mem { host with v6 := v6', v6_len := n } host.six.len ∧
        mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref v6' = ok s6' ∧ s6'.length = s6.length ∧
        n.val ≤ s6'.length ∧ s6'.val.take n.val = s6.val.take host.v6_len.val ++ assignedFrom host.six «at».val := by
  intro fuel
  induction fuel with
  | zero =>
    intro host i s6 small rest hle valid hv6 hlim hs6 harena
    have hi : i = host.six.len := by scalar_tac
    subst hi
    refine ⟨host.v6, host.v6_len, s6, rfl, hs6, rfl, by omega, ?_⟩
    rw [assignedFrom_end _ _ (le_refl _), List.append_nil]
  | succ fuel ih =>
    intro host i s6 small rest hle valid hv6 hlim hs6 harena
    have hA : host.six.addresses.val.length = 8 := by
      have h8 := host.six.addresses.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
    have hB : host.six.assigned.val.length = 8 := by
      have h8 := host.six.assigned.property; rw [show (8#usize : Usize).val = 8 from rfl] at h8; exact h8
    have hlt : i.val < host.six.len.val := by omega
    rw [Ip.apply6_loop, ite_eq_left (by scalar_tac)]
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Array.index_usize_spec host.six.assigned i (by scalar_tac))
    obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hn : next.val = i.val + 1 := by scalar_tac
    rw [hb, bind_ok]
    rw [assignedFrom_step host.six i.val hlt small]
    cases b with
    | true =>
      obtain ⟨c, hc, hcv⟩ := ok_of_spec (Array.index_usize_spec host.six.addresses i (by scalar_tac))
      have hcvalid : c.«prefix».val ≤ 128 ∧ c.address.val / 2 ^ 120 ≠ 255 ∧ c.address.val ≠ 0 ∧
          c.address.val ≠ 1 := by
        apply valid
        have m := List.getElem_mem (l := host.six.addresses.val.take host.six.len.val) (n := i.val)
          (by simp only [List.length_take]; omega)
        rw [List.getElem_take] at m
        rw [hcv]
        exact m
      obtain ⟨v6a, na, s6a, hadd, hna, hs6a, hlena, htakea⟩ :=
        add6_adds mem hlaws host c hcvalid s6 hs6 (by omega) (by omega)
      simp only [↓reduceIte, hc, bind_ok, hadd, hnext]
      obtain ⟨v6', n, s6', run, r1, r2, r3, r4⟩ := ih { host with v6 := v6a, v6_len := na } next s6a small
        (by change host.six.len.val - next.val = fuel; omega) (by change next.val ≤ host.six.len.val; omega)
        valid (by change na.val ≤ next.val; omega) hlim hs6a (by rw [hlena]; exact harena)
      refine ⟨v6', n, s6', ?_, r1, r2.trans hlena, r3, ?_⟩
      · simp only [uncurry_apply_pair, bind_ok]
        exact run
      have hbt : (host.six.assigned.val[i.val]'(by omega)) = true := by rw [← hbv]
      rw [r4, hn]
      change List.take na.val s6a.val ++ assignedFrom host.six (i.val + 1) = _
      rw [htakea, hbt, ← hcv]
      simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hnext]
      obtain ⟨v6', n, s6', run, r⟩ := ih host next s6 small (by omega) (by omega) valid (by omega) hlim hs6 harena
      refine ⟨v6', n, s6', run, ?_⟩
      have hbf : (host.six.assigned.val[i.val]'(by omega)) = false := by rw [← hbv]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      rw [hn] at r
      exact r

end IpLayerSix
