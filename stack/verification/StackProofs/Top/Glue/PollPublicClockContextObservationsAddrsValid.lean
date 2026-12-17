import CoreProofs.Lemmas.Loop.For
import IpLayer.Lemmas.Host.HostJoinGroup6

/-! # A list of good IPv4 addresses passes the native check

`addrs_valid_spec` reads a passed check. This is the other direction for IPv4,
so every front part of a list that passed passes too. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip IpLayerHost

set_option autoImplicit false

namespace StackGlue.Poll

private theorem drop_step {α : Type} (l : Slice α) (i next : Usize) (lt : i.val < l.length) (nextVal : next.val = i.val + 1) :
    ∃ c, Slice.index_usize l i = ok c ∧ l.val.drop i.val = c :: l.val.drop next.val := by
  obtain ⟨c, run, value⟩ := Library.ok_of_spec (Slice.index_usize_spec l i lt)
  exact ⟨c, run, by rw [nextVal, List.drop_eq_getElem_cons (by simpa [Slice.length] using lt), value]⟩

private theorem broadcast_run (e : Cidr4) : ∃ m, mask4 e.prefix = ok m ∧ ((e.address &&& m) ||| ~~~ m).bv = directed e := by
  obtain ⟨m, run, value⟩ := Library.ok_of_spec (mask4_spec e.prefix)
  refine ⟨m, run, ?_⟩
  unfold directed RfcFormIpReading.ipDirected
  unfold maskOf at value
  rw [← value]; rfl

private theorem inner_ok (addrs : Slice Cidr4) (address : U32) : ∀ j : Usize,
    (∀ f ∈ addrs.val.drop j.val, f.prefix.val < 31 → address.val ≠ (directed f).toNat) →
    Ip.addrs_valid_loop0_loop0 addrs true address j = ok true := by
  intro j
  generalize distance : addrs.length - j.val = n
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
  subst n
  intro good
  rw [Ip.addrs_valid_loop0_loop0.eq_def]
  by_cases inRange : j < Slice.len addrs
  · have lt : j.val < addrs.length := by have : j.val < (Slice.len addrs).val := inRange; rwa [Slice.len_val] at this
    obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next j _ inRange
    obtain ⟨f, read, split⟩ := drop_step addrs j next lt nextVal
    rw [split] at good
    have rest := ih _ (by omega) next rfl fun f h => good f (List.mem_cons_of_mem _ h)
    have head := good f List.mem_cons_self
    obtain ⟨m, maskRun, value⟩ := broadcast_run f
    simp only [inRange, decide_true, Bool.and_true, ↓reduceIte, read, Std.bind_ok, added]
    by_cases small : f.prefix < 31#u8
    · have miss : ¬ address = (f.address &&& m) ||| ~~~ m := fun h => head small (by rw [h, ← value]; rfl)
      simp only [ite_eq_left small, maskRun, lift, Std.bind_ok, ite_eq_right miss, rest]
    · simp only [ite_eq_right small, Std.bind_ok, rest]
  · simp [inRange]

private theorem outer_ok (addrs : Slice Cidr4) : ∀ i : Usize,
    (∀ e ∈ addrs.val.drop i.val, Addr4Ok addrs.val e) → Ip.addrs_valid_loop0 addrs true i = ok true := by
  intro i
  generalize distance : addrs.length - i.val = n
  induction n using Nat.strong_induction_on generalizing i with
  | _ n ih =>
  subst n
  intro good
  rw [Ip.addrs_valid_loop0.eq_def]
  by_cases inRange : i < Slice.len addrs
  · have lt : i.val < addrs.length := by have : i.val < (Slice.len addrs).val := inRange; rwa [Slice.len_val] at this
    obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next i _ inRange
    obtain ⟨e, read, split⟩ := drop_step addrs i next lt nextVal
    rw [split] at good
    have rest := ih _ (by omega) next rfl fun f h => good f (List.mem_cons_of_mem _ h)
    have head := good e List.mem_cons_self
    obtain ⟨m, maskRun, value⟩ := broadcast_run e
    obtain ⟨first, firstRun, firstVal⟩ : ∃ first : U32, e.address >>> 24#i32 = ok first ∧ first.val = e.address.val / 16777216 := by
      apply Library.ok_of_spec
      step as ⟨first, h⟩
      rw [h, Nat.shiftRight_eq_div_pow]
    have class_ : (((decide (e.prefix > 32#u8) || decide (first = 0#u32)) || decide (first = 127#u32)) ||
        decide (first >= 224#u32)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨⟨⟨fun h => ?_, fun h => head.net_ne_zero ?_⟩, fun h => head.net_ne_loopback ?_⟩, fun h => ?_⟩
      · have : 32 < e.prefix.val := h
        have := head.prefix_le; omega
      · rw [← firstVal, h]; rfl
      · rw [← firstVal, h]; rfl
      · have : 224 ≤ first.val := h
        have := head.net_below_multicast; omega
    have inner := inner_ok addrs e.address 0#usize (by
      rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]; exact head.not_directed)
    simp only [inRange, decide_true, Bool.and_true, ↓reduceIte, read, Std.bind_ok, firstRun, class_,
      Bool.false_eq_true, added]
    by_cases small : e.prefix < 31#u8
    · have miss : ¬ ((e.address &&& m) ||| ~~~ m) = core.num.U32.MAX := fun h => head.directed_ne_max small (by
        rw [← value, h]; rfl)
      simp only [ite_eq_left small, maskRun, lift, Std.bind_ok, ite_eq_right miss, inner, rest]
    · simp only [ite_eq_right small, Std.bind_ok, inner, rest]
  · simp [inRange]

/-- IPv4 addresses that are all good pass the check, with no IPv6 address. -/
theorem addrs_valid_of_good {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (addrs : Slice Cidr4)
    (good : ∀ e ∈ addrs.val, Addr4Ok addrs.val e) :
    Ip.addrs_valid mem addrs (Array.to_slice (Std.Array.empty Cidr6)) = ok true := by
  unfold Ip.addrs_valid
  rw [outer_ok addrs 0#usize (by rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]; exact good), Std.bind_ok,
    Ip.addrs_valid_loop1.eq_def]
  simp [Slice.len, Array.to_slice, Std.Array.empty]

#print axioms addrs_valid_of_good

end StackGlue.Poll
