import IpLayer.Lemmas.Host.IsDirect4

/-! # `Ip::addrs_valid`: which addresses IP takes together

`addrs_valid_spec` is the one reading of the function's body: it answers, and answers yes exactly
for IPv4 addresses that are each `Addr4Ok` among the list and IPv6 addresses that are each
`Addr6Ok`.

This is less than RFC 1122 3.2.1.3 asks of an IPv4 address: "IP addresses are not permitted to have
the value 0 or -1 for any of the <Host-number>, <Network-number>, or <Subnet-number> fields". The
value -1 is refused, the value 0 is not: 10.0.0.0/24 is taken. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- An IPv6 address a host may hold: not multicast ("Multicast addresses must not be used as source
addresses", RFC 4291 2.7), not `::` ("must never be assigned to any node", 2.5.2), not `::1` ("must
not be assigned to any physical interface", 2.5.3), with a prefix of at most 128 bits. -/
def Addr6Ok (e : Cidr6) : Prop :=
  e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1

private theorem drop_step {α : Type} (l : Slice α) (i : Usize) (inside : i < Slice.len l) :
    ∃ c next, Slice.index_usize l i = ok c ∧ i + 1#usize = ok next ∧ next.val = i.val + 1 ∧
      l.val.drop i.val = c :: l.val.drop next.val := by
  have lt : i.val < l.length := by scalar_tac
  obtain ⟨c, run, value⟩ := ok_of_spec (Slice.index_usize_spec l i lt)
  obtain ⟨next, added, after⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  have after : next.val = i.val + 1 := by simpa using after
  exact ⟨c, next, run, added, after,
    by rw [after, List.drop_eq_getElem_cons (by simpa [Slice.length] using lt), value]⟩

private theorem drop_end {α : Type} {l : Slice α} {i : Usize} (past : ¬ i < Slice.len l) :
    l.val.drop i.val = [] :=
  List.drop_eq_nil_iff.mpr (by have : ¬ i.val < (Slice.len l).val := past; rw [Slice.len_val] at this; simpa [Slice.length] using this)

private theorem broadcast_run (e : Cidr4) :
    ∃ m, mask4 e.prefix = ok m ∧ ((e.address &&& m) ||| ~~~ m).bv = directed e := by
  obtain ⟨m, run, value⟩ := ok_of_spec (mask4_spec e.prefix)
  refine ⟨m, run, ?_⟩
  unfold directed RfcFormIpReading.ipDirected
  unfold maskOf at value
  rw [← value]; rfl

private theorem small_iff (p : U8) : p < 31#u8 ↔ p.val < 31 := Iff.rfl

private theorem inner_answers (addrs : Slice Cidr4) (address : U32) (valid : Bool) (j : Usize) :
    ∃ b, Ip.addrs_valid_loop0_loop0 addrs valid address j = ok b ∧
      (b = true ↔ valid = true ∧
        ∀ f ∈ addrs.val.drop j.val, f.prefix.val < 31 → address.val ≠ (directed f).toNat) := by
  generalize distance : addrs.length - j.val = n
  induction n using Nat.strong_induction_on generalizing valid j with
  | _ n ih =>
  subst n
  rw [Ip.addrs_valid_loop0_loop0]
  by_cases inside : j < Slice.len addrs
  · cases valid with
    | false => exact ⟨false, by simp, by simp⟩
    | true =>
      obtain ⟨f, next, read, added, after, split⟩ := drop_step addrs j inside
      have closer : addrs.length - next.val < addrs.length - j.val := by
        have : j.val < (Slice.len addrs).val := inside
        rw [Slice.len_val] at this; omega
      obtain ⟨m, masked, value⟩ := broadcast_run f
      have same : address = ((f.address &&& m) ||| ~~~ m) ↔ address.val = (directed f).toNat := by
        rw [← value]; exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
      simp only [inside, decide_true, Bool.and_true, ↓reduceIte, read, bind_ok, added, masked, lift, small_iff,
        same, split, List.forall_mem_cons]
      by_cases small : f.prefix.val < 31
      · by_cases hit : address.val = (directed f).toNat
        · obtain ⟨b, run, reads⟩ := ih _ closer false next rfl
          exact ⟨b, by simp [small, hit, run], by simp [reads, small, hit]⟩
        · obtain ⟨b, run, reads⟩ := ih _ closer true next rfl
          exact ⟨b, by simp [small, hit, run], by simp [reads, small, hit]⟩
      · obtain ⟨b, run, reads⟩ := ih _ closer true next rfl
        exact ⟨b, by simp [small, run], by simp [reads, small]⟩
  · exact ⟨valid, by simp [inside], by simp [drop_end inside]⟩

private theorem outer_answers (addrs : Slice Cidr4) (valid : Bool) (i : Usize) :
    ∃ b, Ip.addrs_valid_loop0 addrs valid i = ok b ∧
      (b = true ↔ valid = true ∧ ∀ e ∈ addrs.val.drop i.val, Addr4Ok addrs.val e) := by
  generalize distance : addrs.length - i.val = n
  induction n using Nat.strong_induction_on generalizing valid i with
  | _ n ih =>
  subst n
  rw [Ip.addrs_valid_loop0]
  by_cases inside : i < Slice.len addrs
  · cases valid with
    | false => exact ⟨false, by simp, by simp⟩
    | true =>
      obtain ⟨e, next, read, added, after, split⟩ := drop_step addrs i inside
      have closer : addrs.length - next.val < addrs.length - i.val := by
        have : i.val < (Slice.len addrs).val := inside
        rw [Slice.len_val] at this; omega
      obtain ⟨m, masked, value⟩ := broadcast_run e
      obtain ⟨first, shifted, firstVal⟩ : ∃ first : U32, e.address >>> 24#i32 = ok first ∧
          first.val = e.address.val / 16777216 := by
        apply ok_of_spec
        step as ⟨first, h⟩
        rw [h, Nat.shiftRight_eq_div_pow]
      have limited : ((e.address &&& m) ||| ~~~ m) = core.num.U32.MAX ↔ (directed e).toNat = 4294967295 := by
        rw [← value]; exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
      set outside : Bool := ((((decide (e.prefix > 32#u8) || decide (first = 0#u32)) || decide (first = 127#u32)) ||
        decide (first >= 224#u32)) || decide (e.address = LINK_LOCAL_BROADCAST)) with outsideIs
      have classes : outside = false ↔ e.prefix.val ≤ 32 ∧ e.address.val / 16777216 ≠ 0 ∧
          e.address.val / 16777216 ≠ 127 ∧ e.address.val / 16777216 < 224 ∧ e.address.val ≠ 2852061183 := by
        have zero : first = 0#u32 ↔ first.val = 0 := ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
        have loop : first = 127#u32 ↔ first.val = 127 := ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
        have long : e.prefix > 32#u8 ↔ 32 < e.prefix.val := Iff.rfl
        have above : first >= 224#u32 ↔ 224 ≤ first.val := Iff.rfl
        have linkLocal : e.address = LINK_LOCAL_BROADCAST ↔ e.address.val = 2852061183 := by
          rw [IpEffect.link_local_broadcast_eq]; exact ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
        rw [outsideIs, ← firstVal]
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, zero, loop, long, above, linkLocal]
        omega
      have own : Addr4Ok addrs.val e ↔ outside = false ∧
          (e.prefix.val < 31 → (directed e).toNat ≠ 4294967295) ∧
          ∀ f ∈ addrs.val, f.prefix.val < 31 → e.address.val ≠ (directed f).toNat := by
        rw [classes]
        exact ⟨fun ⟨a, b, c, d, l, x, y⟩ => ⟨⟨a, b, c, d, l⟩, x, y⟩, fun ⟨⟨a, b, c, d, l⟩, x, y⟩ => ⟨a, b, c, d, l, x, y⟩⟩
      simp only [inside, decide_true, Bool.and_true, ↓reduceIte, read, bind_ok, added, masked, shifted, lift,
        small_iff, limited, split, List.forall_mem_cons, own, ← outsideIs]
      let passes : Bool := !outside && !(decide (e.prefix.val < 31) && decide ((directed e).toNat = 4294967295))
      obtain ⟨b, run, reads⟩ := inner_answers addrs e.address passes 0#usize
      obtain ⟨c, rest, all⟩ := ih _ closer b next rfl
      refine ⟨c, ?_, ?_⟩
      · clear ih all reads own classes
        clear_value outside
        cases outside <;> by_cases small : e.prefix.val < 31 <;>
          by_cases max : (directed e).toNat = 4294967295 <;> simp [passes, small, max] at run <;>
          simp [small, max, run, rest]
      · rw [all, reads]
        simp only [passes, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, Bool.and_eq_true,
          Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, true_and, ← Decidable.imp_iff_not_or,
          and_assoc, ne_eq]
  · exact ⟨valid, by simp [inside], by simp [drop_end inside]⟩

private theorem six_answers (addrs : Slice Cidr6) (valid : Bool) (k : Usize) :
    ∃ b, Ip.addrs_valid_loop1 addrs valid k = ok b ∧
      (b = true ↔ valid = true ∧ ∀ e ∈ addrs.val.drop k.val, Addr6Ok e) := by
  generalize distance : addrs.length - k.val = n
  induction n using Nat.strong_induction_on generalizing valid k with
  | _ n ih =>
  subst n
  rw [Ip.addrs_valid_loop1]
  by_cases inside : k < Slice.len addrs
  · cases valid with
    | false => exact ⟨false, by simp, by simp⟩
    | true =>
      obtain ⟨e, next, read, added, after, split⟩ := drop_step addrs k inside
      have closer : addrs.length - next.val < addrs.length - k.val := by
        have : k.val < (Slice.len addrs).val := inside
        rw [Slice.len_val] at this; omega
      obtain ⟨top, shifted, topVal⟩ : ∃ top : U128, e.address >>> 120#i32 = ok top ∧
          top.val = e.address.val / 2 ^ 120 := by
        apply ok_of_spec
        step as ⟨top, h⟩
        rw [h, Nat.shiftRight_eq_div_pow]
      set outside : Bool := (((decide (e.prefix > 128#u8) || decide (top = 255#u128)) || decide (e.address = 0#u128)) ||
        decide (e.address = 1#u128)) with outsideIs
      have own : Addr6Ok e ↔ outside = false := by
        have group : top = 255#u128 ↔ top.val = 255 := ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
        have zero : e.address = 0#u128 ↔ e.address.val = 0 := ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
        have one : e.address = 1#u128 ↔ e.address.val = 1 := ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
        have long : e.prefix > 128#u8 ↔ 128 < e.prefix.val := Iff.rfl
        rw [outsideIs, Addr6Ok, ← topVal]
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, group, zero, one, long, not_lt, and_assoc, ne_eq]
      obtain ⟨b, run, reads⟩ := ih _ closer (!outside) next rfl
      refine ⟨b, ?_, ?_⟩
      · simp only [inside, decide_true, Bool.and_true, ↓reduceIte, read, bind_ok, added, shifted, ← outsideIs]
        cases out : outside <;> simp_all
      · rw [reads, split, List.forall_mem_cons, own]; simp
  · exact ⟨valid, by simp [inside], by simp [drop_end inside]⟩

/-- `Ip::addrs_valid` answers, and yes exactly when every IPv4 address is `Addr4Ok` among those given
and every IPv6 address is `Addr6Ok`. -/
theorem addrs_valid_spec (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6) :
    Ip.addrs_valid mem addrs4 addrs6 ⦃ b =>
      b = true ↔ (∀ e ∈ addrs4.val, Addr4Ok addrs4.val e) ∧ ∀ e ∈ addrs6.val, Addr6Ok e ⦄ := by
  obtain ⟨b, run4, reads4⟩ := outer_answers addrs4 true 0#usize
  obtain ⟨c, run6, reads6⟩ := six_answers addrs6 b 0#usize
  unfold Ip.addrs_valid
  rw [run4, bind_ok, run6, WP.spec_ok, reads6, reads4]
  simp

instance (e : Cidr6) : Decidable (Addr6Ok e) := by unfold Addr6Ok; infer_instance

/-- `Ip::addrs_valid` on one IPv6 address alone, as `Host::add6` asks it. -/
theorem addrs_valid_alone (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Cidr6) :
    Ip.addrs_valid mem (Array.to_slice (Std.Array.empty Cidr4)) (Array.to_slice (Array.make 1#usize [c])) =
      ok (decide (Addr6Ok c)) := by
  obtain ⟨b, run, reads⟩ := ok_of_spec (addrs_valid_spec mem (Array.to_slice (Std.Array.empty Cidr4))
    (Array.to_slice (Array.make 1#usize [c])))
  rw [run, ok.injEq, Bool.eq_iff_iff]
  refine reads.trans ?_
  simp [Array.to_slice, Std.Array.empty, Array.make]

end IpLayerHost
