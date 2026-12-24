import IpLayer.Top.Routes.SelectSource6Loop
import IpLayer.Inv.IpInv

/-! # IP chooses its IPv6 sources as `rfc/ip` says (`Whole.Six.Source6`)

`source_for6_rfc`: in every state IP's invariant holds of, `Host::source_for6` answers the source
`rfc/ip`'s host chooses (`Whole.Six.Source6`): RFC 6724 5's choice over the addresses IP holds,
Rule 3 avoiding those the link reported deprecated (RFC 4862 5.5.4). `Host::source_for6` lists
the configured addresses marked deprecated, zero in the other places (`source_for6_loop_spec`);
zero is never a held address, so an address IP holds is in that list exactly when `rfc/ip` reads
it deprecated (`deprecatedAddress_eq`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerRoutes

private theorem spec_ok_exists {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- Place `j` of the list `Host::source_for6` builds once it has looked at the first `k` places:
the address of place `j` when it is one of those and marked deprecated, else zero. -/
def deprecatedAt (six : Configured6) (k j : Nat) : U128 :=
  if j < k ∧ six.deprecated.val[j]? = some true then
    (six.addresses.val[j]?.map (·.address)).getD 0#u128
  else 0#u128

/-- `Host::source_for6`'s loop from place `at`: it lists the address of each configured place
marked deprecated, zero in the other places. -/
theorem source_for6_loop_spec (six : Configured6) (small : six.len.val ≤ 8) :
    ∀ (fuel : Nat) (arr : Std.Array U128 8#usize) («at» : Usize), «at».val ≤ six.len.val →
      six.len.val - «at».val = fuel →
      (∀ j, j < 8 → arr.val[j]? = some (deprecatedAt six «at».val j)) →
      ∃ arr', Host.source_for6_loop six arr «at» = ok arr' ∧
        ∀ j, j < 8 → arr'.val[j]? = some (deprecatedAt six six.len.val j) := by
  have hA : six.addresses.val.length = 8 := six.addresses.property
  have hD : six.deprecated.val.length = 8 := six.deprecated.property
  intro fuel
  induction fuel with
  | zero =>
    intro arr i hle rest harr
    have hi : i.val = six.len.val := by omega
    rw [Host.source_for6_loop, ite_eq_right (by scalar_tac)]
    exact ⟨arr, rfl, fun j hj => by rw [harr j hj, hi]⟩
  | succ fuel ih =>
    intro arr i hle rest harr
    have hlt : i.val < six.len.val := by omega
    rw [Host.source_for6_loop, ite_eq_left (by scalar_tac)]
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Array.index_usize_spec six.deprecated i (by scalar_tac))
    obtain ⟨next, hnext, hnextv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hn : next.val = i.val + 1 := by scalar_tac
    have hbi : six.deprecated.val[i.val]? = some b := by
      rw [List.getElem?_eq_getElem (by omega), hbv]
    rw [hb, bind_ok]
    have hrest : ∀ j, j ≠ i.val → deprecatedAt six next.val j = deprecatedAt six i.val j := by
      intro j hj
      unfold deprecatedAt
      rw [hn]
      by_cases hc : j < i.val
      · simp [hc, show j < i.val + 1 by omega]
      · simp [hc, show ¬ j < i.val + 1 by omega]
    cases b with
    | true =>
      obtain ⟨c, hc, hcv⟩ := ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
      have hci : six.addresses.val[i.val]? = some c := by
        rw [List.getElem?_eq_getElem (by omega), hcv]
      obtain ⟨arr1, hupd, hupdv⟩ := ok_of_spec (Array.update_spec arr i c.address (by scalar_tac))
      simp only [↓reduceIte, hc, bind_ok, hupd, hnext]
      refine ih arr1 next (by omega) (by omega) (fun j hj => ?_)
      rw [hupdv]
      simp only [Array.set_val_eq, List.getElem?_set]
      by_cases hji : j = i.val
      · rw [hji]
        have hL8 : arr.val.length = 8 := arr.property
        have hl : i.val < arr.val.length := by omega
        simp only [↓reduceIte, hl]
        unfold deprecatedAt
        rw [hn, hbi, hci]
        simp
      · have hne : i.val ≠ j := Ne.symm hji
        simp only [hne, ↓reduceIte]
        rw [harr j hj, hrest j hji]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hnext]
      refine ih arr next (by omega) (by omega) (fun j hj => ?_)
      by_cases hji : j = i.val
      · rw [hji]
        rw [hji] at hj
        rw [harr i.val hj]
        unfold deprecatedAt
        rw [hn, hbi]
        simp
      · rw [harr j hj, hrest j hji]

/-- A nonzero address is in the list `Host::source_for6` builds exactly when some configured
place of it is marked deprecated. -/
theorem mem_deprecated_list (six : Configured6) (small : six.len.val ≤ 8) (arr : Std.Array U128 8#usize)
    (harr : ∀ j, j < 8 → arr.val[j]? = some (deprecatedAt six six.len.val j)) (x : U128) (hx : x ≠ 0#u128) :
    x ∈ arr.val ↔ ∃ j, j < six.len.val ∧ six.deprecated.val[j]? = some true ∧
      (six.addresses.val[j]?.map (·.address)) = some x := by
  have hA : six.addresses.val.length = 8 := six.addresses.property
  have hL : arr.val.length = 8 := arr.property
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, hj⟩
    have hj8 : j < 8 := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hj
      cases hj
    rw [harr j hj8] at hj
    unfold deprecatedAt at hj
    split at hj
    · rename_i hc
      refine ⟨j, hc.1, hc.2, ?_⟩
      rw [List.getElem?_eq_getElem (by omega)] at hj ⊢
      simpa using hj
    · exact absurd (Option.some.inj hj).symm hx
  · rintro ⟨j, hj, hd, ha⟩
    refine ⟨j, ?_⟩
    rw [harr j (by omega)]
    unfold deprecatedAt
    simp only [hj, hd, and_self, ↓reduceIte, ha, Option.getD_some]

/-- `rfc/ip` reads a held address deprecated exactly when it is in the list `Host::source_for6`
builds. -/
theorem deprecatedAddress_eq (six : Configured6) (small : six.len.val ≤ 8) (v : Whole.Six)
    (hconf : v.configured = configuredOf six) (arr : Std.Array U128 8#usize)
    (harr : ∀ j, j < 8 → arr.val[j]? = some (deprecatedAt six six.len.val j)) (x : U128) (hx : x ≠ 0#u128) :
    v.deprecatedAddress (natBytes 16 x.val) = decide (x ∈ arr.val) := by
  have hA : six.addresses.val.length = 8 := six.addresses.property
  have hB : six.assigned.val.length = 8 := six.assigned.property
  have hD : six.deprecated.val.length = 8 := six.deprecated.property
  rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_deprecated_list six small arr harr x hx]
  unfold Whole.Six.deprecatedAddress
  rw [hconf, List.any_eq_true]
  constructor
  · rintro ⟨e, he, hd⟩
    unfold configuredOf at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have hlen : (placesOf six).length = six.len.val := by
      unfold placesOf; simp only [List.length_zip, List.length_take, hA, hB, hD]; omega
    have hjl : j < six.len.val := by omega
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨haddr, hdep⟩ := hd
    have hp3 : (placesOf six)[j] = (six.addresses.val[j]'(by omega), six.assigned.val[j]'(by omega),
        six.deprecated.val[j]'(by omega)) := by
      simp [placesOf]
    rw [hp3] at haddr hdep
    simp only [cidr6Of] at haddr hdep
    refine ⟨j, hjl, by rw [List.getElem?_eq_getElem (by omega), hdep], ?_⟩
    rw [List.getElem?_eq_getElem (by omega)]
    simp only [Option.map_some, Option.some.injEq]
    exact UScalar.eq_of_val_eq (natBytes16_inj _ _
      (by have := (six.addresses.val[j]'(by omega)).address.hBounds; simpa using this)
      (by have := x.hBounds; simpa using this) haddr)
  · rintro ⟨j, hj, hd, ha⟩
    rw [List.getElem?_eq_getElem (by omega)] at hd ha
    simp only [Option.map_some, Option.some.injEq] at hd ha
    have hlen : (placesOf six).length = six.len.val := by
      unfold placesOf; simp only [List.length_zip, List.length_take, hA, hB, hD]; omega
    have hp3 : (placesOf six)[j]'(by omega) = (six.addresses.val[j]'(by omega),
        six.assigned.val[j]'(by omega), six.deprecated.val[j]'(by omega)) := by
      simp [placesOf]
    refine ⟨⟨cidr6Of (six.addresses.val[j]'(by omega)), six.assigned.val[j]'(by omega),
      six.deprecated.val[j]'(by omega)⟩, ?_, ?_⟩
    · unfold configuredOf
      apply List.mem_map.mpr
      refine ⟨(placesOf six)[j]'(by omega), List.getElem_mem _, ?_⟩
      rw [hp3]
    · simp only [cidr6Of, ha, hd, decide_true, Bool.true_and]

section Answers

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- `Host::source_for6` answers whenever its list of configured addresses fits its places and its
address table can be read. -/
theorem source_for6_returns (small : host.six.len.val ≤ 8)
    (read : ∃ s, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s) (dst : U128) :
    ∃ res, Host.source_for6 mem host dst = ok res := by
  obtain ⟨s, read⟩ := read
  have start : ∀ j, j < 8 → (Array.repeat 8#usize 0#u128).val[j]? =
      some (deprecatedAt host.six (0#usize : Usize).val j) := by
    intro j hj
    unfold deprecatedAt
    simp only [show ¬ (j < (0#usize : Usize).val) from by simp, false_and, ↓reduceIte]
    interval_cases j <;> rfl
  obtain ⟨arr, loop, _⟩ := source_for6_loop_spec host.six small _ _ 0#usize (Nat.zero_le _) rfl start
  obtain ⟨res, run, _⟩ := select_source6_avoiding_rfc s host.v6_len (Array.to_slice arr) dst
  unfold Host.source_for6
  simp only [loop, bind_ok, read, lift]
  exact ⟨res, run⟩

/-- A source `Host::source_for6` answers is not `::`. -/
theorem source_for6_nonzero {dst a : U128} (run : Host.source_for6 mem host dst = ok (some a)) : a ≠ 0#u128 := by
  unfold Host.source_for6 at run
  obtain ⟨arr, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨s, _, run⟩ := Library.bind_ok_inv run
  simp only [lift, bind_ok] at run
  obtain ⟨res, run', chosen⟩ := select_source6_avoiding_rfc s host.v6_len (Array.to_slice arr) dst
  obtain rfl := Library.ok_inj (run.symm.trans run')
  obtain ⟨_, _, valid, is_, _⟩ := chosen
  rintro rfl
  exact valid.1 is_

end Answers

/-- **IP chooses its IPv6 sources as `rfc/ip` says**: in every state IP's invariant holds of,
`Host::source_for6` answers the source `rfc/ip`'s host chooses for `dst` (`Whole.Six.Source6`):
RFC 6724 5 over the addresses it holds, Rule 3 avoiding the deprecated ones. -/
theorem source_for6_rfc {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (dst : U128) :
    ∃ res, Host.source_for6 mem s.host dst = ok res ∧ q.six.Source6 dst.bv (res.map UScalar.bv) := by
  have small := hinv.sixLen
  have h0 : ∀ j, j < 8 → (Array.repeat 8#usize 0#u128).val[j]? =
      some (deprecatedAt s.host.six (0#usize : Usize).val j) := by
    intro j hj
    unfold deprecatedAt
    simp only [show ¬ (j < (0#usize : Usize).val) from by simp, false_and, ↓reduceIte]
    interval_cases j <;> rfl
  obtain ⟨arr, hloop, harr⟩ := source_for6_loop_spec s.host.six small _ _ 0#usize (Nat.zero_le _) rfl h0
  obtain ⟨s6, hs6, -, htake⟩ := hinv.addr6
  obtain ⟨res, hrun, hsel⟩ := select_source6_avoiding_rfc s6 s.host.v6_len (Array.to_slice arr) dst
  refine ⟨res, ?_, ?_⟩
  · unfold Host.source_for6
    simp only [hloop, bind_ok, hs6, lift]
    exact hrun
  · unfold Whole.Six.Source6
    have hcands : q.six.candidates6 = (s6.val.take s.host.v6_len.val).map (candOf (Array.to_slice arr).val) := by
      unfold Whole.Six.candidates6
      rw [hinv.six.held, htake, List.map_map]
      apply List.map_congr_left
      intro e he
      have hne : e.address ≠ 0#u128 := by
        intro h0'
        have := (hinv.cfgOk.addrs6_ok e he).2.2.1
        rw [h0'] at this
        exact this rfl
      simp only [Function.comp_apply, cidr6Of, candOf, toCand6D, addr6_natBytes]
      rw [deprecatedAddress_eq s.host.six small q.six hinv.six.configured arr harr e.address hne,
        Array.val_to_slice]
    rw [hcands]
    exact hsel

end IpLayerRoutes
