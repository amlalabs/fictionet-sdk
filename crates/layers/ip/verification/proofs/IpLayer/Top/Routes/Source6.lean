import IpLayer.Top.Routes.SelectSource6Loop
import IpLayer.Inv.IpInv

/-! # IP chooses its IPv6 sources as `rfc/ip` says (`Whole.Six.Source6`)

`source_for6_rfc`: in every state IP's invariant holds of, `Host::source_for6` answers the source
`rfc/ip`'s host chooses (`Whole.Six.Source6`): RFC 6724 5's choice over the addresses IP holds,
Rule 3 avoiding those the link reported deprecated (RFC 4862 5.5.4). `Host::source_for6` lists
the configured addresses marked deprecated, zero in the other places (`source_for6_loop_spec`);
zero is never a held address, so an address IP holds is in that list exactly when a configured
place of it is marked so (`mem_deprecated_list`), which is when `rfc/ip` reads it deprecated
(`deprecatedAddress_eq`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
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

/-- Some configured place of `x` is marked deprecated. -/
def markedDeprecated (six : Configured6) (x : U128) : Prop :=
  ∃ j, j < six.len.val ∧ six.deprecated.val[j]? = some true ∧ (six.addresses.val[j]?.map (·.address)) = some x

open Classical in
/-- `rfc/ip` reads an address deprecated exactly when a configured place of it is marked so. -/
theorem deprecatedAddress_eq (six : Configured6) (small : six.len.val ≤ 8) (v : Whole.Six)
    (hconf : v.configured = configuredOf six) (x : U128) :
    v.deprecatedAddress (natBytes 16 x.val) = decide (markedDeprecated six x) := by
  have hA : six.addresses.val.length = 8 := six.addresses.property
  have hB : six.assigned.val.length = 8 := six.assigned.property
  have hD : six.deprecated.val.length = 8 := six.deprecated.property
  have hU : six.duplicate.val.length = 8 := six.duplicate.property
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold markedDeprecated
  unfold Whole.Six.deprecatedAddress
  rw [hconf, List.any_eq_true]
  constructor
  · rintro ⟨e, he, hd⟩
    unfold configuredOf at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have hlen : (placesOf six).length = six.len.val := by
      unfold placesOf; simp only [List.length_zip, List.length_take, hA, hB, hD, hU]; omega
    have hjl : j < six.len.val := by omega
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨haddr, hdep⟩ := hd
    have hp3 : (placesOf six)[j] = (six.addresses.val[j]'(by omega), six.assigned.val[j]'(by omega),
        six.deprecated.val[j]'(by omega), six.duplicate.val[j]'(by omega)) := by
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
      unfold placesOf; simp only [List.length_zip, List.length_take, hA, hB, hD, hU]; omega
    have hp3 : (placesOf six)[j]'(by omega) = (six.addresses.val[j]'(by omega),
        six.assigned.val[j]'(by omega), six.deprecated.val[j]'(by omega), six.duplicate.val[j]'(by omega)) := by
      simp [placesOf]
    refine ⟨⟨cidr6Of (six.addresses.val[j]'(by omega)), six.assigned.val[j]'(by omega),
      six.deprecated.val[j]'(by omega), six.duplicate.val[j]'(by omega)⟩, ?_, ?_⟩
    · unfold configuredOf
      apply List.mem_map.mpr
      refine ⟨(placesOf six)[j]'(by omega), List.getElem_mem _, ?_⟩
      rw [hp3]
    · simp only [cidr6Of, ha, hd, decide_true, Bool.true_and]

/-- `Host::configured6` reads the host's configured IPv6 table. -/
theorem host_configured6_eq {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Host.configured6 mem host = ok host.six := rfl

/-- RFC 6724 5 chooses the same source from two lists with the same candidates (RFC 6724 4). -/
theorem select6_congr {a b : List Ip6Candidate} {dst : BitVec 128} {res : Option (BitVec 128)}
    (same : ∀ c, rfc6724CandidateValid6 c → (c ∈ a ↔ c ∈ b)) (chosen : Rfc6724SourceSelect6 a dst res) :
    Rfc6724SourceSelect6 b dst res := by
  cases res with
  | none => exact fun c there valid => chosen c ((same c valid).2 there) valid
  | some addr =>
    obtain ⟨s, there, valid, address, best⟩ := chosen
    exact ⟨s, (same s valid).1 there, valid, address, fun c there valid => best c ((same c valid).2 there) valid⟩

open Classical in
/-- A held address as a candidate source, deprecated when a configured place of it is marked so. -/
noncomputable def heldCandidate6 (six : Configured6) (c : Cidr6) : Ip6Candidate :=
  toCand6D (decide (markedDeprecated six c.address)) c

/-- `Host::source_for6` makes RFC 6724 5's choice over the held IPv6 addresses, avoiding those
marked deprecated in `host.six`. -/
theorem source_for6_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {s6 : Slice Cidr6}
    (hs6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (small : h.six.len.val ≤ 8) (dst : U128) :
    ∃ res, Host.source_for6 mem h dst = ok res ∧
      Rfc6724SourceSelect6 ((s6.val.take h.v6_len.val).map (heldCandidate6 h.six)) dst.bv
        (res.map UScalar.bv) := by
  have h0 : ∀ j, j < 8 → (Array.repeat 8#usize 0#u128).val[j]? =
      some (deprecatedAt h.six (0#usize : Usize).val j) := by
    intro j hj
    unfold deprecatedAt
    simp only [show ¬ (j < (0#usize : Usize).val) from by simp, false_and, ↓reduceIte]
    interval_cases j <;> rfl
  obtain ⟨arr, hloop, harr⟩ := source_for6_loop_spec h.six small _ _ 0#usize (Nat.zero_le _) rfl h0
  obtain ⟨res, hrun, hsel⟩ := select_source6_avoiding_rfc s6 h.v6_len (Array.to_slice arr) dst
  refine ⟨res, ?_, select6_congr (fun c valid => ?_) hsel⟩
  · unfold Host.source_for6
    simp only [hloop, bind_ok, hs6, lift]
    exact hrun
  · have same : ∀ e : Cidr6, e.address.bv ≠ 0#128 →
        candOf (Array.to_slice arr).val e = heldCandidate6 h.six e := by
      intro e nonzero
      unfold candOf heldCandidate6
      congr 1
      rw [decide_eq_decide, Array.val_to_slice]
      exact mem_deprecated_list h.six small arr harr e.address
        fun zero => nonzero (by rw [zero]; rfl)
    simp only [List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, he, (same e valid.1).symm⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, he, same e valid.1⟩

/-- The source `Host::source_for6` answers is an address the host holds. It answers none only when each address
the host holds is `::` or a group. -/
theorem source_for6_held {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {e6 : Addresses6}
    (addresses : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = e6.held)
    (small : host.six.len.val ≤ 8) (dst : U128) :
    ∃ res, Host.source_for6 mem host dst = ok res ∧
      (∀ own, res = some own → ∃ e ∈ e6.held, own = e.address) ∧
      (res = none → ∀ e ∈ e6.held, e.address.val ≠ 0 → v6IsMulticast e.address.val = true) := by
  obtain ⟨s6, read, -, held⟩ := addresses
  obtain ⟨res, run, chosen⟩ := source_for6_spec read small dst
  rw [held] at chosen
  refine ⟨res, run, ?_, ?_⟩
  · rintro own rfl
    obtain ⟨_, among, -, same, -⟩ := chosen
    obtain ⟨e, entry, rfl⟩ := List.mem_map.mp among
    exact ⟨e, entry, UScalar.eq_of_val_eq (congrArg BitVec.toNat same).symm⟩
  · rintro rfl e entry zero
    by_contra unicast
    exact chosen _ (List.mem_map_of_mem entry)
      ⟨fun h => zero (by simpa [heldCandidate6, toCand6D] using congrArg BitVec.toNat h),
        fun h => unicast (decide_eq_true h)⟩

/-- A source `Host::source_for6` answers is not `::`. -/
theorem source_for6_nonzero {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {dst a : U128} (run : Host.source_for6 mem host dst = ok (some a)) :
    a ≠ 0#u128 := by
  unfold Host.source_for6 at run
  obtain ⟨arr, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨s, _, run⟩ := Library.bind_ok_inv run
  simp only [lift, bind_ok] at run
  obtain ⟨res, run', chosen⟩ := select_source6_avoiding_rfc s host.v6_len (Array.to_slice arr) dst
  obtain rfl := Library.ok_inj (run.symm.trans run')
  obtain ⟨_, _, valid, is_, _⟩ := chosen
  rintro rfl
  exact valid.1 is_

/-- **IP chooses its IPv6 sources as `rfc/ip` says**: in every state IP's invariant holds of,
`Host::source_for6` answers the source `rfc/ip`'s host chooses for `dst` (`Whole.Six.Source6`):
RFC 6724 5 over the addresses it holds, Rule 3 avoiding the deprecated ones. -/
theorem source_for6_rfc {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (dst : U128) :
    ∃ res, Host.source_for6 mem s.host dst = ok res ∧ q.six.Source6 dst.bv (res.map UScalar.bv) := by
  obtain ⟨s6, hs6, -, htake⟩ := hinv.addr6
  obtain ⟨res, hrun, hsel⟩ := source_for6_spec hs6 hinv.sixLen dst
  refine ⟨res, hrun, ?_⟩
  unfold Whole.Six.Source6
  have hcands : q.six.candidates6 = (s6.val.take s.host.v6_len.val).map (heldCandidate6 s.host.six) := by
    unfold Whole.Six.candidates6
    rw [hinv.six.held, htake, List.map_map]
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply, cidr6Of, heldCandidate6, toCand6D, addr6_natBytes]
    rw [deprecatedAddress_eq s.host.six hinv.sixLen q.six hinv.six.configured e.address]
  rw [hcands]
  exact hsel

end IpLayerRoutes
