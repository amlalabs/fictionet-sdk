import IpLayer.Top.Multicast.MldWriteReportSingle
import IpLayer.Lemmas.SpecFields.Write4

/-! # IPv4 IGMPv2 (RFC 2236) and IPv6 MLDv2 (RFC 3810) verification

This file: `take_set_append`, `take_set_ge`, `swap_remove_spec`, `u32_mem_bv_iff`, `u128_mem_bv_iff`, `has_group4_loop_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_proto_ip fictionet_codec CodecMeaning FictionetSpec.Ip
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerMulticast
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private theorem take_set_append {α : Type} (l : List α) (n : Nat) (x : α) (h : n < l.length) :
    (l.set n x).take (n + 1) = l.take n ++ [x] := by
  apply List.ext_getElem
  · simp; omega
  · intro k hk1 hk2
    have hkl : k < n + 1 := by simp at hk1; omega
    rw [List.getElem_take, List.getElem_set]
    by_cases hkn : k < n
    · have hne : n ≠ k := by omega
      simp only [hne, ↓reduceIte]
      rw [List.getElem_append_left (by simp; omega), List.getElem_take]
    · have hkeq : k = n := by omega
      subst hkeq
      simp only [↓reduceIte]
      rw [List.getElem_append_right (by simp)]
      have hlen : (l.take k).length = k := by simp; omega
      simp [hlen]

private theorem take_set_ge {α : Type} (l : List α) (n i : Nat) (v : α) (h : n ≤ i) :
    (l.set i v).take n = l.take n := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hkn : k < n := by simp at hk1; omega
    rw [List.getElem_take, List.getElem_set, List.getElem_take]
    split_ifs <;> [omega; rfl]

private theorem swap_remove_spec {α : Type} (l : List α) (len idx : Nat) (zero : α)
    (hlen : len ≤ l.length) (hidx : idx < len) (hnodup : (l.take len).Nodup) :
    let last := len - 1
    let l' := (l.set idx l[last]).set last zero
    (l'.take last).Nodup ∧
    ∀ a : α, a ∈ l'.take last ↔ a ∈ l.take len ∧ a ≠ l[idx] := by
  intro last l'
  have hlast_lt : last < l.length := by omega
  have htake_eq : l'.take last = (l.set idx l[last]).take last :=
    take_set_ge (l.set idx l[last]) last last zero (le_refl _)
  have hL_len : (l.take len).length = len := by simp; omega
  have hL'_len : (l'.take last).length = last := by simp [l']; omega
  have hpair := List.pairwise_iff_getElem.mp hnodup
  have hne_of_ne : ∀ i j (hi : i < len) (hj : j < len), i ≠ j → l[i] ≠ l[j] := by
    intro i j hi hj hij
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · have := hpair i j (by omega) (by omega) hlt
      simpa [List.getElem_take] using this
    · have := hpair j i (by omega) (by omega) hgt
      simpa [List.getElem_take] using this.symm
  have hget : ∀ k (hk : k < last), (l'.take last)[k]'(by omega) =
      if idx = k then l[last] else l[k] := by
    intro k hk
    have hk' : k < ((l.set idx l[last]).take last).length := by simp; omega
    have e : (l'.take last)[k]'(by omega) = ((l.set idx l[last]).take last)[k]'hk' := by
      simp only [htake_eq]
    rw [e, List.getElem_take, List.getElem_set]
  constructor
  · unfold List.Nodup
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hget i (by omega), hget j (by omega)]
    split_ifs with h1 h2 h3
    · omega
    · exact hne_of_ne last j (by omega) (by omega) (by omega)
    · exact hne_of_ne i last (by omega) (by omega) (by omega)
    · exact hne_of_ne i j (by omega) (by omega) (by omega)
  · intro a
    rw [List.mem_iff_getElem, List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, hka⟩
      rw [hget k (by omega)] at hka
      split_ifs at hka with h1
      · refine ⟨⟨last, by omega, by simpa [List.getElem_take] using hka⟩, ?_⟩
        rw [← hka]; exact hne_of_ne last idx (by omega) hidx (by omega)
      · refine ⟨⟨k, by omega, by simpa [List.getElem_take] using hka⟩, ?_⟩
        rw [← hka]; exact hne_of_ne k idx (by omega) hidx (by omega)
    · rintro ⟨⟨k, hk, hka⟩, hne⟩
      have hk_lt : k < len := by omega
      have hka' : l[k] = a := by simpa [List.getElem_take] using hka
      have hk_ne_idx : k ≠ idx := by intro e; subst e; exact hne hka'.symm
      by_cases hk_last : k = last
      · subst hk_last
        have hidx_lt : idx < last := by omega
        refine ⟨idx, by omega, ?_⟩
        rw [hget idx hidx_lt]; simp [hka']
      · refine ⟨k, by omega, ?_⟩
        rw [hget k (by omega)]
        have : idx ≠ k := fun e => hk_ne_idx e.symm
        simp [this, hka']

private theorem u32_mem_bv_iff (l : List U32) (g : U32) :
    g ∈ l ↔ g.bv ∈ l.map UScalar.bv := by
  simp only [List.mem_map]
  constructor
  · intro h; exact ⟨g, h, rfl⟩
  · rintro ⟨x, hx, hbv⟩
    have : x = g := UScalar.eq_of_val_eq (congrArg BitVec.toNat hbv)
    rwa [← this]

private theorem u128_mem_bv_iff (l : List U128) (g : U128) :
    g ∈ l ↔ g.bv ∈ l.map UScalar.bv := by
  simp only [List.mem_map]
  constructor
  · intro h; exact ⟨g, h, rfl⟩
  · rintro ⟨x, hx, hbv⟩
    have : x = g := UScalar.eq_of_val_eq (congrArg BitVec.toNat hbv)
    rwa [← this]

private theorem has_group4_loop_spec (groups : Slice U32) (len : Usize) (group : U32)
    (hlen : len.val ≤ groups.length) :
    ∀ (n : Nat) (at' : Usize) (found : Bool),
      len.val - at'.val ≤ n →
      at'.val ≤ len.val →
      (found = true ↔ group ∈ groups.val.take at'.val) →
      multicast.has_group4_loop groups len group at' found ⦃ b =>
        b = true ↔ group ∈ groups.val.take len.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro at' found hle hat hinv
    rw [multicast.has_group4_loop]
    have hnotlt : ¬ at' < len := by scalar_tac
    have hcond : ((at' < len) && (¬ found)) = false := by simp [hnotlt]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    have heq : at'.val = len.val := by omega
    rw [← heq]; exact hinv
  | succ n ih =>
    intro at' found hle hat hinv
    rw [multicast.has_group4_loop]
    cases found with
    | true =>
      have hcond : ((at' < len) && (¬ true)) = false := by simp
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨fun _ => mem_take_of_le groups.val at'.val len.val group hat (hinv.mp rfl), fun _ => trivial⟩
    | false =>
      by_cases hlt : at' < len
      · have hltv : at'.val < len.val := by scalar_tac
        have hcond : ((at' < len) && (¬ false)) = true := by simp [hlt]
        rw [hcond]
        simp only [↓reduceIte]
        step as ⟨x, hx⟩
        let found1 : Bool := decide (x = group)
        have hf1 : (if x = group then ok true else ok false) = ok found1 := by
          by_cases he : x = group <;> simp [found1, he]
        rw [hf1, bind_ok]
        step as ⟨at1, hat1⟩
        have hat1_v : at1.val = at'.val + 1 := by scalar_tac
        have hinv1 : found1 = true ↔ group ∈ groups.val.take at1.val := by
          rw [hat1_v, List.take_succ_eq_append_getElem (by show at'.val < groups.length; omega)]
          simp only [found1, decide_eq_true_eq, List.mem_append, List.mem_singleton]
          have hnb : group ∉ groups.val.take at'.val := fun h => by cases hinv.mpr h
          rw [← hx]
          exact ⟨fun h => Or.inr h.symm, fun h => by rcases h with h1 | h2; exact absurd h1 hnb; exact h2.symm⟩
        exact ih at1 found1 (by omega) (by omega) hinv1
      · have hcond : ((at' < len) && (¬ false)) = false := by simp [hlt]
        rw [hcond]
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        have heq : at'.val = len.val := by scalar_tac
        rw [← heq]; simpa using hinv

private theorem has_group4_spec (groups : Slice U32) (len : Usize) (group : U32)
    (hlen : len.val ≤ groups.length) :
    multicast.has_group4 groups len group ⦃ b =>
      b = true ↔ group ∈ groups.val.take len.val ⦄ := by
  unfold multicast.has_group4
  exact has_group4_loop_spec groups len group hlen len.val 0#usize false
    (by simp) (by simp) (by simp)

/-- RFC 2236 §6 (`Igmp2HostFilter`): `multicast.has_group4` returns `true` iff
`group` is in the active IPv4 membership table, matching the host multicast
filter together with the permanent all-systems group `224.0.0.1`. -/
theorem has_group4_rfc (groups : Slice U32) (len : Usize) (group : U32)
    (hlen : len.val ≤ groups.length) :
    ∃ b, multicast.has_group4 groups len group = ok b ∧
      (b = true ↔ group.bv ∈ (groups.val.take len.val).map UScalar.bv) ∧
      ((group.bv = igmpAllSystems ∨ (MulticastWire.v4IsMulticast group.bv ∧ b = true)) ↔
        Igmp2HostFilter (fun g => g ∈ (groups.val.take len.val).map UScalar.bv) group.bv) := by
  obtain ⟨b, hb, hmem⟩ := ok_of_spec (has_group4_spec groups len group hlen)
  have hbv : b = true ↔ group.bv ∈ (groups.val.take len.val).map UScalar.bv :=
    hmem.trans (u32_mem_bv_iff _ _)
  refine ⟨b, hb, hbv, ?_⟩
  unfold Igmp2HostFilter
  rw [hbv]

/-- An IPv4 group joined: the list of joined groups `groups'`, `len'` holds `group` too. -/
structure Group4Joined (groups : Slice U32) (len : Usize) (group : U32) (groups' : Slice U32) (len' : Usize) :
    Prop where
  length_eq : groups'.length = groups.length
  len_le : len'.val ≤ groups'.length
  nodup : (groups.val.take len.val).Nodup → (groups'.val.take len'.val).Nodup
  transition : Igmp2JoinTransition
    (fun a => a ∈ (groups.val.take len.val).map UScalar.bv)
    (fun a => a ∈ (groups'.val.take len'.val).map UScalar.bv)
    group.bv

/-- An IPv4 group left: the list of joined groups `groups'`, `len'` no longer holds `group`. -/
structure Group4Left (groups : Slice U32) (len : Usize) (group : U32) (groups' : Slice U32) (len' : Usize) :
    Prop where
  length_eq : groups'.length = groups.length
  len_le : len'.val ≤ groups'.length
  nodup : (groups'.val.take len'.val).Nodup
  transition : Igmp2LeaveTransition
    (fun a => a ∈ (groups.val.take len.val).map UScalar.bv)
    (fun a => a ∈ (groups'.val.take len'.val).map UScalar.bv)
    group.bv

/-- An IPv6 group joined: the list of joined groups `groups'`, `len'` holds `group` too. -/
structure Group6Joined (groups : Slice U128) (len : Usize) (group : U128) (groups' : Slice U128) (len' : Usize) :
    Prop where
  length_eq : groups'.length = groups.length
  len_le : len'.val ≤ groups'.length
  nodup : (groups.val.take len.val).Nodup → (groups'.val.take len'.val).Nodup
  transition : Mld2JoinTransition
    (fun a => a ∈ (groups.val.take len.val).map UScalar.bv)
    (fun a => a ∈ (groups'.val.take len'.val).map UScalar.bv)
    group.bv

/-- An IPv6 group left: the list of joined groups `groups'`, `len'` no longer holds `group`. -/
structure Group6Left (groups : Slice U128) (len : Usize) (group : U128) (groups' : Slice U128) (len' : Usize) :
    Prop where
  length_eq : groups'.length = groups.length
  len_le : len'.val ≤ groups'.length
  nodup : (groups'.val.take len'.val).Nodup
  transition : Mld2LeaveTransition
    (fun a => a ∈ (groups.val.take len.val).map UScalar.bv)
    (fun a => a ∈ (groups'.val.take len'.val).map UScalar.bv)
    group.bv

/-- RFC 2236 §§3, 6 (`Igmp2JoinTransition`): `multicast.join_group4` adds a
reportable IPv4 multicast group to the table (preserving `Nodup` and existing
memberships), is idempotent on already-joined groups, and refuses non-reportable
groups (including `224.0.0.1`) or full tables without modifying state. -/
theorem join_group4_rfc (groups : Slice U32) (len : Usize) (group : U32)
    (hlen : len.val ≤ groups.length) :
    ∃ r, multicast.join_group4 groups len group = ok r ∧
      match r.1 with
      | true => Group4Joined groups len group r.2.1 r.2.2
      | false =>
        r.2.1 = groups ∧ r.2.2 = len ∧
        (¬ igmpReportableGroup group.bv ∨
          (len.val = groups.length ∧ group.bv ∉ (groups.val.take len.val).map UScalar.bv)) := by
  have hspec : multicast.join_group4 groups len group ⦃ r =>
      match r.1 with
      | true => Group4Joined groups len group r.2.1 r.2.2
      | false =>
        r.2.1 = groups ∧ r.2.2 = len ∧
        (¬ igmpReportableGroup group.bv ∨
          (len.val = groups.length ∧ group.bv ∉ (groups.val.take len.val).map UScalar.bv)) ⦄ := by
    unfold multicast.join_group4
    step with is_reportable_group4_spec group as ⟨brep, hbrep⟩
    cases brep with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, trivial, Or.inl (fun h => by cases hbrep.mpr h)⟩
    | true =>
      have hrep : igmpReportableGroup group.bv := hbrep.mp rfl
      simp only [↓reduceIte]
      step with has_group4_spec groups len group hlen as ⟨bhas, hbhas⟩
      cases bhas with
      | true =>
        simp only [↓reduceIte, WP.spec_ok]
        have hmem_bv : group.bv ∈ (groups.val.take len.val).map UScalar.bv :=
          (u32_mem_bv_iff _ _).mp (hbhas.mp rfl)
        refine { length_eq := rfl, len_le := hlen, nodup := id, transition := ⟨hrep, fun a => ?_⟩ }
        exact ⟨Or.inl, fun h => by rcases h with h1 | rfl; exact h1; exact hmem_bv⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnotmem : group ∉ groups.val.take len.val := fun h => by cases hbhas.mpr h
        have hnotmem_bv : group.bv ∉ (groups.val.take len.val).map UScalar.bv :=
          fun h => hnotmem ((u32_mem_bv_iff _ _).mpr h)
        by_cases hfull : len ≥ Slice.len groups
        · simp only [hfull, ↓reduceIte, WP.spec_ok]
          have heq : len.val = groups.length := by scalar_tac
          exact ⟨trivial, trivial, Or.inr ⟨heq, hnotmem_bv⟩⟩
        · have hlt : len.val < groups.length := by scalar_tac
          simp only [hfull, ↓reduceIte]
          step as ⟨groups1, hgroups1⟩
          step as ⟨len1, hlen1⟩
          have hlen1_v : len1.val = len.val + 1 := by scalar_tac
          have hg1_val : groups1.val = groups.val.set len.val group := by
            rw [hgroups1, Slice.set_val_eq]
          have hg1_len : groups1.length = groups.length := by
            show groups1.val.length = groups.val.length
            rw [hg1_val, List.length_set]
          have htake : groups1.val.take len1.val = groups.val.take len.val ++ [group] := by
            rw [hg1_val, hlen1_v]
            exact take_set_append groups.val len.val group (by show len.val < groups.length; omega)
          refine { length_eq := hg1_len, len_le := by omega, nodup := ?_, transition := ⟨hrep, fun a => ?_⟩ }
          · intro hnd
            rw [htake, List.nodup_append]
            refine ⟨hnd, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
            simp only [List.mem_singleton] at hy
            subst hy; subst heq
            exact hnotmem hx
          · dsimp only
            rw [htake, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
  exact ok_of_spec hspec

private theorem leave_group4_loop_true (groups : Slice U32) (len : Usize) (group : U32)
    (at' : Usize) :
    multicast.leave_group4_loop groups len group at' true = ok (true, groups, len) := by
  rw [multicast.leave_group4_loop]
  simp

private theorem leave_group4_loop_false (groups : Slice U32) (len : Usize) (group : U32)
    (hlen : len.val ≤ groups.length) (hnodup : (groups.val.take len.val).Nodup) :
    ∀ (n : Nat) (at' : Usize),
      len.val - at'.val ≤ n →
      at'.val ≤ len.val →
      group ∉ groups.val.take at'.val →
      multicast.leave_group4_loop groups len group at' false ⦃ r =>
        match r.1 with
        | true =>
          r.2.1.length = groups.length ∧
          r.2.2.val ≤ r.2.1.length ∧
          (r.2.1.val.take r.2.2.val).Nodup ∧
          ∀ a : U32, a ∈ r.2.1.val.take r.2.2.val ↔ a ∈ groups.val.take len.val ∧ a ≠ group
        | false =>
          r.2.1 = groups ∧ r.2.2 = len ∧ group ∉ groups.val.take len.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro at' hle hat hnb
    rw [multicast.leave_group4_loop]
    have hnotlt : ¬ at' < len := by scalar_tac
    have hcond : ((at' < len) && (¬ false)) = false := by simp [hnotlt]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    have heq : at'.val = len.val := by omega
    rw [← heq]; exact ⟨trivial, trivial, hnb⟩
  | succ n ih =>
    intro at' hle hat hnb
    rw [multicast.leave_group4_loop]
    by_cases hlt : at' < len
    · have hltv : at'.val < len.val := by scalar_tac
      have hcond : ((at' < len) && (¬ false)) = true := by simp [hlt]
      rw [hcond]
      simp only [↓reduceIte]
      step as ⟨x, hx⟩
      by_cases heq : x = group
      · simp only [heq, ↓reduceIte]
        step as ⟨last, hlast⟩
        step as ⟨xlast, hxlast⟩
        step as ⟨groups1, hgroups1⟩
        have hg1_val : groups1.val = groups.val.set at'.val xlast := by
          rw [hgroups1, Slice.set_val_eq]
        have hg1_len : groups1.length = groups.length := by
          show groups1.val.length = groups.val.length
          rw [hg1_val, List.length_set]
        step as ⟨s, hs⟩
        rw [leave_group4_loop_true, WP.spec_ok]
        dsimp only
        have hgv : groups.val.length = groups.length := rfl
        have hlast_eq : last.val = len.val - 1 := by scalar_tac
        have hlast_lt : len.val - 1 < groups.val.length := by omega
        have hxlast' : xlast = groups.val[len.val - 1]'hlast_lt := by
          rw [hxlast]
          exact congrArg (fun k : { k : Nat // k < groups.val.length } => groups.val[k.1]'k.2)
            (Subtype.ext hlast_eq :
              (⟨last.val, by omega⟩ : { k : Nat // k < groups.val.length }) = ⟨len.val - 1, hlast_lt⟩)
        have hs_val : s.val = (groups.val.set at'.val (groups.val[len.val - 1]'hlast_lt)).set (len.val - 1) multicast.NO_GROUP4 := by
          rw [hs, Slice.set_val_eq, hg1_val, hxlast', hlast_eq]
        have hs_len : s.length = groups.length := by
          show s.val.length = groups.val.length
          rw [hs_val, List.length_set, List.length_set]
        have hsr := swap_remove_spec groups.val len.val at'.val multicast.NO_GROUP4 hlen hltv hnodup
        have hidx_eq : groups.val[at'.val] = group := by rw [← hx, heq]
        refine ⟨hs_len, by omega, ?_, ?_⟩
        · rw [hs_val, hlast_eq]; exact hsr.1
        · intro a
          rw [hs_val, hlast_eq, ← hidx_eq]; exact hsr.2 a
      · simp only [heq, ↓reduceIte]
        step as ⟨at1, hat1⟩
        have hat1_v : at1.val = at'.val + 1 := by scalar_tac
        have hnb1 : group ∉ groups.val.take at1.val := by
          rw [hat1_v, List.take_succ_eq_append_getElem (by show at'.val < groups.length; omega)]
          simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨hnb, fun h => heq (by rw [hx, h])⟩
        exact ih at1 (by omega) (by omega) hnb1
    · have hcond : ((at' < len) && (¬ false)) = false := by simp [hlt]
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      have heq : at'.val = len.val := by scalar_tac
      rw [← heq]; exact ⟨trivial, trivial, hnb⟩

/-- RFC 2236 §§3, 6 (`Igmp2LeaveTransition`): `multicast.leave_group4` removes a
reportable IPv4 multicast group from a duplicate-free table (preserving `Nodup`
and all other memberships), and returns `false` without modifying state for
non-reportable groups (including `224.0.0.1`) or absent groups. -/
theorem leave_group4_rfc (groups : Slice U32) (len : Usize) (group : U32)
    (hlen : len.val ≤ groups.length)
    (hnodup : (groups.val.take len.val).Nodup) :
    ∃ r, multicast.leave_group4 groups len group = ok r ∧
      match r.1 with
      | true => Group4Left groups len group r.2.1 r.2.2
      | false =>
        r.2.1 = groups ∧ r.2.2 = len ∧
        (¬ igmpReportableGroup group.bv ∨ group.bv ∉ (groups.val.take len.val).map UScalar.bv) := by
  have hspec : multicast.leave_group4 groups len group ⦃ r =>
      match r.1 with
      | true => Group4Left groups len group r.2.1 r.2.2
      | false =>
        r.2.1 = groups ∧ r.2.2 = len ∧
        (¬ igmpReportableGroup group.bv ∨ group.bv ∉ (groups.val.take len.val).map UScalar.bv) ⦄ := by
    unfold multicast.leave_group4
    step with is_reportable_group4_spec group as ⟨brep, hbrep⟩
    cases brep with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, trivial, Or.inl (fun h => by cases hbrep.mpr h)⟩
    | true =>
      have hrep : igmpReportableGroup group.bv := hbrep.mp rfl
      simp only [↓reduceIte]
      apply WP.spec_mono (leave_group4_loop_false groups len group hlen hnodup len.val 0#usize
        (by simp) (by simp) (by simp))
      rintro ⟨b, groups', len'⟩ hpost
      cases b with
      | false =>
        dsimp only at hpost ⊢
        obtain ⟨rfl, rfl, hnm⟩ := hpost
        exact ⟨rfl, rfl, Or.inr (fun h => hnm ((u32_mem_bv_iff _ _).mpr h))⟩
      | true =>
        dsimp only at hpost ⊢
        obtain ⟨hl, hle, hnd, hall⟩ := hpost
        refine { length_eq := hl, len_le := hle, nodup := hnd, transition := ⟨hrep, fun a => ?_⟩ }
        dsimp only
        let u : U32 := ⟨a⟩
        have hu : u.bv = a := rfl
        rw [← hu, ← u32_mem_bv_iff, ← u32_mem_bv_iff, hall u]
        constructor
        · rintro ⟨hm, hne⟩
          exact ⟨hm, fun heq => hne (UScalar.eq_of_val_eq (congrArg BitVec.toNat heq))⟩
        · rintro ⟨hm, hne⟩
          exact ⟨hm, fun heq => hne (by rw [heq])⟩
  exact ok_of_spec hspec

private theorem has_group6_loop_spec (groups : Slice U128) (len : Usize) (group : U128)
    (hlen : len.val ≤ groups.length) :
    ∀ (n : Nat) (at' : Usize) (found : Bool),
      len.val - at'.val ≤ n →
      at'.val ≤ len.val →
      (found = true ↔ group ∈ groups.val.take at'.val) →
      multicast.has_group6_loop groups len group at' found ⦃ b =>
        b = true ↔ group ∈ groups.val.take len.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro at' found hle hat hinv
    rw [multicast.has_group6_loop]
    have hnotlt : ¬ at' < len := by scalar_tac
    have hcond : ((at' < len) && (¬ found)) = false := by simp [hnotlt]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    have heq : at'.val = len.val := by omega
    rw [← heq]; exact hinv
  | succ n ih =>
    intro at' found hle hat hinv
    rw [multicast.has_group6_loop]
    cases found with
    | true =>
      have hcond : ((at' < len) && (¬ true)) = false := by simp
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨fun _ => mem_take_of_le groups.val at'.val len.val group hat (hinv.mp rfl), fun _ => trivial⟩
    | false =>
      by_cases hlt : at' < len
      · have hltv : at'.val < len.val := by scalar_tac
        have hcond : ((at' < len) && (¬ false)) = true := by simp [hlt]
        rw [hcond]
        simp only [↓reduceIte]
        step as ⟨x, hx⟩
        let found1 : Bool := decide (x = group)
        have hf1 : (if x = group then ok true else ok false) = ok found1 := by
          by_cases he : x = group <;> simp [found1, he]
        rw [hf1, bind_ok]
        step as ⟨at1, hat1⟩
        have hat1_v : at1.val = at'.val + 1 := by scalar_tac
        have hinv1 : found1 = true ↔ group ∈ groups.val.take at1.val := by
          rw [hat1_v, List.take_succ_eq_append_getElem (by show at'.val < groups.length; omega)]
          simp only [found1, decide_eq_true_eq, List.mem_append, List.mem_singleton]
          have hnb : group ∉ groups.val.take at'.val := fun h => by cases hinv.mpr h
          rw [← hx]
          exact ⟨fun h => Or.inr h.symm, fun h => by rcases h with h1 | h2; exact absurd h1 hnb; exact h2.symm⟩
        exact ih at1 found1 (by omega) (by omega) hinv1
      · have hcond : ((at' < len) && (¬ false)) = false := by simp [hlt]
        rw [hcond]
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        have heq : at'.val = len.val := by scalar_tac
        rw [← heq]; simpa using hinv

private theorem has_group6_spec (groups : Slice U128) (len : Usize) (group : U128)
    (hlen : len.val ≤ groups.length) :
    multicast.has_group6 groups len group ⦃ b =>
      b = true ↔ group ∈ groups.val.take len.val ⦄ := by
  unfold multicast.has_group6
  exact has_group6_loop_spec groups len group hlen len.val 0#usize false
    (by simp) (by simp) (by simp)

/-- RFC 3810 §6 (`Mld2HostFilter`): `multicast.has_group6` returns `true` iff
`group` is in the active IPv6 membership table, matching the host multicast
filter together with the permanent link-local all-nodes group `ff02::1`. -/
theorem has_group6_rfc (groups : Slice U128) (len : Usize) (group : U128)
    (hlen : len.val ≤ groups.length) :
    ∃ b, multicast.has_group6 groups len group = ok b ∧
      (b = true ↔ group.bv ∈ (groups.val.take len.val).map UScalar.bv) ∧
      ((group.bv = mldAllNodes ∨ (MulticastWire.v6IsMulticast group.bv.toNat = true ∧ b = true)) ↔
        Mld2HostFilter (fun g => g ∈ (groups.val.take len.val).map UScalar.bv) group.bv) := by
  obtain ⟨b, hb, hmem⟩ := ok_of_spec (has_group6_spec groups len group hlen)
  have hbv : b = true ↔ group.bv ∈ (groups.val.take len.val).map UScalar.bv :=
    hmem.trans (u128_mem_bv_iff _ _)
  refine ⟨b, hb, hbv, ?_⟩
  unfold Mld2HostFilter
  rw [hbv]

/-- RFC 3810 §§3, 6 (`Mld2JoinTransition`): `multicast.join_group6` adds a
reportable IPv6 multicast group to the table (preserving `Nodup` and existing
memberships), is idempotent on already-joined groups, and refuses non-reportable
groups (including `ff02::1` and scopes 0 and 1) or full tables without
modifying state. -/
theorem join_group6_rfc (groups : Slice U128) (len : Usize) (group : U128)
    (hlen : len.val ≤ groups.length) :
    ∃ r, multicast.join_group6 groups len group = ok r ∧
      match r.1 with
      | true => Group6Joined groups len group r.2.1 r.2.2
      | false =>
        r.2.1 = groups ∧ r.2.2 = len ∧
        (¬ mldReportableGroup group.bv ∨
          (len.val = groups.length ∧ group.bv ∉ (groups.val.take len.val).map UScalar.bv)) := by
  have hspec : multicast.join_group6 groups len group ⦃ r =>
      match r.1 with
      | true => Group6Joined groups len group r.2.1 r.2.2
      | false =>
        r.2.1 = groups ∧ r.2.2 = len ∧
        (¬ mldReportableGroup group.bv ∨
          (len.val = groups.length ∧ group.bv ∉ (groups.val.take len.val).map UScalar.bv)) ⦄ := by
    unfold multicast.join_group6
    step with is_reportable_group6_spec group as ⟨brep, hbrep⟩
    cases brep with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, trivial, Or.inl (fun h => by cases hbrep.mpr h)⟩
    | true =>
      have hrep : mldReportableGroup group.bv := hbrep.mp rfl
      simp only [↓reduceIte]
      step with has_group6_spec groups len group hlen as ⟨bhas, hbhas⟩
      cases bhas with
      | true =>
        simp only [↓reduceIte, WP.spec_ok]
        have hmem_bv : group.bv ∈ (groups.val.take len.val).map UScalar.bv :=
          (u128_mem_bv_iff _ _).mp (hbhas.mp rfl)
        refine { length_eq := rfl, len_le := hlen, nodup := id, transition := ⟨hrep, fun a => ?_⟩ }
        exact ⟨Or.inl, fun h => by rcases h with h1 | rfl; exact h1; exact hmem_bv⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnotmem : group ∉ groups.val.take len.val := fun h => by cases hbhas.mpr h
        have hnotmem_bv : group.bv ∉ (groups.val.take len.val).map UScalar.bv :=
          fun h => hnotmem ((u128_mem_bv_iff _ _).mpr h)
        by_cases hfull : len ≥ Slice.len groups
        · simp only [hfull, ↓reduceIte, WP.spec_ok]
          have heq : len.val = groups.length := by scalar_tac
          exact ⟨trivial, trivial, Or.inr ⟨heq, hnotmem_bv⟩⟩
        · have hlt : len.val < groups.length := by scalar_tac
          simp only [hfull, ↓reduceIte]
          step as ⟨groups1, hgroups1⟩
          step as ⟨len1, hlen1⟩
          have hlen1_v : len1.val = len.val + 1 := by scalar_tac
          have hg1_val : groups1.val = groups.val.set len.val group := by
            rw [hgroups1, Slice.set_val_eq]
          have hg1_len : groups1.length = groups.length := by
            show groups1.val.length = groups.val.length
            rw [hg1_val, List.length_set]
          have htake : groups1.val.take len1.val = groups.val.take len.val ++ [group] := by
            rw [hg1_val, hlen1_v]
            exact take_set_append groups.val len.val group (by show len.val < groups.length; omega)
          refine { length_eq := hg1_len, len_le := by omega, nodup := ?_, transition := ⟨hrep, fun a => ?_⟩ }
          · intro hnd
            rw [htake, List.nodup_append]
            refine ⟨hnd, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
            simp only [List.mem_singleton] at hy
            subst hy; subst heq
            exact hnotmem hx
          · dsimp only
            rw [htake, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
  exact ok_of_spec hspec

private theorem leave_group6_loop_true (groups : Slice U128) (len : Usize) (group : U128)
    (at' : Usize) :
    multicast.leave_group6_loop groups len group at' true = ok (true, groups, len) := by
  rw [multicast.leave_group6_loop]
  simp

private theorem leave_group6_loop_false (groups : Slice U128) (len : Usize) (group : U128)
    (hlen : len.val ≤ groups.length) (hnodup : (groups.val.take len.val).Nodup) :
    ∀ (n : Nat) (at' : Usize),
      len.val - at'.val ≤ n →
      at'.val ≤ len.val →
      group ∉ groups.val.take at'.val →
      multicast.leave_group6_loop groups len group at' false ⦃ r =>
        match r.1 with
        | true =>
          r.2.1.length = groups.length ∧
          r.2.2.val ≤ r.2.1.length ∧
          (r.2.1.val.take r.2.2.val).Nodup ∧
          ∀ a : U128, a ∈ r.2.1.val.take r.2.2.val ↔ a ∈ groups.val.take len.val ∧ a ≠ group
        | false =>
          r.2.1 = groups ∧ r.2.2 = len ∧ group ∉ groups.val.take len.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro at' hle hat hnb
    rw [multicast.leave_group6_loop]
    have hnotlt : ¬ at' < len := by scalar_tac
    have hcond : ((at' < len) && (¬ false)) = false := by simp [hnotlt]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    have heq : at'.val = len.val := by omega
    rw [← heq]; exact ⟨trivial, trivial, hnb⟩
  | succ n ih =>
    intro at' hle hat hnb
    rw [multicast.leave_group6_loop]
    by_cases hlt : at' < len
    · have hltv : at'.val < len.val := by scalar_tac
      have hcond : ((at' < len) && (¬ false)) = true := by simp [hlt]
      rw [hcond]
      simp only [↓reduceIte]
      step as ⟨x, hx⟩
      by_cases heq : x = group
      · simp only [heq, ↓reduceIte]
        step as ⟨last, hlast⟩
        step as ⟨xlast, hxlast⟩
        step as ⟨groups1, hgroups1⟩
        have hg1_val : groups1.val = groups.val.set at'.val xlast := by
          rw [hgroups1, Slice.set_val_eq]
        have hg1_len : groups1.length = groups.length := by
          show groups1.val.length = groups.val.length
          rw [hg1_val, List.length_set]
        step as ⟨s, hs⟩
        rw [leave_group6_loop_true, WP.spec_ok]
        dsimp only
        have hgv : groups.val.length = groups.length := rfl
        have hlast_eq : last.val = len.val - 1 := by scalar_tac
        have hlast_lt : len.val - 1 < groups.val.length := by omega
        have hxlast' : xlast = groups.val[len.val - 1]'hlast_lt := by
          rw [hxlast]
          exact congrArg (fun k : { k : Nat // k < groups.val.length } => groups.val[k.1]'k.2)
            (Subtype.ext hlast_eq :
              (⟨last.val, by omega⟩ : { k : Nat // k < groups.val.length }) = ⟨len.val - 1, hlast_lt⟩)
        have hs_val : s.val = (groups.val.set at'.val (groups.val[len.val - 1]'hlast_lt)).set (len.val - 1) multicast.NO_GROUP6 := by
          rw [hs, Slice.set_val_eq, hg1_val, hxlast', hlast_eq]
        have hs_len : s.length = groups.length := by
          show s.val.length = groups.val.length
          rw [hs_val, List.length_set, List.length_set]
        have hsr := swap_remove_spec groups.val len.val at'.val multicast.NO_GROUP6 hlen hltv hnodup
        have hidx_eq : groups.val[at'.val] = group := by rw [← hx, heq]
        refine ⟨hs_len, by omega, ?_, ?_⟩
        · rw [hs_val, hlast_eq]; exact hsr.1
        · intro a
          rw [hs_val, hlast_eq, ← hidx_eq]; exact hsr.2 a
      · simp only [heq, ↓reduceIte]
        step as ⟨at1, hat1⟩
        have hat1_v : at1.val = at'.val + 1 := by scalar_tac
        have hnb1 : group ∉ groups.val.take at1.val := by
          rw [hat1_v, List.take_succ_eq_append_getElem (by show at'.val < groups.length; omega)]
          simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨hnb, fun h => heq (by rw [hx, h])⟩
        exact ih at1 (by omega) (by omega) hnb1
    · have hcond : ((at' < len) && (¬ false)) = false := by simp [hlt]
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      have heq : at'.val = len.val := by scalar_tac
      rw [← heq]; exact ⟨trivial, trivial, hnb⟩

/-- RFC 3810 §§3, 6 (`Mld2LeaveTransition`): `multicast.leave_group6` removes a
reportable IPv6 multicast group from a duplicate-free table (preserving `Nodup`
and all other memberships), and returns `false` without modifying state for
non-reportable groups (including `ff02::1` and scopes 0 and 1) or absent groups. -/
theorem leave_group6_rfc (groups : Slice U128) (len : Usize) (group : U128)
    (hlen : len.val ≤ groups.length)
    (hnodup : (groups.val.take len.val).Nodup) :
    ∃ r, multicast.leave_group6 groups len group = ok r ∧
      match r.1 with
      | true => Group6Left groups len group r.2.1 r.2.2
      | false =>
        r.2.1 = groups ∧ r.2.2 = len ∧
        (¬ mldReportableGroup group.bv ∨ group.bv ∉ (groups.val.take len.val).map UScalar.bv) := by
  have hspec : multicast.leave_group6 groups len group ⦃ r =>
      match r.1 with
      | true => Group6Left groups len group r.2.1 r.2.2
      | false =>
        r.2.1 = groups ∧ r.2.2 = len ∧
        (¬ mldReportableGroup group.bv ∨ group.bv ∉ (groups.val.take len.val).map UScalar.bv) ⦄ := by
    unfold multicast.leave_group6
    step with is_reportable_group6_spec group as ⟨brep, hbrep⟩
    cases brep with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, trivial, Or.inl (fun h => by cases hbrep.mpr h)⟩
    | true =>
      have hrep : mldReportableGroup group.bv := hbrep.mp rfl
      simp only [↓reduceIte]
      apply WP.spec_mono (leave_group6_loop_false groups len group hlen hnodup len.val 0#usize
        (by simp) (by simp) (by simp))
      rintro ⟨b, groups', len'⟩ hpost
      cases b with
      | false =>
        dsimp only at hpost ⊢
        obtain ⟨rfl, rfl, hnm⟩ := hpost
        exact ⟨rfl, rfl, Or.inr (fun h => hnm ((u128_mem_bv_iff _ _).mpr h))⟩
      | true =>
        dsimp only at hpost ⊢
        obtain ⟨hl, hle, hnd, hall⟩ := hpost
        refine { length_eq := hl, len_le := hle, nodup := hnd, transition := ⟨hrep, fun a => ?_⟩ }
        dsimp only
        let u : U128 := ⟨a⟩
        have hu : u.bv = a := rfl
        rw [← hu, ← u128_mem_bv_iff, ← u128_mem_bv_iff, hall u]
        constructor
        · rintro ⟨hm, hne⟩
          exact ⟨hm, fun heq => hne (UScalar.eq_of_val_eq (congrArg BitVec.toNat heq))⟩
        · rintro ⟨hm, hne⟩
          exact ⟨hm, fun heq => hne (by rw [heq])⟩
  exact ok_of_spec hspec

/-! ## Part 5. Multicast packet encoders (RFC 2236 §§2, 3, 6; RFC 3810 §§3, 5, 6.1, 6.3) -/

/-- RFC 2236 §§2, 3, 6 (`Igmp2JoinReport`, `Igmp2QueryResponse`):
`multicast.write_igmp_report_packet` writes a complete 28-octet IPv4-encapsulated
IGMPv2 Version 2 Membership Report (TTL 1, protocol 2, destination `group`,
encoded V2 Report payload) whenever `group` is reportable and `out.length ≥ 28`,
and otherwise returns `none` leaving `out` unchanged. -/
theorem write_igmp_report_packet_rfc (src group : U32) (out : Slice U8) :
    ∃ r, multicast.write_igmp_report_packet src group out = ok r ∧
      match r.1 with
      | some n =>
        igmpReportableGroup group.bv ∧
        n.val = 28 ∧ n.val ≤ out.length ∧ r.2.length = out.length ∧
        ∃ d, Ipv4Encodes d (List.map (fun x : U8 => UInt8.ofBitVec x.bv) (r.2.val.take n.val)) ∧
          d.header.src = src.bv ∧
          Igmp2JoinReport group.bv d.header.dst d.header.ttl.toNat d.header.protocol.toNat d.payload ∧
          (∀ (joined : BitVec 32 → Prop) (q : Igmp2Message),
            q.kind = .query → joined group.bv → (q.group = 0#32 ∨ q.group = group.bv) →
            Igmp2QueryResponse joined q group.bv d.header.dst
              d.header.ttl.toNat d.header.protocol.toNat d.payload)
      | none =>
        r.2 = out ∧ (¬ igmpReportableGroup group.bv ∨ out.length < 28) := by
  have hspec : multicast.write_igmp_report_packet src group out ⦃ r =>
      match r.1 with
      | some n =>
        igmpReportableGroup group.bv ∧
        n.val = 28 ∧ n.val ≤ out.length ∧ r.2.length = out.length ∧
        ∃ d, Ipv4Encodes d (wire (r.2.val.take n.val)) ∧
          d.header.src = src.bv ∧
          Igmp2JoinReport group.bv d.header.dst d.header.ttl.toNat d.header.protocol.toNat d.payload ∧
          (∀ (joined : BitVec 32 → Prop) (q : Igmp2Message),
            q.kind = .query → joined group.bv → (q.group = 0#32 ∨ q.group = group.bv) →
            Igmp2QueryResponse joined q group.bv d.header.dst
              d.header.ttl.toNat d.header.protocol.toNat d.payload)
      | none =>
        r.2 = out ∧ (¬ igmpReportableGroup group.bv ∨ out.length < 28) ⦄ := by
    have hav : out.val.length = out.length := rfl
    unfold multicast.write_igmp_report_packet
    step with is_reportable_group4_spec group as ⟨brep, hbrep⟩
    cases brep with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, Or.inl (fun h => by cases hbrep.mpr h)⟩
    | true =>
      have hrep : igmpReportableGroup group.bv := hbrep.mp rfl
      simp only [↓reduceIte]
      have h20 : ipv4.HEADER_MIN.val = 20 := by rw [k_ipv4_hdr_min]; rfl
      obtain ⟨i1, hi1_ok, hi1⟩ := ok_of_spec
        (show multicast.IGMP_PACKET_LEN ⦃ x => x = 28#usize ⦄ by rw [k_igmp_pkt_len, WP.spec_ok])
      rw [hi1_ok, bind_ok]
      have hi1_v : i1.val = 28 := by rw [hi1]; rfl
      by_cases hshort : Slice.len out < i1
      · simp only [hshort, ↓reduceIte, WP.spec_ok]
        exact ⟨trivial, Or.inr (by scalar_tac)⟩
      · have hout28 : 28 ≤ out.length := by scalar_tac
        simp only [hshort, ↓reduceIte]
        step as ⟨s, back, hs, hsl, hback⟩
        have hs8 : s.length = 8 := by scalar_tac
        step with igmp_write_spec s { kind := .V2Report, max_resp_time := 0#u8, group := group }
          as ⟨b1, s1, hwr1⟩
        cases b1 with
        | false =>
          have := hwr1.2
          unfold igmpHeaderLen at this
          omega
        | true =>
          obtain ⟨_, hs1_len, henc_igmp⟩ := hwr1
          have hs1_len8 : s1.length = 8 := by omega
          have hs1_take : s1.val.take igmpHeaderLen = s1.val :=
            List.take_of_length_le (by show s1.length ≤ igmpHeaderLen; unfold igmpHeaderLen; omega)
          simp only [↓reduceIte]
          rw [hs1_take] at henc_igmp
          set out1 := back s1
          have hout1_val : out1.val = out.val.setSlice! 20 s1.val := by
            show (back s1).val = _
            rw [hback, Slice.setSlice!_val, h20]
          have hout1_len : out1.length = out.length := by
            show out1.val.length = out.val.length
            rw [hout1_val, List.length_setSlice!]
          step as ⟨s2, back1, hs2, hs2l, hback1⟩
          have hs2_val : s2.val = out1.val.take 28 := by rw [hi1_v] at hs2; simpa [List.slice] using hs2
          have hs2_len : s2.length = 28 := by scalar_tac
          have hs2_drop : s2.val.drop 20 = s1.val := by
            rw [hs2_val, hout1_val]
            have hs1v : s1.val.length = 8 := hs1_len8
            rw [Ipv4Write.setSlice_wr _ _ _ (by rw [hav, hs1v]; omega)]
            unfold Ipv4Write.wr
            have h1 : (out.val.take 20).length = 20 := by rw [List.length_take, hav]; omega
            rw [List.take_append_of_le_length (by rw [List.length_append, h1, hs1v]),
              List.take_of_length_le (by rw [List.length_append, h1, hs1v]),
              List.drop_left' h1]
          step with Ipv4Write.ipv4_header_write s2
            { tos := 0#u8, identification := 0#u16, dont_fragment := true,
              ttl := 1#u8, protocol := igmp.PROTOCOL, source := src, destination := group }
            as ⟨b2, s3, hwr2⟩
          cases b2 with
          | false => exact absurd ⟨by omega, by omega⟩ hwr2.2
          | true =>
            obtain ⟨d, hde⟩ := Ipv4Write.HeaderWritten.of (out := s2) (out' := s3)
              (o := { tos := 0#u8, identification := 0#u16, dont_fragment := true,
                      ttl := 1#u8, protocol := igmp.PROTOCOL, source := src, destination := group }) hwr2
            have hs3_len := hde.length_eq
            have hd_enc := hde.encodes; have hd_ttl := hde.ttl_eq; have hd_proto := hde.protocol_eq
            have hd_src := hde.src_eq; have hd_dst := hde.dst_eq; have hd_pay := hde.payload_eq
            simp only [↓reduceIte, WP.spec_ok]
            set out2 := back1 s3
            have hout2_val : out2.val = out1.val.setSlice! 0 s3.val := by
              show (back1 s3).val = _
              rw [hback1]
            have hav1 : out1.val.length = out1.length := rfl
            have hs3v : s3.val.length = 28 := by show s3.length = 28; omega
            have hout2_len : out2.length = out.length := by
              show out2.val.length = out.val.length
              rw [hout2_val, List.length_setSlice!]; exact hout1_len
            have hout2_take : out2.val.take 28 = s3.val := by
              rw [hout2_val, Ipv4Write.setSlice_wr _ _ _ (by rw [hav1, hs3v]; omega),
                Ipv4Write.wr_zero, List.take_left' hs3v]
            have hd_pay' : d.payload = wire s1.val := by
              rw [hd_pay, ← List.map_drop, hs2_drop]
            have hd_src' : d.header.src = src.bv := BitVec.eq_of_toNat_eq hd_src
            have hd_dst' : d.header.dst = group.bv := BitVec.eq_of_toNat_eq hd_dst
            have hd_ttl' : d.header.ttl.toNat = 1 := hd_ttl
            have hd_proto' : d.header.protocol.toNat = igmpProtocol := by
              rw [hd_proto, k_igmp_proto]; rfl
            have henc_pay : Igmp2Encodes { kind := .v2Report, maxRespTime := 0#8, group := group.bv }
                d.payload := by
              rw [hd_pay']; simpa [igmpKindOf] using henc_igmp
            refine ⟨hrep, hi1_v, by omega, hout2_len, d, ?_, hd_src',
              ⟨hrep, hd_dst', hd_ttl', hd_proto', henc_pay⟩,
              fun joined q hqk hjoined hqg =>
                ⟨hqk, hrep, hjoined, hqg, hd_dst', hd_ttl', hd_proto', henc_pay⟩⟩
            rw [hi1_v, hout2_take]
            exact hd_enc
  exact ok_of_spec hspec

end IpLayerMulticast
