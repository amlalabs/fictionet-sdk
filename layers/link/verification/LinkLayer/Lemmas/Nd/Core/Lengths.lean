import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Results
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.StationSend

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

Proves every core Neighbor Discovery query, mutation, queue helper, state
transition, API call, timer sweep, and `prune_owed` of `ArrayLink`
against `Link.Calls.Step` and `StateInv`:

1. `nd.Nd` query and mutation specs (`owned`, `own_place`, `listens`,
   `assigned_source`, `has_tentative`, `place`, `entry`, `resolved`,
   `active_count`, `first_empty`, `first_stale`, `earliest_inactive`, `victim`,
   `is_router`, `dest_place`, `set_dest`, `drop_router`).
2. Owed and owed-up queue helpers (`schedule`, `owe_up`, `drop_owed_na`,
   `drop_owed_na_to`, `drop_oldest_unresolved`,
   `resolve_owed_na`, `ready_owed_offset`).
3. ND state transitions and API calls (`next_due`, `remove_router`,
   `found_duplicate`, `refresh_deadlines`, `router_place`, `router_victim`,
   `router_lifetime`, `apply6`, `resolve6`, `sending6`, `wrapping6`,
   `confirm6`, `request`, `report`, `parameters`).
4. Timers and `prune_owed` (`dad_timer`, `neighbour_timer`, `timers`,
   `prune_owed`). The upward pull is proved in `LinkLayerTop`.

This file: `own_len_4`, `cache_len_8`, `routers_len_2`, `dests_len_8`, `array_set_val`, `cache_len_eq`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdCore

/-! ## Local decidability and basic length/projection helpers -/

local instance : DecidableEq nd.OwnState := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance : DecidableEq nd.Reach := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance : DecidableEq nd.Solicit := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance : DecidableEq nd.IsRouter := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance : DecidableEq nd.Routers := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance : DecidableEq nd.Queued := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance : DecidableEq nd.Enabled := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance : DecidableEq ndwire.TargetLink := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance : DecidableEq discovery.Confirmed := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

theorem own_len_4 (n : ArrayNd) : n.own.val.length = 4 := n.own.property
theorem cache_len_8 (n : ArrayNd) : n.cache.val.length = 8 := n.cache.property
theorem routers_len_2 (n : ArrayNd) : n.routers.val.length = 2 := n.routers.property
theorem dests_len_8 (n : ArrayNd) : n.dests.val.length = 8 := n.dests.property
theorem array_set_val {α : Type} {n : Usize} (a : Std.Array α n) (i : Usize) (v : α) :
    (a.set i v).val = a.val.set i.val v := by
  simp [Std.Array.set]

theorem cache_len_eq (n : ArrayNd) :
    nd.Nd.cache_len Mem n = ok 8#usize := by
  unfold nd.Nd.cache_len
  simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok, ok.injEq]
  apply UScalar.eq_of_val_eq
  simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]

theorem routers_len_eq (n : ArrayNd) :
    nd.Nd.routers_len Mem n = ok 2#usize := by
  unfold nd.Nd.routers_len
  simp only [mem_routers_ref, array_as_ref_eq, Std.bind_ok, ok.injEq]
  apply UScalar.eq_of_val_eq
  simp [Slice.len, Slice.length, Array.val_to_slice, routers_len_2]

/-- Silent step predicate at time `t` (no below/above/up/down I/O). -/
abbrev SilentAt := LinkLayerState.LinkSilentAt

theorem silentAt_append {c : _root_.Link.Calls.Config} {t : Nat} {es₁ es₂ : List _root_.Link.Calls.Ev}
    (h₁ : ∀ e ∈ es₁, SilentAt c t e) (h₂ : ∀ e ∈ es₂, SilentAt c t e) :
    ∀ e ∈ es₁ ++ es₂, SilentAt c t e := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact h₁ e h
  · exact h₂ e h

/-- Preservation of the 5 Router Solicitation fields needed by `SolicitAtInv` (with
`solicit_at` either unchanged or cleared to `U64.MAX`). -/
abbrev RsFieldsUnchangedOrCleared := LinkLayerState.RsFieldsKept

theorem rsFieldsUnchangedOrCleared_refl (s : ArrayLink) : RsFieldsUnchangedOrCleared s s :=
  { solicitations := rfl, enabled_at := rfl, rs_delay := rfl, last_rs := rfl, solicit_at := Or.inl rfl }

theorem rsFieldsUnchangedOrCleared_trans {s₁ s₂ s₃ : ArrayLink}
    (h1 : RsFieldsUnchangedOrCleared s₁ s₂) (h2 : RsFieldsUnchangedOrCleared s₂ s₃) :
    RsFieldsUnchangedOrCleared s₁ s₃ :=
  { solicitations := h2.solicitations.trans h1.solicitations
    enabled_at := h2.enabled_at.trans h1.enabled_at
    rs_delay := h2.rs_delay.trans h1.rs_delay
    last_rs := h2.last_rs.trans h1.last_rs
    solicit_at := h2.solicit_at.elim (fun h => h1.solicit_at.elim (fun h' => Or.inl (h.trans h')) (fun h' => Or.inr (h.trans h'))) Or.inr }

theorem runs_single_step {S E : Type} {step : S → E → S → Prop} {q q' : S} {e : E}
    (h : step q e q') :
    Machines.Rfc.Runs (fun x => x = q) step [e] q' :=
  .snoc (log := []) (.nil rfl) h

theorem solicited_node_spec (a : U128) :
    ∃ r, nd.solicited_node a = ok r ∧ ip6Of r = _root_.Link.Nd.solicitedNode (ip6Of a) := by
  unfold nd.solicited_node
  simp only [lift, Std.bind_ok]
  let mask : U128 := 16777215#u128
  let pfx : U128 := 338963523518870617245727861372719464448#u128
  let r : U128 := pfx ||| (a &&& mask)
  refine ⟨r, rfl, ?_⟩
  have hand_val : (a &&& mask).val = a.val % 2 ^ 24 := by
    have hmask : mask.val = 2 ^ 24 - 1 := by decide
    have hmod : (a &&& mask).val = a.val &&& (2 ^ 24 - 1) := by
      rw [UScalar.val_and, hmask]
    rw [hmod, Nat.and_two_pow_sub_one_eq_mod]
  have hlt24 : (a &&& mask).val < 2 ^ 24 := by
    rw [hand_val]; exact Nat.mod_lt _ (by decide)
  have hpfx_mul : pfx.val = 0xff0200000000000000000001ff * 2 ^ 24 := by decide
  have hr_val : r.val = 0xff0200000000000000000001ff * 2 ^ 24 + a.val % 2 ^ 24 := by
    change (pfx ||| (a &&& mask)).val = _
    rw [UScalar.val_or, hpfx_mul, nat_mul_pow_or_add 24 _ _ hlt24, hand_val]
  apply Vector.ext
  intro j hj
  have hj16 : j < 16 := hj
  have hget_r : (ip6Of r)[j] = _root_.Link.ofWire (Wire.byte (r.val / 256 ^ (15 - j))) := by
    simpa [ip6Of, bytes16] using LinkNdHostRfc.addr_get r.val j hj16
  have hget_a : (ip6Of a)[j] = _root_.Link.ofWire (Wire.byte (a.val / 256 ^ (15 - j))) := by
    simpa [ip6Of, bytes16] using LinkNdHostRfc.addr_get a.val j hj16
  rw [hget_r]
  unfold _root_.Link.Nd.solicitedNode
  simp only [Vector.getElem_ofFn]
  by_cases h13 : j < 13
  · simp only [h13, ↓reduceIte]
    have hpow : 256 ^ (15 - j) = 2 ^ 24 * 256 ^ (12 - j) := by
      have : 256 ^ (15 - j) = 256 ^ 3 * 256 ^ (12 - j) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [this]; rfl
    have hdiv : r.val / 256 ^ (15 - j) = 0xff0200000000000000000001ff / 256 ^ (12 - j) := by
      rw [hr_val, hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm _ (2 ^ 24),
          Nat.mul_add_div (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.add_zero]
    rw [hdiv]
    interval_cases j <;> decide
  · simp only [h13, ↓reduceIte]
    have hget_list : (ip6Of a).toList.getD j 0 = (ip6Of a)[j] := by
      rw [LinkStationSend.getD_eq _ _ _ (by simp [hj16])]
      simp
    rw [hget_list, hget_a]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [Wire.byte_val, Wire.byte_val, hr_val]
    have hcases : j = 13 ∨ j = 14 ∨ j = 15 := by omega
    rcases hcases with rfl | rfl | rfl <;> omega

/-! ## Part 1: `nd.Nd` query and mutation specs -/

theorem owned_spec (n : ArrayNd) (hlen : n.own_len.val ≤ 4) :
    ∃ sl, nd.Nd.owned Mem n = ok sl ∧
      sl.val = n.own.val.take n.own_len.val ∧ sl.length = n.own_len.val := by
  unfold nd.Nd.owned
  simp only [mem_own_ref, array_as_ref_eq, Std.bind_ok]
  have hsp := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := n.own_len } n.own.to_slice
    (by simp [Slice.length, Array.val_to_slice, own_len_4]; exact hlen)
  obtain ⟨sl, hsl, hslv, hsll⟩ := LinkStationSend.ok_of_spec hsp
  refine ⟨sl, hsl, ?_, ?_⟩
  · simpa [Array.val_to_slice] using hslv
  · exact hsll

/-- What `own_place_in_loop_spec` gives about `idx`. -/
structure OwnPlaceInLoopSpecPost (sl : Slice nd.Own) (addr : U128) (at' : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.own_place_in_loop sl addr at' = ok idx
  ge : at'.val ≤ idx.val
  idx_le : idx.val ≤ sl.val.length
  none_between : (∀ j, at'.val ≤ j → j < idx.val → (sl.val[j]?).map nd.Own.address ≠ some addr)
  found : (idx.val < sl.val.length → ∃ o, sl.val[idx.val]? = some o ∧ o.address = addr)

theorem own_place_in_loop_spec (sl : Slice nd.Own) (addr : U128) (hlen : sl.val.length ≤ 4) :
    ∀ (k : Nat) (at' : Usize), sl.val.length - at'.val = k → at'.val ≤ sl.val.length →
      ∃ idx, OwnPlaceInLoopSpecPost sl addr at' idx := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    have hnot : ¬ (at' < sl.len) := by
      have : sl.len.val = sl.val.length := by simp [Slice.len, Slice.length]
      scalar_tac
    have hsl : sl.len.val = sl.val.length := by simp [Slice.len, Slice.length]
    refine ⟨sl.len, { run := ?_, ge := by omega, idx_le := by omega,
                      none_between := fun j h1 h2 => by omega, found := fun h => by omega }⟩
    rw [nd.own_place_in_loop.eq_1, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ k ih =>
    intro at' hk hle
    have hloop : nd.own_place_in_loop sl addr at' = _ := nd.own_place_in_loop.eq_1 ..
    have hsl : sl.len.val = sl.val.length := by simp [Slice.len, Slice.length]
    have hlt : at' < sl.len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hloop
    have hat_lt : at'.val < sl.val.length := by omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec sl at' (by simp [Slice.length]; exact hat_lt))
    rw [ho, Std.bind_ok] at hloop
    have hget : sl.val[at'.val]? = some o := by rw [List.getElem?_eq_getElem hat_lt, hov]
    by_cases heq : o.address = addr
    · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)] at hloop
      exact ⟨at', { run := hloop.trans rfl, ge := le_refl _, idx_le := hle,
                    none_between := fun j h1 h2 => by omega, found := fun _ => ⟨o, hget, heq⟩ }⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)] at hloop
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok] at hloop
      obtain ⟨idx, hpost⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      have h1 := hpost.ge
      have h3 := hpost.none_between
      refine ⟨idx, { run := hloop.trans hpost.run, ge := by omega, idx_le := hpost.idx_le,
                     none_between := fun j hj1 hj2 => ?_, found := hpost.found }⟩
      by_cases hj : j = at'.val
      · subst hj; rw [hget]; simp [heq]
      · exact h3 j (by scalar_tac) hj2

theorem own_place_spec (n : ArrayNd) (addr : U128) (hlen : n.own_len.val ≤ 4) :
    ∃ idx, OwnPlaceSpecPost n addr idx := by
  obtain ⟨sl, hsl, hslv, hsll⟩ := owned_spec n hlen
  have hsl_len : sl.val.length = n.own_len.val := by simpa [Slice.length] using hsll
  obtain ⟨idx, hpost⟩ :=
    own_place_in_loop_spec sl addr (by omega) sl.val.length 0#usize (by simp) (Nat.zero_le _)
  have hle := hpost.idx_le
  have hne := hpost.none_between
  have heq := hpost.found
  rw [hsl_len] at hle heq
  refine ⟨idx, { run := ?_, le := hle, before := fun j hj => ?_, found := fun hlt => ?_ }⟩
  · unfold nd.Nd.own_place nd.own_place_in
    rw [hsl, Std.bind_ok]
    exact hpost.run
  · have h1 := hne j (Nat.zero_le _) hj
    have hj_lt : j < n.own_len.val := by omega
    rw [hslv, List.getElem?_take_of_lt hj_lt] at h1
    exact h1
  · obtain ⟨o, ho, hoa⟩ := heq hlt
    rw [hslv, List.getElem?_take_of_lt hlt] at ho
    exact ⟨o, ho, hoa⟩

theorem listens_loop_spec (sl : Slice nd.Own) (dst : U128) (hlen : sl.val.length ≤ 4) :
    ∀ (k : Nat) (at' : Usize), sl.val.length - at'.val = k → at'.val ≤ sl.val.length →
      ∃ b, nd.Nd.listens_loop dst sl at' = ok b ∧
        (b = true ↔ ∃ j, at'.val ≤ j ∧ j < sl.val.length ∧ ∃ o, sl.val[j]? = some o ∧
          ((o.state ≠ .Duplicate ∧ _root_.Link.Nd.solicitedNode (ip6Of o.address) = ip6Of dst) ∨
           (o.state = .Assigned ∧ o.address = dst))) := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    rw [nd.Nd.listens_loop.eq_1]
    have hsl : sl.len.val = sl.val.length := by simp [Slice.len, Slice.length]
    have hnot : ¬ (at' < sl.len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j h1 h2; omega
  | succ k ih =>
    intro at' hk hle
    rw [nd.Nd.listens_loop.eq_1]
    have hsl : sl.len.val = sl.val.length := by simp [Slice.len, Slice.length]
    have hlt : at' < sl.len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat_lt : at'.val < sl.val.length := by omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec sl at' (by simp [Slice.length]; exact hat_lt))
    rw [ho, Std.bind_ok]
    have hget : sl.val[at'.val]? = some o := by rw [List.getElem?_eq_getElem hat_lt, hov]
    obtain ⟨sn, hsn, hsn_ip⟩ := solicited_node_spec o.address
    have hsn_iff : sn = dst ↔ _root_.Link.Nd.solicitedNode (ip6Of o.address) = ip6Of dst :=
      ⟨fun e => by rw [← hsn_ip, e], fun e => ip6Of_inj (hsn_ip.trans e)⟩
    cases hs : o.state with
    | Tentative =>
      simp only [Std.bind_ok, hsn]
      by_cases heq : sn = dst
      · refine ⟨true, ?_, by simp only [true_iff]; exact ⟨at'.val, le_refl _, hat_lt, o, hget, Or.inl ⟨by simp [hs], hsn_iff.mp heq⟩⟩⟩
        simp [heq]
      · obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
        obtain ⟨b, hb, hbf⟩ := ih at1 (by scalar_tac) (by scalar_tac)
        refine ⟨b, ?_, hbf.trans ⟨?_, ?_⟩⟩
        · simp [heq, hat1, hb]
        · rintro ⟨j, h1, h2, o', ho', hc⟩; exact ⟨j, by scalar_tac, h2, o', ho', hc⟩
        · rintro ⟨j, h1, h2, o', ho', hc⟩
          by_cases hj : j = at'.val
          · subst hj; rw [hget] at ho'; cases ho'
            rcases hc with ⟨-, hsol⟩ | ⟨hasg, -⟩
            · exact absurd (hsn_iff.mpr hsol) heq
            · simp [hs] at hasg
          · exact ⟨j, by scalar_tac, h2, o', ho', hc⟩
    | Assigned =>
      simp only [Std.bind_ok, hsn]
      by_cases heq1 : sn = dst
      · refine ⟨true, ?_, by simp only [true_iff]; exact ⟨at'.val, le_refl _, hat_lt, o, hget, Or.inl ⟨by simp [hs], hsn_iff.mp heq1⟩⟩⟩
        simp [heq1]
      · by_cases heq2 : o.address = dst
        · refine ⟨true, ?_, by simp only [true_iff]; exact ⟨at'.val, le_refl _, hat_lt, o, hget, Or.inr ⟨hs, heq2⟩⟩⟩
          simp [heq1, heq2]
        · obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
          obtain ⟨b, hb, hbf⟩ := ih at1 (by scalar_tac) (by scalar_tac)
          refine ⟨b, ?_, hbf.trans ⟨?_, ?_⟩⟩
          · simp [heq1, heq2, hat1, hb]
          · rintro ⟨j, h1, h2, o', ho', hc⟩; exact ⟨j, by scalar_tac, h2, o', ho', hc⟩
          · rintro ⟨j, h1, h2, o', ho', hc⟩
            by_cases hj : j = at'.val
            · subst hj; rw [hget] at ho'; cases ho'
              rcases hc with ⟨-, hsol⟩ | ⟨-, had⟩
              · exact absurd (hsn_iff.mpr hsol) heq1
              · exact absurd had heq2
            · exact ⟨j, by scalar_tac, h2, o', ho', hc⟩
    | Duplicate =>
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      obtain ⟨b, hb, hbf⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      refine ⟨b, ?_, hbf.trans ⟨?_, ?_⟩⟩
      · simp [hsn, hat1, hb]
      · rintro ⟨j, h1, h2, o', ho', hc⟩; exact ⟨j, by scalar_tac, h2, o', ho', hc⟩
      · rintro ⟨j, h1, h2, o', ho', hc⟩
        by_cases hj : j = at'.val
        · subst hj; rw [hget] at ho'; cases ho'
          rcases hc with ⟨hnd, -⟩ | ⟨hasg, -⟩ <;> simp [hs] at *
        · exact ⟨j, by scalar_tac, h2, o', ho', hc⟩

theorem listens_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (dst : U128) :
    nd.Nd.listens Mem s.nd dst =
      ok (decide (_root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) (ip6Of dst))) := by
  unfold nd.Nd.listens
  by_cases hall : dst = nd.ALL_NODES
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
    have hid : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) (ip6Of dst) :=
      Or.inl (by rw [hall, ip6Of_allNodes])
    rw [ok.injEq, decide_eq_true hid]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
    obtain ⟨sl, hsl, hslv, hsll⟩ := owned_spec s.nd inv.own_len_le
    rw [hsl, Std.bind_ok]
    have hsl_len : sl.val.length = s.nd.own_len.val := by simpa [Slice.length] using hsll
    obtain ⟨b, hb, hbf⟩ :=
      listens_loop_spec sl dst (by have := inv.own_len_le; omega) sl.val.length 0#usize (by simp) (Nat.zero_le _)
    rw [hb, ok.injEq]
    have hnot_all : ip6Of dst ≠ _root_.Link.Nd.allNodes := fun e =>
      hall (ip6Of_inj (e.trans ip6Of_allNodes.symm))
    have hiff : b = true ↔ _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) (ip6Of dst) := by
      apply hbf.trans
      unfold _root_.Link.Nd.Host.Identifies
      rw [inv.own_eq]
      constructor
      · rintro ⟨j, -, hj, o, ho, hc⟩
        have hmem : o ∈ s.nd.own.val.take s.nd.own_len.val := by
          rw [← hslv]; exact List.mem_of_getElem? ho
        rcases hc with ⟨hnd, hsol⟩ | ⟨hasg, had⟩
        · right; right; left
          cases hs : o.state with
          | Tentative =>
            exact ⟨⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩,
              List.mem_filterMap.mpr ⟨o, hmem, by simp [hs]⟩, hsol⟩
          | Assigned =>
            exact ⟨⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩,
              List.mem_filterMap.mpr ⟨o, hmem, by simp [hs]⟩, hsol⟩
          | Duplicate => exact absurd hs hnd
        · right; left
          exact ⟨⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩,
            List.mem_filterMap.mpr ⟨o, hmem, by simp [hasg]⟩, by simp [had]⟩
      · rintro (h1 | ⟨oa, hoa, haddr, hst⟩ | ⟨oa, hoa, hsol⟩ | h4)
        · exact absurd h1 hnot_all
        · obtain ⟨o, ho_mem, hfm⟩ := List.mem_filterMap.mp hoa
          rw [← hslv] at ho_mem
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ho_mem
          have hgetj : sl.val[j]? = some o := by rw [List.getElem?_eq_getElem hj, hjeq]
          cases hs : o.state with
          | Tentative => simp [hs] at hfm; subst hfm; simp at hst
          | Assigned =>
            simp [hs] at hfm; subst hfm
            exact ⟨j, Nat.zero_le _, hj, o, hgetj, Or.inr ⟨hs, ip6Of_inj haddr⟩⟩
          | Duplicate => simp [hs] at hfm
        · obtain ⟨o, ho_mem, hfm⟩ := List.mem_filterMap.mp hoa
          rw [← hslv] at ho_mem
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ho_mem
          have hgetj : sl.val[j]? = some o := by rw [List.getElem?_eq_getElem hj, hjeq]
          cases hs : o.state with
          | Tentative =>
            simp [hs] at hfm; subst hfm
            exact ⟨j, Nat.zero_le _, hj, o, hgetj, Or.inl ⟨by simp [hs], hsol⟩⟩
          | Assigned =>
            simp [hs] at hfm; subst hfm
            exact ⟨j, Nat.zero_le _, hj, o, hgetj, Or.inl ⟨by simp [hs], hsol⟩⟩
          | Duplicate => simp [hs] at hfm
        · simp at h4
    cases b with
    | true => exact (decide_eq_true (hiff.mp rfl)).symm
    | false => exact (decide_eq_false (fun h => Bool.noConfusion (hiff.mpr h))).symm

theorem assigned_source_loop_spec (sl : Slice nd.Own) (hlen : sl.val.length ≤ 4) :
    ∀ (k : Nat) (at' : Usize), sl.val.length - at'.val = k → at'.val ≤ sl.val.length →
      ∃ a, nd.Nd.assigned_source_loop sl at' = ok a ∧
        ((a = 0#u128 ∧ ∀ j, at'.val ≤ j → j < sl.val.length → ∀ o, sl.val[j]? = some o → o.state = .Assigned → o.address = 0#u128) ∨
         (∃ j, at'.val ≤ j ∧ j < sl.val.length ∧ ∃ o, sl.val[j]? = some o ∧ o.state = .Assigned ∧ o.address = a)) := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    rw [nd.Nd.assigned_source_loop.eq_1]
    have hsl : sl.len.val = sl.val.length := by simp [Slice.len, Slice.length]
    have hnot : ¬ (at' < sl.len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨0#u128, rfl, Or.inl ⟨rfl, fun j h1 h2 => by omega⟩⟩
  | succ k ih =>
    intro at' hk hle
    rw [nd.Nd.assigned_source_loop.eq_1]
    have hsl : sl.len.val = sl.val.length := by simp [Slice.len, Slice.length]
    have hlt : at' < sl.len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat_lt : at'.val < sl.val.length := by omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec sl at' (by simp [Slice.length]; exact hat_lt))
    rw [ho, Std.bind_ok]
    have hget : sl.val[at'.val]? = some o := by rw [List.getElem?_eq_getElem hat_lt, hov]
    cases hs : o.state with
    | Assigned =>
      simp only [Std.bind_ok, ↓reduceIte]
      exact ⟨o.address, rfl, Or.inr ⟨at'.val, le_refl _, hat_lt, o, hget, hs, rfl⟩⟩
    | Tentative | Duplicate =>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok]
      obtain ⟨a, ha, hres⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      refine ⟨a, ha, ?_⟩
      rcases hres with ⟨rfl, hnone⟩ | ⟨j, h1, h2, o', ho', hasg, haddr⟩
      · left; refine ⟨rfl, fun j hj1 hj2 o' ho' hasg => ?_⟩
        by_cases hj : j = at'.val
        · subst hj; rw [hget] at ho'; cases ho'; simp [hs] at hasg
        · exact hnone j (by scalar_tac) hj2 o' ho' hasg
      · exact Or.inr ⟨j, by scalar_tac, h2, o', ho', hasg, haddr⟩

theorem assigned_source_spec (n : ArrayNd) (hlen : n.own_len.val ≤ 4)
    (hnz : ∀ i < n.own_len.val, ∀ o, n.own.val[i]? = some o → o.address ≠ 0#u128) :
    ∃ a, nd.Nd.assigned_source Mem n = ok a ∧
      (a ≠ 0#u128 → ∃ o ∈ n.own.val.take n.own_len.val, o.state = .Assigned ∧ o.address = a) ∧
      (a = 0#u128 → ∀ o ∈ n.own.val.take n.own_len.val, o.state ≠ .Assigned) := by
  unfold nd.Nd.assigned_source
  obtain ⟨sl, hsl, hslv, hsll⟩ := owned_spec n hlen
  rw [hsl, Std.bind_ok]
  have hsl_len : sl.val.length = n.own_len.val := by simpa [Slice.length] using hsll
  obtain ⟨a, ha, hres⟩ := assigned_source_loop_spec sl (by omega) sl.val.length 0#usize (by simp) (Nat.zero_le _)
  refine ⟨a, ha, ?_, ?_⟩
  · intro hne
    rcases hres with ⟨rfl, -⟩ | ⟨j, -, hj, o, ho, hasg, haddr⟩
    · exact absurd rfl hne
    · exact ⟨o, by rw [← hslv]; exact List.mem_of_getElem? ho, hasg, haddr⟩
  · intro hz o ho hasg
    rw [← hslv] at ho
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
    have hget_sl : sl.val[j]? = some (sl.val[j]'hj) := List.getElem?_eq_getElem hj
    have hj_lt : j < n.own_len.val := by omega
    have hget_n : n.own.val[j]? = some (sl.val[j]'hj) := by
      rw [← List.getElem?_take_of_lt hj_lt, ← hslv]; exact hget_sl
    have hne0 := hnz j hj_lt _ hget_n
    rcases hres with ⟨-, hnone⟩ | ⟨j', -, hj', o', ho', -, haddr⟩
    · exact hne0 (hnone j (Nat.zero_le _) hj _ hget_sl hasg)
    · have hj'_lt : j' < n.own_len.val := by omega
      have hget_n' : n.own.val[j']? = some o' := by
        rw [← List.getElem?_take_of_lt hj'_lt, ← hslv]; exact ho'
      exact hnz j' hj'_lt o' hget_n' (haddr.trans hz)

theorem has_tentative_loop_spec (sl : Slice nd.Own) (hlen : sl.val.length ≤ 4) :
    ∀ (k : Nat) (at' : Usize), sl.val.length - at'.val = k → at'.val ≤ sl.val.length →
      ∃ b, nd.Nd.has_tentative_loop sl at' = ok b ∧
        (b = true ↔ ∃ j, at'.val ≤ j ∧ j < sl.val.length ∧ ∃ o, sl.val[j]? = some o ∧ o.state = .Tentative) := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    rw [nd.Nd.has_tentative_loop.eq_1]
    have hsl : sl.len.val = sl.val.length := by simp [Slice.len, Slice.length]
    have hnot : ¬ (at' < sl.len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨false, rfl, by simp only [Bool.false_eq_true, false_iff, not_exists, not_and]; intro j h1 h2; omega⟩
  | succ k ih =>
    intro at' hk hle
    rw [nd.Nd.has_tentative_loop.eq_1]
    have hsl : sl.len.val = sl.val.length := by simp [Slice.len, Slice.length]
    have hlt : at' < sl.len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat_lt : at'.val < sl.val.length := by omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec sl at' (by simp [Slice.length]; exact hat_lt))
    rw [ho, Std.bind_ok]
    have hget : sl.val[at'.val]? = some o := by rw [List.getElem?_eq_getElem hat_lt, hov]
    cases hs : o.state with
    | Tentative =>
      simp only [Std.bind_ok, ↓reduceIte]
      exact ⟨true, rfl, by simp only [true_iff]; exact ⟨at'.val, le_refl _, hat_lt, o, hget, hs⟩⟩
    | Assigned | Duplicate =>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok]
      obtain ⟨b, hb, hbf⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      refine ⟨b, hb, hbf.trans ⟨?_, ?_⟩⟩
      · rintro ⟨j, h1, h2, o', ho', ht⟩; exact ⟨j, by scalar_tac, h2, o', ho', ht⟩
      · rintro ⟨j, h1, h2, o', ho', ht⟩
        by_cases hj : j = at'.val
        · subst hj; rw [hget] at ho'; cases ho'; simp [hs] at ht
        · exact ⟨j, by scalar_tac, h2, o', ho', ht⟩

theorem has_tentative_spec (n : ArrayNd) (hlen : n.own_len.val ≤ 4) :
    ∃ b, nd.Nd.has_tentative Mem n = ok b ∧
      (b = true ↔ ∃ o ∈ n.own.val.take n.own_len.val, o.state = .Tentative) := by
  unfold nd.Nd.has_tentative
  obtain ⟨sl, hsl, hslv, hsll⟩ := owned_spec n hlen
  rw [hsl, Std.bind_ok]
  have hsl_len : sl.val.length = n.own_len.val := by simpa [Slice.length] using hsll
  obtain ⟨b, hb, hbf⟩ := has_tentative_loop_spec sl (by omega) sl.val.length 0#usize (by simp) (Nat.zero_le _)
  refine ⟨b, hb, hbf.trans ⟨?_, ?_⟩⟩
  · rintro ⟨j, -, -, o, ho, ht⟩
    exact ⟨o, by rw [← hslv]; exact List.mem_of_getElem? ho, ht⟩
  · rintro ⟨o, ho, ht⟩
    rw [← hslv] at ho
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
    exact ⟨j, Nat.zero_le _, hj, _, List.getElem?_eq_getElem hj, ht⟩

/-- What `place_loop_spec` gives about `idx`. -/
structure PlaceLoopSpecPost (n : ArrayNd) (addr : U128) (at' : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.place_loop addr n.cache.to_slice at' = ok idx
  ge : at'.val ≤ idx.val
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧ nb.address = addr)
  none_between : (∀ j, at'.val ≤ j → j < idx.val → ∀ nb, n.cache.val[j]? = some nb → nb.address ≠ addr)

theorem place_loop_spec (n : ArrayNd) (addr : U128) :
    ∀ (k : Nat) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ idx, PlaceLoopSpecPost n addr at' idx := by
  intro k
  have hlen8 : n.cache.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
  induction k with
  | zero =>
    intro at' hk hle
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    refine ⟨8#usize, { run := ?_, ge := by scalar_tac, idx_le := by scalar_tac,
                       found := fun h => by scalar_tac, none_between := fun j h1 h2 => by scalar_tac }⟩
    rw [nd.Nd.place_loop.eq_1, hlen8, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ k ih =>
    intro at' hk hle
    have hloop : nd.Nd.place_loop addr n.cache.to_slice at' = _ := nd.Nd.place_loop.eq_1 ..
    rw [hlen8] at hloop
    have hlt : at' < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hloop
    have hat8 : at'.val < n.cache.val.length := by rw [cache_len_8]; omega
    obtain ⟨nb, hnb, hnbv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.cache.to_slice at' (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
    rw [hnb, Std.bind_ok] at hloop
    have hget : n.cache.val[at'.val]? = some nb := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnbv; rw [hnbv]
    by_cases heq : nb.address = addr
    · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)] at hloop
      exact ⟨at', { run := hloop.trans rfl, ge := le_refl _, idx_le := hle,
                    found := fun _ => ⟨nb, hget, heq⟩, none_between := fun j h1 h2 => by omega }⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)] at hloop
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok] at hloop
      obtain ⟨idx, hpost⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      have h1 := hpost.ge
      have h4 := hpost.none_between
      refine ⟨idx, { run := hloop.trans hpost.run, ge := by omega, idx_le := hpost.idx_le,
                     found := hpost.found, none_between := fun j hj1 hj2 nb' hnb' => ?_ }⟩
      by_cases hj : j = at'.val
      · subst hj; rw [hget] at hnb'; cases hnb'; exact heq
      · exact h4 j (by scalar_tac) hj2 nb' hnb'

/-- What `place_spec` gives about `idx`. -/
structure PlaceSpecPost (n : ArrayNd) (addr : U128) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.place Mem n addr = ok idx
  idx_le : idx.val ≤ 8
  zero_full : (addr = 0#u128 → idx.val = 8)
  found : (idx.val < 8 → addr ≠ 0#u128 ∧ ∃ nb, n.cache.val[idx.val]? = some nb ∧ nb.address = addr)
  no_dup : (addr ≠ 0#u128 → ∀ j < idx.val, ∀ nb, n.cache.val[j]? = some nb → nb.address ≠ addr)

theorem place_spec (n : ArrayNd) (addr : U128) :
    ∃ idx, PlaceSpecPost n addr idx := by
  have hlen8 : n.cache.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
  by_cases hz : addr = 0#u128
  · refine ⟨8#usize, { run := ?_, idx_le := by decide, zero_full := fun _ => rfl,
                       found := fun h => by scalar_tac, no_dup := fun h => absurd hz h }⟩
    unfold nd.Nd.place
    simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hz), hlen8]
  · obtain ⟨idx, hpost⟩ := place_loop_spec n addr 8 0#usize (by decide) (by decide)
    have hlt := hpost.found
    have hne := hpost.none_between
    refine ⟨idx, { run := ?_, idx_le := hpost.idx_le, zero_full := fun h => absurd h hz,
                   found := fun h => ⟨hz, hlt h⟩, no_dup := fun _ j hj => hne j (Nat.zero_le _) hj }⟩
    unfold nd.Nd.place
    simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
    exact hpost.run

theorem cache_find_iff_place (n : ArrayNd) (addr : U128) (idx : Usize)
    (hle : idx.val ≤ 8) (hz : addr = 0#u128 → idx.val = 8)
    (hlt : idx.val < 8 → addr ≠ 0#u128 ∧ ∃ nb, n.cache.val[idx.val]? = some nb ∧ nb.address = addr)
    (hne : addr ≠ 0#u128 → ∀ j < idx.val, ∀ nb, n.cache.val[j]? = some nb → nb.address ≠ addr) :
    n.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr)) =
      if idx.val < 8 then n.cache.val[idx.val]? else none := by
  have hpred : ∀ nb : nd.Neighbour6,
      (nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr)) =
      decide (addr ≠ 0#u128 ∧ nb.address = addr) := by
    intro nb
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; have heq := ip6Of_inj h2; exact ⟨heq ▸ h1, heq⟩
    · rintro ⟨h1, rfl⟩; exact ⟨h1, rfl⟩
  have hfn : (fun nb : nd.Neighbour6 => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr)) =
      (fun nb => decide (addr ≠ 0#u128 ∧ nb.address = addr)) := funext hpred
  rw [hfn]
  by_cases hlt8 : idx.val < 8
  · simp only [hlt8, ↓reduceIte]
    obtain ⟨haddr_nz, nb, hget, hnb_addr⟩ := hlt hlt8
    rw [hget]
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [haddr_nz, hnb_addr], idx.val, by rw [cache_len_8]; omega, ?_, ?_⟩
    · have h := List.getElem?_eq_getElem (by rw [cache_len_8]; omega : idx.val < n.cache.val.length)
      rw [hget] at h; exact (Option.some.inj h).symm
    · intro j hj
      have hj8 : j < n.cache.val.length := by rw [cache_len_8]; omega
      have hne_j := hne haddr_nz j hj _ (List.getElem?_eq_getElem hj8)
      simp [hne_j]
  · simp only [hlt8, ↓reduceIte]
    have hidx8 : idx.val = 8 := by omega
    rw [List.find?_eq_none]
    intro nb hnb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
    simp only [decide_eq_true_eq, not_and]
    intro hnz
    exact hne hnz j (by omega) _ (List.getElem?_eq_getElem hj)

/-- The cache view of a list: the row for `a`, hidden while its resolution failed. -/
theorem cacheView_none_of_absent (l : List nd.Neighbour6) (a : _root_.Link.Nd.Ip6)
    (h : ∀ nb ∈ l, nb.address ≠ 0#u128 → ip6Of nb.address ≠ a) :
    (l.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind
      (fun n => if n.failed then none else some (readEntry n.entry)) = none := by
  rw [List.find?_eq_none.mpr]
  · rfl
  · intro nb hnb
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and]
    exact h nb hnb

theorem cache_none_of_absent {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (addr : U128)
    (h : ∀ nb ∈ s.nd.cache.val, nb.address ≠ addr) : q.nd.cache (ip6Of addr) = none := by
  rw [inv.cache_eq]
  exact cacheView_none_of_absent _ _ fun nb hnb _ e => h nb hnb (ip6Of_inj e)

/-- The cache view at a row's address, for a nodup cache. -/
theorem cacheView_of_mem (l : List nd.Neighbour6) (hlen : l.length = 8)
    (hnodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ n1 n2, l[i]? = some n1 → l[j]? = some n2 →
        n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address)
    {nb : nd.Neighbour6} (hmem : nb ∈ l) (hnz : nb.address ≠ 0#u128) :
    (l.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of nb.address))).bind
      (fun n => if n.failed then none else some (readEntry n.entry)) =
      if nb.failed then none else some (readEntry nb.entry) := by
  have hfind : l.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of nb.address)) = some nb := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by rw [Bool.and_eq_true]; exact ⟨bne_iff_ne.mpr hnz, decide_eq_true rfl⟩,
      i, hi, rfl, fun j hj => ?_⟩
    cases hp : (l[j].address != 0#u128 && decide (ip6Of l[j].address = ip6Of l[i].address))
    · rfl
    · rw [Bool.and_eq_true] at hp
      exact absurd (ip6Of_inj (of_decide_eq_true hp.2))
        (hnodup j i (by omega) (by omega) (by omega) _ _ (List.getElem?_eq_getElem (by omega))
          (List.getElem?_eq_getElem hi) (bne_iff_ne.mp hp.1) hnz)
  rw [hfind]; rfl

theorem cache_of_mem {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {nb : nd.Neighbour6} (hmem : nb ∈ s.nd.cache.val) (hnz : nb.address ≠ 0#u128) :
    q.nd.cache (ip6Of nb.address) = if nb.failed then none else some (readEntry nb.entry) := by
  rw [inv.cache_eq]
  exact cacheView_of_mem _ (cache_len_8 s.nd) inv.cache_nodup hmem hnz

theorem cache_of_live {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {nb : nd.Neighbour6} (hmem : nb ∈ s.nd.cache.val) (hnz : nb.address ≠ 0#u128)
    (hlive : nb.failed = false) :
    q.nd.cache (ip6Of nb.address) = some (readEntry nb.entry) := by
  rw [cache_of_mem inv hmem hnz, hlive]; rfl

/-- Replacing one row keeps the failed-row facts when the new row has them. -/
theorem cacheFailed_set (l : List nd.Neighbour6) (i : Nat) (x : nd.Neighbour6)
    (hl : ∀ n ∈ l, n.address ≠ 0#u128 → n.failed = true →
      n.entry.reach = .Incomplete ∧ n.want_ns = .Nothing ∧ n.deadline.val < U64.max)
    (hx : x.address ≠ 0#u128 → x.failed = true →
      x.entry.reach = .Incomplete ∧ x.want_ns = .Nothing ∧ x.deadline.val < U64.max) :
    ∀ n ∈ l.set i x, n.address ≠ 0#u128 → n.failed = true →
      n.entry.reach = .Incomplete ∧ n.want_ns = .Nothing ∧ n.deadline.val < U64.max := by
  intro n hn
  rcases List.mem_or_eq_of_mem_set hn with h | h
  · exact hl n h
  · subst h; exact hx

/-- ARP neighbor and cooldown invariants transferred across unchanged fields. -/
structure ArpFieldsAgree (c : _root_.Link.Calls.Config) (s' : ArrayLink)
    (q' : _root_.Link.Calls.State) : Prop where
  broadcasts : ArpBroadcastsAgree s' c.station
  unresolved_wanted : ∀ row ∈ s'.neighbours.val, row.kept = .Unresolved → row.want = .Yes
  attempts : ∀ row ∈ s'.neighbours.val, row.kept = .Unresolved →
    row.sent.val ≤ 3 ∧ (0 < row.sent.val → row.want = .Yes ∧ ArpFailureAttemptHistory q' row)
  waiting : ∀ row ∈ s'.neighbours.val, row.kept = .Unresolved →
    (∀ expiry, (bytes4 row.address, expiry) ∈ q'.failed4 → expiry ≤ s'.now.val) ∧
    (0 < row.sent.val → ∀ entry ∈ q'.arp.table, entry.1.spa = bytes4 row.address →
      entry.2 + s'.keep_ms.val ≤ s'.now.val)
  cooldown : ∀ (address : U32) (expiry : Nat), s'.now.val < expiry →
    ((bytes4 address, expiry) ∈ q'.failed4 ↔
      ∃ row ∈ s'.neighbours.val, row.kept = .Empty ∧ row.address = address ∧ row.until.val = expiry)

/-- The ARP fields of `StateInv` read only the neighbour table, clock and
broadcast list of the link and the ARP side of the model. -/
theorem arp_fields_congr {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q q' : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hb : s'.ipv4_broadcasts = s.ipv4_broadcasts) (hn : s'.neighbours = s.neighbours)
    (hnow : s'.now = s.now) (hk : s'.keep_ms = s.keep_ms)
    (hf : q'.failed4 = q.failed4) (harp : q'.arp = q.arp) :
    ArpFieldsAgree c s' q' := by
  have hhist : ∀ row, ArpFailureAttemptHistory q' row ↔ ArpFailureAttemptHistory q row := by
    intro row; unfold ArpFailureAttemptHistory
    constructor <;> rintro ⟨last, hb'⟩ <;> exact ⟨last, {
      asked := hb'.asked
      last_attempt := by simpa only [hf, harp] using hb'.last_attempt
      sent_le := by simpa only [hf, harp] using hb'.sent_le
      expiry_le := by simpa only [hf] using hb'.expiry_le }⟩
  refine { broadcasts := ?_, unresolved_wanted := ?_, attempts := ?_, waiting := ?_, cooldown := ?_ }
  · intro a ha; rw [hb]; exact inv.station_broadcasts a ha
  · rw [hn]; exact inv.nb_arp_unresolved_wanted
  · rw [hn]; intro row hr hk'
    obtain ⟨h1, h2⟩ := inv.nb_arp_attempts row hr hk'
    exact ⟨h1, fun h => ⟨(h2 h).1, (hhist row).mpr (h2 h).2⟩⟩
  · rw [hn, hf, harp, hnow, hk]; exact inv.nb_arp_waiting
  · rw [hn, hf, hnow]; exact inv.nb_arp_cooldown

/-- A row that is not INCOMPLETE, or owes a solicitation, is live. -/
theorem live_of_not_incomplete {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {n : nd.Neighbour6}
    (hmem : n ∈ s.nd.cache.val) (hnz : n.address ≠ 0#u128) (h : n.entry.reach ≠ .Incomplete) :
    n.failed = false := by
  cases hf : n.failed
  · rfl
  · exact absurd (inv.cache_failed n hmem hnz hf).1 h

theorem live_of_want {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {n : nd.Neighbour6}
    (hmem : n ∈ s.nd.cache.val) (hnz : n.address ≠ 0#u128) (h : n.want_ns ≠ .Nothing) :
    n.failed = false := by
  cases hf : n.failed
  · rfl
  · exact absurd (inv.cache_failed n hmem hnz hf).2.1 h

theorem entry_spec (n : ArrayNd) (addr : U128) :
    ∃ r, nd.Nd.entry Mem n addr = ok r ∧
      r = (n.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))).bind
        (fun nb => if nb.failed then none else some nb.entry) := by
  unfold nd.Nd.entry
  obtain ⟨idx, place_post⟩ := place_spec n addr
  have hidx := place_post.run
  have hle := place_post.idx_le
  have hz := place_post.zero_full
  have hlt := place_post.found
  have hne := place_post.no_dup
  simp only [hidx, mem_cache_ref, array_as_ref_eq, Std.bind_ok]
  have hlen8 : n.cache.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
  rw [hlen8]
  have hfind := cache_find_iff_place n addr idx hle hz hlt hne
  by_cases heq8 : idx = 8#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true heq8)]
    have hnot : ¬ (idx.val < 8) := by rw [heq8]; decide
    simp only [hnot, ↓reduceIte] at hfind
    rw [hfind]; exact ⟨none, rfl, rfl⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false heq8)]
    have hlt8 : idx.val < 8 := by
      have : idx.val ≠ 8 := fun e => heq8 (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨nb, hnb, hnbv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.cache.to_slice idx (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
    rw [hnb, Std.bind_ok]
    have hget : n.cache.val[idx.val]? = some nb := by
      rw [List.getElem?_eq_getElem (by rw [cache_len_8]; omega)]
      simp only [Array.val_to_slice] at hnbv; rw [hnbv]
    simp only [hlt8, ↓reduceIte] at hfind
    rw [hfind, hget]
    cases hf : nb.failed
    · exact ⟨some nb.entry, by simp [hf], by simp [hf]⟩
    · exact ⟨none, by simp [hf], by simp [hf]⟩

theorem entry_eq_cache {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (addr : U128) :
    ∃ r, nd.Nd.entry Mem s.nd addr = ok r ∧ r.map readEntry = q.nd.cache (ip6Of addr) := by
  obtain ⟨r, hr, hrv⟩ := entry_spec s.nd addr
  refine ⟨r, hr, ?_⟩
  rw [hrv, inv.cache_eq]
  cases (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))) with
  | none => rfl
  | some nb => cases hf : nb.failed <;> simp [hf]

theorem resolved_spec (n : ArrayNd) (addr : U128) :
    ∃ r, nd.Nd.resolved Mem n addr = ok r ∧
      r = (n.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))).bind
        (fun nb => if nb.failed then none else
          if nb.entry.reach = .Incomplete then none else some nb.entry.link) := by
  unfold nd.Nd.resolved
  obtain ⟨o, ho, hov⟩ := entry_spec n addr
  rw [ho, Std.bind_ok]
  cases hf : n.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr)) with
  | none =>
    rw [hf] at hov; subst hov; exact ⟨none, rfl, rfl⟩
  | some nb =>
    rw [hf] at hov; subst hov
    cases hfl : nb.failed
    · simp only [Option.bind_some, hfl, Bool.false_eq_true, ↓reduceIte]
      cases hr : nb.entry.reach <;> simp [hr]
    · simp [hfl]

theorem resolved_iff_cache {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (addr : U128) :
    ∃ r, nd.Nd.resolved Mem s.nd addr = ok r ∧
      (∀ m, r = some m → ∃ en, q.nd.cache (ip6Of addr) = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf m)) ∧
      (r = none → ∀ en, q.nd.cache (ip6Of addr) = some en → en.reach = .incomplete) := by
  obtain ⟨r, hr, hrv⟩ := resolved_spec s.nd addr
  refine ⟨r, hr, ?_, ?_⟩
  · intro m hm
    rw [hm] at hrv
    rw [inv.cache_eq]
    cases hf : s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr)) with
    | none => rw [hf] at hrv; simp at hrv
    | some nb =>
      rw [hf] at hrv
      cases hfl : nb.failed
      · simp only [Option.bind_some, hfl, Bool.false_eq_true, ↓reduceIte] at hrv ⊢
        cases hrc : nb.entry.reach <;> simp [hrc] at hrv
        all_goals (subst hrv; exact ⟨readEntry nb.entry, rfl, by simp [readEntry, readReach, hrc], by simp [readEntry, hrc]⟩)
      · simp [hfl] at hrv
  · intro hnone en hen
    rw [hnone] at hrv
    rw [inv.cache_eq] at hen
    cases hf : s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr)) with
    | none => rw [hf] at hen; simp at hen
    | some nb =>
      rw [hf] at hrv hen
      cases hfl : nb.failed
      · simp only [Option.bind_some, hfl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hen hrv
        subst hen
        cases hrc : nb.entry.reach <;> simp [hrc] at hrv
        simp [readEntry, readReach, hrc]
      · simp [hfl] at hen

theorem active_count_loop_spec (n : ArrayNd) :
    ∀ (k : Nat) (cnt at' : Usize), 8 - at'.val = k → at'.val ≤ 8 → cnt.val ≤ at'.val →
      ∃ r, nd.Nd.active_count_loop n.cache.to_slice cnt at' = ok r ∧
        r.val = cnt.val + activeCount (n.cache.val.drop at'.val) := by
  intro k
  induction k with
  | zero =>
    intro cnt at' hk hle hcnt
    rw [nd.Nd.active_count_loop.eq_1]
    have hlen8 : n.cache.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
    rw [hlen8]
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    have hdrop : n.cache.val.drop at'.val = [] := List.drop_eq_nil_of_le (by rw [cache_len_8]; omega)
    exact ⟨cnt, rfl, by simp [hdrop, activeCount]⟩
  | succ k ih =>
    intro cnt at' hk hle hcnt
    rw [nd.Nd.active_count_loop.eq_1]
    have hlen8 : n.cache.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
    rw [hlen8]
    have hlt : at' < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat8 : at'.val < n.cache.val.length := by rw [cache_len_8]; omega
    obtain ⟨nb, hnb, hnbv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.cache.to_slice at' (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
    rw [hnb, Std.bind_ok]
    have hdrop : n.cache.val.drop at'.val = nb :: n.cache.val.drop (at'.val + 1) := by
      rw [List.drop_eq_getElem_cons hat8]
      simp only [Array.val_to_slice] at hnbv; rw [hnbv]
    let isAct : Bool := nb.address != 0#u128 && !nb.failed && match nb.entry.reach with
      | .Incomplete | .Delay | .Probe => true | _ => false
    have hshape :
        (do let b ← match nb.entry.reach with
              | .Incomplete => ok true | .Reachable => ok false | .Stale => ok false
              | .Delay => ok true | .Probe => ok true
            if ((nb.address != 0#u128) && (¬ nb.failed)) && b then cnt + 1#usize else ok cnt) =
        (if isAct = true then cnt + 1#usize else ok cnt) := by
      cases hrc : nb.entry.reach <;> cases hfl : nb.failed <;> simp [isAct, hrc, hfl]
    have hstep_cnt : ∃ cnt1 : Usize,
        (do let b ← match nb.entry.reach with
              | .Incomplete => ok true | .Reachable => ok false | .Stale => ok false
              | .Delay => ok true | .Probe => ok true
            if ((nb.address != 0#u128) && (¬ nb.failed)) && b then cnt + 1#usize else ok cnt) = ok cnt1 ∧
        cnt1.val = cnt.val + if isAct then 1 else 0 := by
      rw [hshape]
      by_cases hA : isAct = true
      · obtain ⟨c1, hc1, hc1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := cnt) (y := 1#usize) (by scalar_tac))
        exact ⟨c1, by rw [ite_eq_left_of_eq_true _ _ (eq_true hA)]; exact hc1,
          by rw [ite_eq_left_of_eq_true _ _ (eq_true hA)]; scalar_tac⟩
      · have hA' : isAct = false := by simpa using hA
        exact ⟨cnt, by rw [ite_eq_right_of_eq_false _ _ (eq_false hA)],
          by rw [hA']; rfl⟩
    obtain ⟨cnt1, hcnt1, hcnt1v⟩ := hstep_cnt
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hcnt1_le : cnt1.val ≤ at1.val := by
      have : (if isAct then 1 else 0) ≤ 1 := by split <;> omega
      scalar_tac
    obtain ⟨r, hr, hrv⟩ := ih cnt1 at1 (by scalar_tac) (by scalar_tac) hcnt1_le
    refine ⟨r, ?_, ?_⟩
    · have hrun : (do
        let b ← match nb.entry.reach with
          | .Incomplete => ok true | .Reachable => ok false | .Stale => ok false
          | .Delay => ok true | .Probe => ok true
        let count1 ← if ((nb.address != 0#u128) && (¬ nb.failed)) && b then cnt + 1#usize else ok cnt
        let at1 ← at' + 1#usize
        nd.Nd.active_count_loop n.cache.to_slice count1 at1) = ok r := by
        have hbind : (do
          let b ← match nb.entry.reach with
            | .Incomplete => ok true | .Reachable => ok false | .Stale => ok false
            | .Delay => ok true | .Probe => ok true
          if ((nb.address != 0#u128) && (¬ nb.failed)) && b then cnt + 1#usize else ok cnt) = ok cnt1 := hcnt1
        cases hrc : nb.entry.reach <;> simp only [hrc, Std.bind_ok] at hbind ⊢ <;>
          (rw [hbind, Std.bind_ok, hat1, Std.bind_ok]; exact hr)
      exact hrun
    · rw [hrv, hcnt1v, hdrop]
      have ha1 : at1.val = at'.val + 1 := by scalar_tac
      rw [ha1]; unfold activeCount; rw [List.countP_cons]
      change cnt.val + (if isAct = true then 1 else 0) + activeCount (n.cache.val.drop (at'.val + 1)) =
        cnt.val + (activeCount (n.cache.val.drop (at'.val + 1)) + if isAct = true then 1 else 0)
      omega

end LinkLayerNdCore
