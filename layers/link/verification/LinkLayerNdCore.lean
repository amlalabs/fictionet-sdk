import LinkLayerState
import LinkLayerReceive
import LinkLayerArp
import LinkNdHostRfc
import LinkRfc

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
   `prune_owed`). The upward pull is proved in `LinkLayerTop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp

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
theorem owed_up_len_16 (s : ArrayLink) : s.owed_up.val.length = 16 := s.owed_up.property

theorem array_set_val {α : Type} {n : Usize} (a : Std.Array α n) (i : Usize) (v : α) :
    (a.set i v).val = a.val.set i.val v := by
  simp [Std.Array.set]

theorem own_capacity_eq (n : ArrayNd) :
    nd.Nd.own_capacity Mem n = ok 4#usize := by
  unfold nd.Nd.own_capacity
  simp only [mem_own_ref, array_as_ref_eq, Std.bind_ok, ok.injEq]
  apply UScalar.eq_of_val_eq
  simp [Slice.len, Slice.length, Array.val_to_slice, own_len_4]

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

/-- If `dropped` is non-empty under `StateInv`, any `missedAt` at `t ≥ s.now` yields `m = true`. -/
theorem dropped_forces_missed {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {dropped live : List _root_.Link.Calls.Solicited}
    (hdis : q.nd.ipv6Disabled = false)
    (hperm : q.nd.owedNa.Perm (dropped ++ live))
    (hdrop : ∀ x ∈ dropped, q.nd.missedDeadline = true ∨
      ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
        (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
          (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
        x.received + 1000 < s.now.val))
    {t : Nat} (ht : s.now.val ≤ t) {m : Bool} (hm : _root_.Link.Calls.missedAt c q.nd t m)
    {x : _root_.Link.Calls.Solicited} (hx : x ∈ dropped) :
    m = true := by
  apply hm.mpr
  rcases hdrop x hx with hmd | ⟨h1, h2, h3⟩
  · exact Or.inl hmd
  · right
    refine ⟨hdis, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ?_, h1, h2, by unfold _root_.Link.Nd.Host.maxAnycastDelayTime; omega⟩)))⟩
    exact hperm.mem_iff.mpr (List.mem_append_left live hx)

/-- Silent step predicate at time `t` (no below/above/up/down I/O). -/
def SilentAt (c : _root_.Link.Calls.Config) (t : Nat) (e : _root_.Link.Calls.Ev) : Prop :=
  (_root_.Link.Calls.rfc c).below e = [] ∧
  (_root_.Link.Calls.rfc c).above e = [] ∧
  (_root_.Link.Calls.rfc c).up e = [] ∧
  (_root_.Link.Calls.rfc c).down e = [] ∧
  ((_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t)

theorem silentAt_append {c : _root_.Link.Calls.Config} {t : Nat} {es₁ es₂ : List _root_.Link.Calls.Ev}
    (h₁ : ∀ e ∈ es₁, SilentAt c t e) (h₂ : ∀ e ∈ es₂, SilentAt c t e) :
    ∀ e ∈ es₁ ++ es₂, SilentAt c t e := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact h₁ e h
  · exact h₂ e h

/-- Preservation of the 5 Router Solicitation fields needed by `SolicitAtInv` (with
`solicit_at` either unchanged or cleared to `U64.MAX`). -/
def RsFieldsUnchangedOrCleared (s s' : ArrayLink) : Prop :=
  s'.nd.solicitations = s.nd.solicitations ∧
  s'.nd.enabled_at = s.nd.enabled_at ∧
  s'.nd.rs_delay = s.nd.rs_delay ∧
  s'.nd.last_rs = s.nd.last_rs ∧
  (s'.nd.solicit_at = s.nd.solicit_at ∨ s'.nd.solicit_at = core.num.U64.MAX)

theorem rsFieldsUnchangedOrCleared_refl (s : ArrayLink) : RsFieldsUnchangedOrCleared s s :=
  ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩

theorem rsFieldsUnchangedOrCleared_trans {s₁ s₂ s₃ : ArrayLink}
    (h1 : RsFieldsUnchangedOrCleared s₁ s₂) (h2 : RsFieldsUnchangedOrCleared s₂ s₃) :
    RsFieldsUnchangedOrCleared s₁ s₃ :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.elim (fun h => h1.2.2.2.2.elim (fun h' => Or.inl (h.trans h')) (fun h' => Or.inr (h.trans h'))) Or.inr⟩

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

theorem own_place_in_loop_spec (sl : Slice nd.Own) (addr : U128) (hlen : sl.val.length ≤ 4) :
    ∀ (k : Nat) (at' : Usize), sl.val.length - at'.val = k → at'.val ≤ sl.val.length →
      ∃ idx, nd.own_place_in_loop sl addr at' = ok idx ∧
        at'.val ≤ idx.val ∧ idx.val ≤ sl.val.length ∧
        (∀ j, at'.val ≤ j → j < idx.val → (sl.val[j]?).map nd.Own.address ≠ some addr) ∧
        (idx.val < sl.val.length → ∃ o, sl.val[idx.val]? = some o ∧ o.address = addr) := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    rw [nd.own_place_in_loop.eq_1]
    have hnot : ¬ (at' < sl.len) := by
      have : sl.len.val = sl.val.length := by simp [Slice.len, Slice.length]
      scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    have hsl : sl.len.val = sl.val.length := by simp [Slice.len, Slice.length]
    exact ⟨sl.len, rfl, by omega, by omega, fun j h1 h2 => by omega, fun h => by omega⟩
  | succ k ih =>
    intro at' hk hle
    rw [nd.own_place_in_loop.eq_1]
    have hsl : sl.len.val = sl.val.length := by simp [Slice.len, Slice.length]
    have hlt : at' < sl.len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat_lt : at'.val < sl.val.length := by omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec sl at' (by simp [Slice.length]; exact hat_lt))
    rw [ho, Std.bind_ok]
    have hget : sl.val[at'.val]? = some o := by rw [List.getElem?_eq_getElem hat_lt, hov]
    by_cases heq : o.address = addr
    · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
      exact ⟨at', rfl, le_refl _, hle, fun j h1 h2 => by omega, fun _ => ⟨o, hget, heq⟩⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)]
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok]
      obtain ⟨idx, hidx, h1, h2, h3, h4⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      refine ⟨idx, hidx, by omega, h2, fun j hj1 hj2 => ?_, h4⟩
      by_cases hj : j = at'.val
      · subst hj; rw [hget]; simp [heq]
      · exact h3 j (by scalar_tac) hj2

theorem own_place_spec (n : ArrayNd) (addr : U128) (hlen : n.own_len.val ≤ 4) :
    ∃ idx, nd.Nd.own_place Mem n addr = ok idx ∧
      idx.val ≤ n.own_len.val ∧
      (∀ j < idx.val, (n.own.val[j]?).map nd.Own.address ≠ some addr) ∧
      (idx.val < n.own_len.val → ∃ o, n.own.val[idx.val]? = some o ∧ o.address = addr) := by
  unfold nd.Nd.own_place nd.own_place_in
  obtain ⟨sl, hsl, hslv, hsll⟩ := owned_spec n hlen
  rw [hsl, Std.bind_ok]
  have hsl_len : sl.val.length = n.own_len.val := by simpa [Slice.length] using hsll
  obtain ⟨idx, hidx, -, hle, hne, heq⟩ :=
    own_place_in_loop_spec sl addr (by omega) sl.val.length 0#usize (by simp) (Nat.zero_le _)
  rw [hsl_len] at hle heq
  refine ⟨idx, hidx, hle, fun j hj => ?_, fun hlt => ?_⟩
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

theorem assigned_source_iff_assigned {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∃ a, nd.Nd.assigned_source Mem s.nd = ok a ∧
      (a ≠ 0#u128 → q.nd.assigned (ip6Of a) = true) ∧
      (a = 0#u128 ↔ ¬ ∃ x, q.nd.assigned x = true) := by
  obtain ⟨a, ha, hne, hz⟩ := assigned_source_spec s.nd inv.own_len_le
    (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
  refine ⟨a, ha, ?_, ?_⟩
  · intro h
    obtain ⟨o, ho, hasg, rfl⟩ := hne h
    unfold _root_.Link.Calls.NdState.assigned
    rw [inv.own_eq, List.any_eq_true]
    exact ⟨⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩,
      List.mem_filterMap.mpr ⟨o, ho, by simp [hasg]⟩, by simp⟩
  · constructor
    · rintro rfl ⟨x, hx⟩
      unfold _root_.Link.Calls.NdState.assigned at hx
      rw [inv.own_eq, List.any_eq_true] at hx
      obtain ⟨oa, hoa, hcond⟩ := hx
      obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hoa
      cases hs : o.state with
      | Tentative => simp [hs] at hfm; subst hfm; simp at hcond
      | Assigned => exact hz rfl o ho hs
      | Duplicate => simp [hs] at hfm
    · intro hno
      by_contra hne0
      obtain ⟨o, ho, hasg, rfl⟩ := hne hne0
      apply hno
      refine ⟨ip6Of o.address, ?_⟩
      unfold _root_.Link.Calls.NdState.assigned
      rw [inv.own_eq, List.any_eq_true]
      exact ⟨⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩,
        List.mem_filterMap.mpr ⟨o, ho, by simp [hasg]⟩, by simp⟩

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

theorem has_tentative_iff {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ b, nd.Nd.has_tentative Mem s.nd = ok b ∧
      (b = true ↔ ∃ oa ∈ q.nd.own, ∃ d, oa.status = .tentative d) := by
  obtain ⟨b, hb, hbf⟩ := has_tentative_spec s.nd inv.own_len_le
  refine ⟨b, hb, hbf.trans ?_⟩
  rw [inv.own_eq]
  constructor
  · rintro ⟨o, ho, ht⟩
    exact ⟨⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩,
      List.mem_filterMap.mpr ⟨o, ho, by simp [ht]⟩, ⟨o.dad.sent.val, o.dad.received.val⟩, rfl⟩
  · rintro ⟨oa, hoa, d, hd⟩
    obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hoa
    cases hs : o.state with
    | Tentative => exact ⟨o, ho, hs⟩
    | Assigned => simp [hs] at hfm; subst hfm; simp at hd
    | Duplicate => simp [hs] at hfm

theorem place_loop_spec (n : ArrayNd) (addr : U128) :
    ∀ (k : Nat) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ idx, nd.Nd.place_loop addr n.cache.to_slice at' = ok idx ∧
        at'.val ≤ idx.val ∧ idx.val ≤ 8 ∧
        (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧ nb.address = addr) ∧
        (∀ j, at'.val ≤ j → j < idx.val → ∀ nb, n.cache.val[j]? = some nb → nb.address ≠ addr) := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    rw [nd.Nd.place_loop.eq_1]
    have hlen8 : n.cache.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
    rw [hlen8]
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨8#usize, rfl, by scalar_tac, by scalar_tac, fun h => by scalar_tac, fun j h1 h2 => by scalar_tac⟩
  | succ k ih =>
    intro at' hk hle
    rw [nd.Nd.place_loop.eq_1]
    have hlen8 : n.cache.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
    rw [hlen8]
    have hlt : at' < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat8 : at'.val < n.cache.val.length := by rw [cache_len_8]; omega
    obtain ⟨nb, hnb, hnbv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.cache.to_slice at' (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
    rw [hnb, Std.bind_ok]
    have hget : n.cache.val[at'.val]? = some nb := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnbv; rw [hnbv]
    by_cases heq : nb.address = addr
    · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
      exact ⟨at', rfl, le_refl _, hle, fun _ => ⟨nb, hget, heq⟩, fun j h1 h2 => by omega⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)]
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok]
      obtain ⟨idx, hidx, h1, h2, h3, h4⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      refine ⟨idx, hidx, by omega, h2, h3, fun j hj1 hj2 nb' hnb' => ?_⟩
      by_cases hj : j = at'.val
      · subst hj; rw [hget] at hnb'; cases hnb'; exact heq
      · exact h4 j (by scalar_tac) hj2 nb' hnb'

theorem place_spec (n : ArrayNd) (addr : U128) :
    ∃ idx, nd.Nd.place Mem n addr = ok idx ∧
      idx.val ≤ 8 ∧
      (addr = 0#u128 → idx.val = 8) ∧
      (idx.val < 8 → addr ≠ 0#u128 ∧ ∃ nb, n.cache.val[idx.val]? = some nb ∧ nb.address = addr) ∧
      (addr ≠ 0#u128 → ∀ j < idx.val, ∀ nb, n.cache.val[j]? = some nb → nb.address ≠ addr) := by
  unfold nd.Nd.place
  simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
  have hlen8 : n.cache.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
  by_cases hz : addr = 0#u128
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hz), hlen8]
    exact ⟨8#usize, rfl, by decide, fun _ => rfl, fun h => by scalar_tac, fun h => absurd hz h⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
    obtain ⟨idx, hidx, -, hle, hlt, hne⟩ := place_loop_spec n addr 8 0#usize (by decide) (by decide)
    exact ⟨idx, hidx, hle, fun h => absurd h hz, fun h => ⟨hz, hlt h⟩, fun _ j hj => hne j (Nat.zero_le _) hj⟩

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

/-- The ARP fields of `StateInv` read only the neighbour table, clock and
broadcast list of the link and the ARP side of the model. -/
theorem arp_fields_congr {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q q' : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hb : s'.ipv4_broadcasts = s.ipv4_broadcasts) (hn : s'.neighbours = s.neighbours)
    (hnow : s'.now = s.now) (hk : s'.keep_ms = s.keep_ms)
    (hf : q'.failed4 = q.failed4) (harp : q'.arp = q.arp) :
    ArpBroadcastsAgree s' c.station ∧
    (∀ row ∈ s'.neighbours.val, row.kept = .Unresolved → row.want = .Yes) ∧
    (∀ row ∈ s'.neighbours.val, row.kept = .Unresolved →
      row.sent.val ≤ 3 ∧ (0 < row.sent.val → row.want = .Yes ∧ ArpFailureAttemptHistory q' row)) ∧
    (∀ row ∈ s'.neighbours.val, row.kept = .Unresolved →
      (∀ expiry, (bytes4 row.address, expiry) ∈ q'.failed4 → expiry ≤ s'.now.val) ∧
      (0 < row.sent.val → ∀ entry ∈ q'.arp.table, entry.1.spa = bytes4 row.address →
        entry.2 + s'.keep_ms.val ≤ s'.now.val)) ∧
    (∀ (address : U32) (expiry : Nat), s'.now.val < expiry →
      ((bytes4 address, expiry) ∈ q'.failed4 ↔
        ∃ row ∈ s'.neighbours.val, row.kept = .Empty ∧ row.address = address ∧ row.until.val = expiry)) := by
  have hhist : ∀ row, ArpFailureAttemptHistory q' row ↔ ArpFailureAttemptHistory q row := by
    intro row; unfold ArpFailureAttemptHistory; rw [hf, harp]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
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
  obtain ⟨idx, hidx, hle, hz, hlt, hne⟩ := place_spec n addr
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

theorem active_count_spec (n : ArrayNd) :
    ∃ r, nd.Nd.active_count Mem n = ok r ∧ r.val = activeCount n.cache.val ∧ r.val ≤ 8 := by
  unfold nd.Nd.active_count
  simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
  obtain ⟨r, hr, hrv⟩ := active_count_loop_spec n 8 0#usize 0#usize (by decide) (by decide) (by decide)
  have hle : activeCount n.cache.val ≤ 8 := by
    unfold activeCount
    have := List.countP_le_length (l := n.cache.val) (p := fun nb => nb.address != 0#u128 && !nb.failed && match nb.entry.reach with
      | .Incomplete | .Delay | .Probe => true | _ => false)
    rw [cache_len_8] at this; exact this
  exact ⟨r, hr, by simpa using hrv, by simp at hrv; omega⟩

theorem first_empty_loop_spec (n : ArrayNd) :
    ∀ (k : Nat) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ idx, nd.Nd.first_empty_loop n.cache.to_slice at' = ok idx ∧
        at'.val ≤ idx.val ∧ idx.val ≤ 8 ∧
        (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧ nb.address = 0#u128) ∧
        (∀ j, at'.val ≤ j → j < idx.val → ∀ nb, n.cache.val[j]? = some nb → nb.address ≠ 0#u128) := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    rw [nd.Nd.first_empty_loop.eq_1]
    have hlen8 : n.cache.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
    rw [hlen8]
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨8#usize, rfl, by scalar_tac, by scalar_tac, fun h => by scalar_tac, fun j h1 h2 => by scalar_tac⟩
  | succ k ih =>
    intro at' hk hle
    rw [nd.Nd.first_empty_loop.eq_1]
    have hlen8 : n.cache.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
    rw [hlen8]
    have hlt : at' < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat8 : at'.val < n.cache.val.length := by rw [cache_len_8]; omega
    obtain ⟨nb, hnb, hnbv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.cache.to_slice at' (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
    rw [hnb, Std.bind_ok]
    have hget : n.cache.val[at'.val]? = some nb := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnbv; rw [hnbv]
    by_cases hz : nb.address = 0#u128
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
      exact ⟨at', rfl, le_refl _, hle, fun _ => ⟨nb, hget, hz⟩, fun j h1 h2 => by omega⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok]
      obtain ⟨idx, hidx, h1, h2, h3, h4⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      refine ⟨idx, hidx, by omega, h2, h3, fun j hj1 hj2 nb' hnb' => ?_⟩
      by_cases hj : j = at'.val
      · subst hj; rw [hget] at hnb'; cases hnb'; exact hz
      · exact h4 j (by scalar_tac) hj2 nb' hnb'

theorem first_empty_spec (n : ArrayNd) :
    ∃ idx, nd.Nd.first_empty Mem n = ok idx ∧
      idx.val ≤ 8 ∧
      (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧ nb.address = 0#u128) ∧
      (∀ j < idx.val, ∀ nb, n.cache.val[j]? = some nb → nb.address ≠ 0#u128) := by
  unfold nd.Nd.first_empty
  simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
  obtain ⟨idx, hidx, -, hle, hlt, hne⟩ := first_empty_loop_spec n 8 0#usize (by decide) (by decide)
  exact ⟨idx, hidx, hle, hlt, fun j hj => hne j (Nat.zero_le _) hj⟩

theorem first_stale_loop_spec (n : ArrayNd) :
    ∀ (k : Nat) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ idx, nd.Nd.first_stale_loop n.cache.to_slice at' = ok idx ∧
        at'.val ≤ idx.val ∧ idx.val ≤ 8 ∧
        (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧ nb.entry.reach = .Stale ∧ nb.want_ns = .Nothing) ∧
        (∀ j, at'.val ≤ j → j < idx.val → ∀ nb, n.cache.val[j]? = some nb →
          ¬ (nb.entry.reach = .Stale ∧ nb.want_ns = .Nothing)) := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    rw [nd.Nd.first_stale_loop.eq_1]
    have hlen8 : n.cache.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
    rw [hlen8]
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨8#usize, rfl, by scalar_tac, by scalar_tac, fun h => by scalar_tac, fun j h1 h2 => by scalar_tac⟩
  | succ k ih =>
    intro at' hk hle
    rw [nd.Nd.first_stale_loop.eq_1]
    have hlen8 : n.cache.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
    rw [hlen8]
    have hlt : at' < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat8 : at'.val < n.cache.val.length := by rw [cache_len_8]; omega
    obtain ⟨nb, hnb, hnbv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.cache.to_slice at' (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
    rw [hnb, Std.bind_ok]
    have hget : n.cache.val[at'.val]? = some nb := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnbv; rw [hnbv]
    have hstep_skip : ¬ (nb.entry.reach = .Stale ∧ nb.want_ns = .Nothing) →
        ∃ idx, (do let at1 ← at' + 1#usize; nd.Nd.first_stale_loop n.cache.to_slice at1) = ok idx ∧
          at'.val ≤ idx.val ∧ idx.val ≤ 8 ∧
          (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧ nb.entry.reach = .Stale ∧ nb.want_ns = .Nothing) ∧
          (∀ j, at'.val ≤ j → j < idx.val → ∀ nb, n.cache.val[j]? = some nb →
            ¬ (nb.entry.reach = .Stale ∧ nb.want_ns = .Nothing)) := by
      intro hnot_st
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok]
      obtain ⟨idx, hidx, h1, h2, h3, h4⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      refine ⟨idx, hidx, by omega, h2, h3, fun j hj1 hj2 nb' hnb' => ?_⟩
      by_cases hj : j = at'.val
      · subst hj; rw [hget] at hnb'; cases hnb'; exact hnot_st
      · exact h4 j (by scalar_tac) hj2 nb' hnb'
    cases hrc : nb.entry.reach <;> cases hwn : nb.want_ns <;>
      simp only [Std.bind_ok, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    case Stale.Nothing =>
      exact ⟨at', rfl, le_refl _, hle, fun _ => ⟨nb, hget, hrc, hwn⟩, fun j h1 h2 => by omega⟩
    all_goals exact hstep_skip (by simp [hrc, hwn])

theorem first_stale_spec (n : ArrayNd) :
    ∃ idx, nd.Nd.first_stale Mem n = ok idx ∧
      idx.val ≤ 8 ∧
      (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧ nb.entry.reach = .Stale ∧ nb.want_ns = .Nothing) ∧
      (∀ j < idx.val, ∀ nb, n.cache.val[j]? = some nb → ¬ (nb.entry.reach = .Stale ∧ nb.want_ns = .Nothing)) := by
  unfold nd.Nd.first_stale
  simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
  obtain ⟨idx, hidx, -, hle, hlt, hne⟩ := first_stale_loop_spec n 8 0#usize (by decide) (by decide)
  exact ⟨idx, hidx, hle, hlt, fun j hj => hne j (Nat.zero_le _) hj⟩

theorem earliest_inactive_loop_spec (n : ArrayNd) :
    ∀ (k : Nat) (best : Usize) (best_dl : U64) (at' : Usize),
      8 - at'.val = k → at'.val ≤ 8 → best.val ≤ 8 →
      (best.val < 8 → ∃ nb, n.cache.val[best.val]? = some nb ∧
        (nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing) →
      ∃ idx, nd.Nd.earliest_inactive_loop n.cache.to_slice best best_dl at' = ok idx ∧
        idx.val ≤ 8 ∧
        (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧
          (nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing) ∧
        (idx.val = 8 → best.val = 8 ∧ ∀ j, at'.val ≤ j → j < 8 → ∀ nb, n.cache.val[j]? = some nb →
          ¬ ((nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing)) := by
  intro k
  induction k with
  | zero =>
    intro best best_dl at' hk hle hble hbinv
    rw [nd.Nd.earliest_inactive_loop.eq_1]
    have hlen8 : n.cache.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
    rw [hlen8]
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨best, rfl, hble, hbinv, fun h => ⟨h, fun j h1 h2 => by omega⟩⟩
  | succ k ih =>
    intro best best_dl at' hk hle hble hbinv
    rw [nd.Nd.earliest_inactive_loop.eq_1]
    have hlen8 : n.cache.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
    rw [hlen8]
    have hlt : at' < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat8 : at'.val < n.cache.val.length := by rw [cache_len_8]; omega
    obtain ⟨nb, hnb, hnbv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.cache.to_slice at' (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
    rw [hnb, Std.bind_ok]
    have hget : n.cache.val[at'.val]? = some nb := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnbv; rw [hnbv]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hinactive_case : (nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) → nb.want_ns = .Nothing →
        ∃ best1 best_dl1,
          (if (best = 8#usize) || (nb.deadline < best_dl) then ok (at', nb.deadline) else ok (best, best_dl)) =
            ok (best1, best_dl1) ∧
          best1.val < 8 ∧
          (∃ nb1, n.cache.val[best1.val]? = some nb1 ∧
            (nb1.entry.reach = .Stale ∨ nb1.entry.reach = .Reachable) ∧ nb1.want_ns = .Nothing) := by
      intro hrc hwn
      by_cases hcond : ((best = 8#usize) || (nb.deadline < best_dl)) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        exact ⟨at', nb.deadline, rfl, by omega, ⟨nb, hget, hrc, hwn⟩⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
        have hne8 : best.val ≠ 8 := by
          intro heq; apply hcond
          have hbe : best = 8#usize := UScalar.eq_of_val_eq (by simpa using heq)
          simp [hbe]
        exact ⟨best, best_dl, rfl, by omega, hbinv (by omega)⟩
    have hskip : ¬ ((nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing) →
        ∃ idx, (do let at1 ← at' + 1#usize; nd.Nd.earliest_inactive_loop n.cache.to_slice best best_dl at1) = ok idx ∧
          idx.val ≤ 8 ∧
          (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧
            (nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing) ∧
          (idx.val = 8 → best.val = 8 ∧ ∀ j, at'.val ≤ j → j < 8 → ∀ nb, n.cache.val[j]? = some nb →
            ¬ ((nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing)) := by
      intro hnot_in
      rw [hat1, Std.bind_ok]
      obtain ⟨idx, hidx, h1, h2, h3⟩ := ih best best_dl at1 (by scalar_tac) (by scalar_tac) hble hbinv
      refine ⟨idx, hidx, h1, h2, fun h8 => ?_⟩
      obtain ⟨hb8, hall⟩ := h3 h8
      refine ⟨hb8, fun j hj1 hj2 nb' hnb' => ?_⟩
      by_cases hj : j = at'.val
      · subst hj; rw [hget] at hnb'; cases hnb'; exact hnot_in
      · exact hall j (by scalar_tac) hj2 nb' hnb'
    cases hrc : nb.entry.reach <;> cases hwn : nb.want_ns <;>
      simp only [Std.bind_ok, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    case Reachable.Nothing =>
      obtain ⟨best1, best_dl1, hpair, hb1lt, hb1inv⟩ := hinactive_case (Or.inr hrc) hwn
      obtain ⟨idx, hidx, h1, h2, h3⟩ := ih best1 best_dl1 at1 (by scalar_tac) (by scalar_tac) (by omega) (fun _ => hb1inv)
      refine ⟨idx, ?_, h1, h2, fun h8 => absurd (h3 h8).1 (by omega)⟩
      rw [hpair, Std.bind_ok]; simp [hat1, hidx]
    case Stale.Nothing =>
      obtain ⟨best1, best_dl1, hpair, hb1lt, hb1inv⟩ := hinactive_case (Or.inl hrc) hwn
      obtain ⟨idx, hidx, h1, h2, h3⟩ := ih best1 best_dl1 at1 (by scalar_tac) (by scalar_tac) (by omega) (fun _ => hb1inv)
      refine ⟨idx, ?_, h1, h2, fun h8 => absurd (h3 h8).1 (by omega)⟩
      rw [hpair, Std.bind_ok]; simp [hat1, hidx]
    all_goals exact hskip (by simp [hrc, hwn])

theorem earliest_inactive_spec (n : ArrayNd) :
    ∃ idx, nd.Nd.earliest_inactive Mem n = ok idx ∧
      idx.val ≤ 8 ∧
      (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧
        (nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing) ∧
      (idx.val = 8 → ∀ nb ∈ n.cache.val,
        ¬ ((nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing)) := by
  unfold nd.Nd.earliest_inactive
  simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
  have hlen8 : n.cache.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
  rw [hlen8]
  obtain ⟨idx, hidx, hle, hlt, heq8⟩ :=
    earliest_inactive_loop_spec n 8 8#usize core.num.U64.MAX 0#usize (by decide) (by decide) (by decide) (fun h => by scalar_tac)
  refine ⟨idx, hidx, hle, hlt, fun h8 nb hnb => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
  have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
  exact (heq8 h8).2 j (Nat.zero_le _) hj8 _ (List.getElem?_eq_getElem hj)

theorem victim_spec (n : ArrayNd) :
    ∃ idx, nd.Nd.victim Mem n = ok idx ∧
      idx.val ≤ 8 ∧
      (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧
        (nb.address = 0#u128 ∨
          ((nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing))) ∧
      (idx.val = 8 → ∀ nb ∈ n.cache.val,
        nb.address ≠ 0#u128 ∧
        ¬ ((nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing)) := by
  unfold nd.Nd.victim
  rw [cache_len_eq, Std.bind_ok]
  obtain ⟨emp, hemp, hemp_le, hemp_lt, hemp_ne⟩ := first_empty_spec n
  rw [hemp, Std.bind_ok]
  by_cases he : emp < 8#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true he)]
    have hlt : emp.val < 8 := by scalar_tac
    obtain ⟨nb, hnb, hz⟩ := hemp_lt hlt
    exact ⟨emp, rfl, hemp_le, fun _ => ⟨nb, hnb, Or.inl hz⟩, fun h => by omega⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false he)]
    have hemp8 : emp.val = 8 := by
      have : ¬ (emp.val < 8) := fun hc => he (by scalar_tac)
      omega
    obtain ⟨st, hst, hst_le, hst_lt, -⟩ := first_stale_spec n
    rw [hst, Std.bind_ok]
    by_cases hs : st < 8#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
      have hlt : st.val < 8 := by scalar_tac
      obtain ⟨nb, hnb, hrc, hwn⟩ := hst_lt hlt
      exact ⟨st, rfl, hst_le, fun _ => ⟨nb, hnb, Or.inr ⟨Or.inl hrc, hwn⟩⟩, fun h => by omega⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
      obtain ⟨ei, hei, hei_le, hei_lt, hei_8⟩ := earliest_inactive_spec n
      refine ⟨ei, hei, hei_le, ?_, fun h8 nb hnb => ?_⟩
      · intro hlt; obtain ⟨nb, hnb, hrc, hwn⟩ := hei_lt hlt
        exact ⟨nb, hnb, Or.inr ⟨hrc, hwn⟩⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
        exact ⟨hemp_ne j (by omega) _ (List.getElem?_eq_getElem hj), hei_8 h8 _ hnb⟩

theorem is_router_loop_spec (n : ArrayNd) (addr : U128) :
    ∀ (k : Nat) (at' : Usize), 2 - at'.val = k → at'.val ≤ 2 →
      ∃ b, nd.Nd.is_router_loop addr n.routers.to_slice at' = ok b ∧
        (b = true ↔ addr ≠ 0#u128 ∧ ∃ j, at'.val ≤ j ∧ j < 2 ∧ ∃ r, n.routers.val[j]? = some r ∧ r.address = addr) := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    rw [nd.Nd.is_router_loop.eq_1]
    have hlen2 : n.routers.to_slice.len = 2#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, routers_len_2]
    rw [hlen2]
    have hnot : ¬ (at' < 2#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨false, rfl, by simp only [Bool.false_eq_true, false_iff, not_and, not_exists]; intro _ j h1 h2; omega⟩
  | succ k ih =>
    intro at' hk hle
    rw [nd.Nd.is_router_loop.eq_1]
    have hlen2 : n.routers.to_slice.len = 2#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, routers_len_2]
    rw [hlen2]
    have hlt : at' < 2#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat2 : at'.val < n.routers.val.length := by rw [routers_len_2]; omega
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.routers.to_slice at' (by simp [Slice.length, Array.val_to_slice, routers_len_2]; omega))
    rw [hr, Std.bind_ok]
    have hget : n.routers.val[at'.val]? = some r := by
      rw [List.getElem?_eq_getElem hat2]; simp only [Array.val_to_slice] at hrv; rw [hrv]
    by_cases hcond : ((decide (r.address = addr) && (addr != 0#u128)) = true)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
      exact ⟨true, rfl, by simp only [true_iff]; exact ⟨hcond.2, at'.val, le_refl _, by omega, r, hget, hcond.1⟩⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok]
      obtain ⟨b, hb, hbf⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      refine ⟨b, hb, hbf.trans ⟨?_, ?_⟩⟩
      · rintro ⟨hnz, j, h1, h2, r', hr', ha⟩; exact ⟨hnz, j, by scalar_tac, h2, r', hr', ha⟩
      · rintro ⟨hnz, j, h1, h2, r', hr', ha⟩
        by_cases hj : j = at'.val
        · subst hj; rw [hget] at hr'; cases hr'
          exfalso; apply hcond; simp [ha, hnz]
        · exact ⟨hnz, j, by scalar_tac, h2, r', hr', ha⟩

theorem is_router_spec (n : ArrayNd) (addr : U128) :
    nd.Nd.is_router Mem n addr =
      ok (decide (addr ≠ 0#u128 ∧ ∃ r ∈ n.routers.val, r.address = addr)) := by
  unfold nd.Nd.is_router
  simp only [mem_routers_ref, array_as_ref_eq, Std.bind_ok]
  obtain ⟨b, hb, hbf⟩ := is_router_loop_spec n addr 2 0#usize (by decide) (by decide)
  rw [hb]; congr 1
  have hiff : b = true ↔ addr ≠ 0#u128 ∧ ∃ r ∈ n.routers.val, r.address = addr := by
    apply hbf.trans
    constructor
    · rintro ⟨hnz, j, -, -, r, hr, ha⟩; exact ⟨hnz, r, List.mem_of_getElem? hr, ha⟩
    · rintro ⟨hnz, r, hr, ha⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      have hj2 : j < 2 := by rw [routers_len_2] at hj; exact hj
      exact ⟨hnz, j, Nat.zero_le _, hj2, _, List.getElem?_eq_getElem hj, ha⟩
  cases b <;> simp_all

theorem is_router_iff {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (addr : U128) :
    nd.Nd.is_router Mem s.nd addr = ok (q.nd.routers (ip6Of addr)).isSome := by
  rw [is_router_spec, inv.routers_eq]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Option.isSome_map, Option.isSome_iff_exists]
  constructor
  · rintro ⟨hnz, r, hr, haddr⟩
    have hex : ∃ r ∈ s.nd.routers.val, (r.address != 0#u128 && decide (ip6Of r.address = ip6Of addr)) = true :=
      ⟨r, hr, by simp [haddr, hnz]⟩
    cases hf : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = ip6Of addr)) with
    | some x => exact ⟨x, rfl⟩
    | none =>
      rw [List.find?_eq_none] at hf
      obtain ⟨r, hr, hp⟩ := hex
      exact absurd hp (hf r hr)
  · rintro ⟨r, hf⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
    have heq := ip6Of_inj hp.2
    exact ⟨heq ▸ hp.1, r, hmem, heq⟩

theorem dest_place_loop_spec (n : ArrayNd) (dst : U128) :
    ∀ (k : Nat) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ idx, nd.Nd.dest_place_loop n dst at' = ok idx ∧
        at'.val ≤ idx.val ∧ idx.val ≤ 8 ∧
        (idx.val < 8 → ∃ d, n.dests.val[idx.val]? = some d ∧ d.destination = dst) ∧
        (∀ j, at'.val ≤ j → j < idx.val → ∀ d, n.dests.val[j]? = some d → d.destination ≠ dst) := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    rw [nd.Nd.dest_place_loop.eq_1]
    have hnot : ¬ (at' < nd.DESTS6) := by simp [nd.DESTS6]; scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨nd.DESTS6, rfl, by simp [nd.DESTS6]; omega, by simp [nd.DESTS6],
      fun h => by simp [nd.DESTS6] at h, fun j h1 h2 => by simp [nd.DESTS6] at h2; omega⟩
  | succ k ih =>
    intro at' hk hle
    rw [nd.Nd.dest_place_loop.eq_1]
    have hlt : at' < nd.DESTS6 := by simp [nd.DESTS6]; scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat8 : at'.val < n.dests.val.length := by rw [dests_len_8]; omega
    obtain ⟨d, hd, hdv⟩ := LinkStationSend.ok_of_spec
      (Array.index_usize_spec n.dests at' (by simp [dests_len_8]; omega))
    rw [hd, Std.bind_ok]
    have hget : n.dests.val[at'.val]? = some d := by rw [List.getElem?_eq_getElem hat8, hdv]
    by_cases heq : d.destination = dst
    · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
      exact ⟨at', rfl, le_refl _, hle, fun _ => ⟨d, hget, heq⟩, fun j h1 h2 => by omega⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)]
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok]
      obtain ⟨idx, hidx, h1, h2, h3, h4⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      refine ⟨idx, hidx, by omega, h2, h3, fun j hj1 hj2 d' hd' => ?_⟩
      by_cases hj : j = at'.val
      · subst hj; rw [hget] at hd'; cases hd'; exact heq
      · exact h4 j (by scalar_tac) hj2 d' hd'

theorem dest_place_spec (n : ArrayNd) (dst : U128) :
    ∃ idx, nd.Nd.dest_place Mem n dst = ok idx ∧
      idx.val ≤ 8 ∧
      (idx.val < 8 → ∃ d, n.dests.val[idx.val]? = some d ∧ d.destination = dst) ∧
      (∀ j < idx.val, ∀ d, n.dests.val[j]? = some d → d.destination ≠ dst) := by
  unfold nd.Nd.dest_place
  obtain ⟨idx, hidx, -, hle, hlt, hne⟩ := dest_place_loop_spec n dst 8 0#usize (by decide) (by decide)
  exact ⟨idx, hidx, hle, hlt, fun j hj => hne j (Nat.zero_le _) hj⟩

/-- Updating slot `i` in a unique-keyed table (`cache`, `routers`, `dests`) updates `List.find?`
pointwise on `ip6Of (key x)`. -/
theorem find?_set_key {α : Type} (key : α → U128) (l : List α) (i : Nat) (v : α)
    (hi : i < l.length)
    (hnodup : ∀ a b, a < l.length → b < l.length → a ≠ b →
      ∀ x y, l[a]? = some x → l[b]? = some y → key x ≠ 0#u128 → key y ≠ 0#u128 → key x ≠ key y)
    (hother : key v ≠ 0#u128 → ∀ j < l.length, j ≠ i → ∀ x, l[j]? = some x → key x ≠ key v)
    (a : _root_.Link.Nd.Ip6) :
    (l.set i v).find? (fun x => key x != 0#u128 && decide (ip6Of (key x) = a)) =
      if key v ≠ 0#u128 ∧ ip6Of (key v) = a then some v
      else if key (l[i]'hi) ≠ 0#u128 ∧ ip6Of (key (l[i]'hi)) = a then none
      else l.find? (fun x => key x != 0#u128 && decide (ip6Of (key x) = a)) := by
  have hp_iff : ∀ x, ((key x != 0#u128 && decide (ip6Of (key x) = a)) = true) ↔
      (key x ≠ 0#u128 ∧ ip6Of (key x) = a) := fun x => by
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  have hplen : (l.set i v).length = l.length := List.length_set
  by_cases hv : key v ≠ 0#u128 ∧ ip6Of (key v) = a
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)]
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨(hp_iff v).mpr hv, i, by rw [hplen]; exact hi, by simp, fun j hj => ?_⟩
    have hjl : j < l.length := by omega
    rw [List.getElem_set_ne (by omega : i ≠ j), Bool.not_eq_true', Bool.eq_false_iff]
    intro htrue
    obtain ⟨_, heq⟩ := (hp_iff _).mp htrue
    have hne := hother hv.1 j hjl (by omega) _ (List.getElem?_eq_getElem hjl)
    exact hne (ip6Of_inj (heq.trans hv.2.symm))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]
    by_cases hold : key (l[i]'hi) ≠ 0#u128 ∧ ip6Of (key (l[i]'hi)) = a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hold)]
      rw [List.find?_eq_none]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have hjl : j < l.length := by rwa [hplen] at hj
      intro htrue
      by_cases hij : j = i
      · subst hij
        rw [List.getElem_set_self] at htrue
        exact hv ((hp_iff v).mp htrue)
      · rw [List.getElem_set_ne (Ne.symm hij)] at htrue
        obtain ⟨hnz, heq⟩ := (hp_iff _).mp htrue
        have hkeq := ip6Of_inj (heq.trans hold.2.symm)
        exact hnodup j i hjl hi hij _ _ (List.getElem?_eq_getElem hjl) (List.getElem?_eq_getElem hi) hnz hold.1 hkeq
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hold)]
      cases hf : l.find? (fun x => key x != 0#u128 && decide (ip6Of (key x) = a)) with
      | none =>
        rw [List.find?_eq_none] at hf ⊢
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hjl : j < l.length := by rwa [hplen] at hj
        by_cases hij : j = i
        · subst hij
          rw [List.getElem_set_self]
          exact fun htrue => hv ((hp_iff v).mp htrue)
        · rw [List.getElem_set_ne (Ne.symm hij)]
          exact hf _ (List.getElem_mem hjl)
      | some w =>
        rw [List.find?_eq_some_iff_getElem] at hf ⊢
        obtain ⟨hpw, k, hk, rfl, hmin⟩ := hf
        have hki : k ≠ i := by intro h; subst h; exact hold ((hp_iff _).mp hpw)
        refine ⟨hpw, k, by rw [hplen]; exact hk, by rw [List.getElem_set_ne (Ne.symm hki)], fun j hj => ?_⟩
        have hjl : j < l.length := by omega
        by_cases hij : j = i
        · subst hij
          rw [List.getElem_set_self, Bool.not_eq_true', Bool.eq_false_iff]
          exact fun htrue => hv ((hp_iff v).mp htrue)
        · rw [List.getElem_set_ne (Ne.symm hij)]
          exact hmin j hj

theorem set_dest_pure (n : ArrayNd) (dst hop : U128) (hnext : n.dest_next.val < 8)
    (hdst_nz : dst ≠ 0#u128)
    (hnodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ d1 d2, n.dests.val[i]? = some d1 → n.dests.val[j]? = some d2 →
        d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination) :
    ∃ (n' : ArrayNd) (at2 : Usize), nd.Nd.set_dest Mem n dst hop = ok n' ∧
      at2.val < 8 ∧
      n' = { n with dests := n'.dests, dest_next := n'.dest_next } ∧
      n'.dest_next.val < 8 ∧
      n'.dests.val = n.dests.val.set at2.val { destination := dst, hop := hop } ∧
      (∀ j < 8, j ≠ at2.val → ∀ d, n.dests.val[j]? = some d → d.destination ≠ dst) ∧
      ((∃ d, n.dests.val[at2.val]? = some d ∧ (d.destination = dst ∨ d.destination = 0#u128)) ∨
        (∃ d, n.dests.val[at2.val]? = some d ∧ d.destination ≠ 0#u128 ∧ d.destination ≠ dst)) := by
  unfold nd.Nd.set_dest
  rw [ite_eq_right_of_eq_false _ _ (eq_false hdst_nz)]
  obtain ⟨at0, hat0, hat0_le, hat0_lt, hat0_ne⟩ := dest_place_spec n dst
  rw [hat0, Std.bind_ok]
  have hd8 : (nd.DESTS6 : Usize) = 8#usize := by simp [nd.DESTS6]
  by_cases hfound : at0 = nd.DESTS6
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hfound)]
    have hat0_8 : at0.val = 8 := by rw [hfound, hd8]; rfl
    obtain ⟨at1, hat1, hat1_le, hat1_lt, hat1_ne⟩ := dest_place_spec n 0#u128
    rw [hat1, Std.bind_ok]
    by_cases hemp : at1 = nd.DESTS6
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hemp)]
      have hat1_8 : at1.val = 8 := by rw [hemp, hd8]; rfl
      obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := n.dest_next) (y := 1#usize) (by scalar_tac))
      obtain ⟨i2, hi2, hi2v⟩ := LinkStationSend.ok_of_spec
        (Usize.rem_spec (x := i1) (y := nd.DESTS6) (by rw [hd8]; decide))
      obtain ⟨arr', harr', harr'v⟩ := LinkStationSend.ok_of_spec
        (Array.update_spec n.dests n.dest_next { destination := dst, hop := hop } (by simp [dests_len_8]; omega))
      refine ⟨{ n with dests := arr', dest_next := i2 }, n.dest_next, ?_, hnext, rfl, ?_, ?_, ?_, ?_⟩
      · simp [hi1, hi2, harr']
      · dsimp only
        have hmod : i2.val = i1.val % 8 := by simpa [nd.DESTS6] using hi2v
        omega
      · rw [harr'v, array_set_val]
      · intro j hj _ d hd; exact hat0_ne j (by omega) d hd
      · right
        have hlt : n.dest_next.val < n.dests.val.length := by rw [dests_len_8]; omega
        let d := n.dests.val[n.dest_next.val]'hlt
        have hget : n.dests.val[n.dest_next.val]? = some d := List.getElem?_eq_getElem hlt
        exact ⟨d, hget, hat1_ne n.dest_next.val (by omega) d hget, hat0_ne n.dest_next.val (by omega) d hget⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hemp)]
      have hat1_lt8 : at1.val < 8 := by
        have : at1.val ≠ 8 := fun e => hemp (UScalar.eq_of_val_eq (by rw [hd8]; exact e))
        omega
      obtain ⟨arr', harr', harr'v⟩ := LinkStationSend.ok_of_spec
        (Array.update_spec n.dests at1 { destination := dst, hop := hop } (by simp [dests_len_8]; omega))
      refine ⟨{ n with dests := arr' }, at1, ?_, hat1_lt8, rfl, hnext, by rw [harr'v, array_set_val], ?_, ?_⟩
      · simp [harr']
      · intro j hj _ d hd; exact hat0_ne j (by omega) d hd
      · left; obtain ⟨d, hd, hdz⟩ := hat1_lt hat1_lt8; exact ⟨d, hd, Or.inr hdz⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hfound)]
    have hat0_lt8 : at0.val < 8 := by
      have : at0.val ≠ 8 := fun e => hfound (UScalar.eq_of_val_eq (by rw [hd8]; exact e))
      omega
    obtain ⟨arr', harr', harr'v⟩ := LinkStationSend.ok_of_spec
      (Array.update_spec n.dests at0 { destination := dst, hop := hop } (by simp [dests_len_8]; omega))
    obtain ⟨d0, hd0, hd0_eq⟩ := hat0_lt hat0_lt8
    refine ⟨{ n with dests := arr' }, at0, ?_, hat0_lt8, rfl, hnext, by rw [harr'v, array_set_val], ?_, ?_⟩
    · simp [hfound, harr']
    · intro j hj hjne d hd heq
      exact hnodup j at0.val hj hat0_lt8 hjne d d0 hd hd0 (heq ▸ hdst_nz) (hd0_eq ▸ hdst_nz) (heq.trans hd0_eq.symm)
    · exact Or.inl ⟨d0, hd0, Or.inl hd0_eq⟩

theorem set_dest_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (dst hop : U128)
    (hdst_nz : dst ≠ 0#u128) (hdst_nm : dst.val / 2 ^ 120 ≠ 0xff)
    (hhop_nz : hop ≠ 0#u128) (hhop_nm : hop.val / 2 ^ 120 ≠ 0xff) :
    ∃ nd' es q1,
      nd.Nd.set_dest Mem s.nd dst hop = ok nd' ∧
      nd' = { s.nd with dests := nd'.dests, dest_next := nd'.dest_next } ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q1 ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      q1 = { q with nd := { q.nd with dest := q1.nd.dest } } ∧
      StateInv c { s with nd := nd' }
        { q1 with nd := { q1.nd with dest := q1.nd.dest.sent (ip6Of dst) (ip6Of hop) } } := by
  obtain ⟨nd', at2, hset, hat2, hnd'_eq, hnext', hdests', hother, hcase⟩ :=
    set_dest_pure s.nd dst hop inv.dest_next_lt hdst_nz inv.dests_nodup
  have hlen8 : s.nd.dests.val.length = 8 := dests_len_8 s.nd
  have hat2_len : at2.val < s.nd.dests.val.length := by rw [hlen8]; exact hat2
  have hnodup' : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ d1 d2, nd'.dests.val[i]? = some d1 → nd'.dests.val[j]? = some d2 →
        d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination := by
    intro i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
    rw [hdests'] at hd1 hd2
    by_cases hi2 : i = at2.val
    · subst hi2
      rw [List.getElem?_set_self hat2_len] at hd1; cases hd1
      rw [List.getElem?_set_ne hij] at hd2
      exact Ne.symm (hother j hj (Ne.symm hij) d2 hd2)
    · rw [List.getElem?_set_ne (Ne.symm hi2)] at hd1
      by_cases hj2 : j = at2.val
      · subst hj2
        rw [List.getElem?_set_self hat2_len] at hd2; cases hd2
        exact hother i hi hi2 d1 hd1
      · rw [List.getElem?_set_ne (Ne.symm hj2)] at hd2
        exact inv.dests_nodup i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
  have hnonmcast' : ∀ d ∈ nd'.dests.val, d.destination ≠ 0#u128 →
      d.destination.val / 2 ^ 120 ≠ 0xff ∧ d.hop ≠ 0#u128 ∧ d.hop.val / 2 ^ 120 ≠ 0xff := by
    intro d hd hnz
    rw [hdests'] at hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    have hj8 : j < s.nd.dests.val.length := by simpa using hj
    by_cases hja : j = at2.val
    · subst hja; rw [List.getElem_set_self]; exact ⟨hdst_nm, hhop_nz, hhop_nm⟩
    · rw [List.getElem_set_ne (Ne.symm hja)]
      exact inv.dests_nonmcast _ (List.getElem_mem hj8) (by simpa [List.getElem_set_ne (Ne.symm hja)] using hnz)
  have hfind := fun a => find?_set_key nd.Dest6.destination s.nd.dests.val at2.val
    { destination := dst, hop := hop } hat2_len
    (fun i j hi hj hij x y hx hy h1 h2 => inv.dests_nodup i j (by omega) (by omega) hij x y hx hy h1 h2)
    (fun _ j hj hij x hx => hother j (by omega) hij x hx) a
  have hfields_eq : ∀ q' : _root_.Link.Calls.State,
      q' = { q with nd := { q.nd with dest := q'.nd.dest } } →
      (∀ a, q'.nd.dest a =
        (nd'.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map
          (fun d => ip6Of d.hop)) →
      StateInv c { s with nd := nd' } q' := by
    intro q' hq' hdeq
    have hnd_f : nd'.own = s.nd.own ∧ nd'.own_len = s.nd.own_len ∧ nd'.cache = s.nd.cache ∧
        nd'.routers = s.nd.routers ∧ nd'.base_reachable_ms = s.nd.base_reachable_ms ∧
        nd'.reachable_ms = s.nd.reachable_ms ∧ nd'.retrans_ms = s.nd.retrans_ms ∧
        nd'.cur_hop_limit = s.nd.cur_hop_limit ∧ nd'.link_mtu = s.nd.link_mtu ∧
        nd'.dad_transmits = s.nd.dad_transmits ∧ nd'.loopback = s.nd.loopback ∧
        nd'.solicitations = s.nd.solicitations ∧ nd'.solicit_at = s.nd.solicit_at ∧
        nd'.enabled = s.nd.enabled ∧ nd'.enabled_at = s.nd.enabled_at ∧
        nd'.rs_delay = s.nd.rs_delay ∧ nd'.last_rs = s.nd.last_rs ∧
        nd'.ns_unheld = s.nd.ns_unheld := by
      rw [hnd'_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hq']
    exact
      { inv with
        transmits_eq := by rw [hnd_f.2.2.2.2.2.2.2.2.2.1]; exact inv.transmits_eq
        dad_one := by rw [hnd_f.2.2.2.2.2.2.2.2.2.1]; exact inv.dad_one
        loopback_s := by rw [hnd_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.loopback_s
        owed_nd_rel := by
          obtain ⟨dr, lv, hp, hd, hl⟩ := inv.owed_nd_rel
          exact ⟨dr, lv, hp, hd, hl.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h⟩
        own_len_le := by rw [hnd_f.2.1]; exact inv.own_len_le
        own_nonzero := by rw [hnd_f.1, hnd_f.2.1]; exact inv.own_nonzero
        own_nodup := by rw [hnd_f.1, hnd_f.2.1]; exact inv.own_nodup
        own_eq := by rw [hnd_f.1, hnd_f.2.1]; exact inv.own_eq
        dups_mem := by rw [hnd_f.1, hnd_f.2.1]; exact inv.dups_mem
        own_dad_inv := by rw [hnd_f.1, hnd_f.2.1, hnd_f.2.2.2.2.2.2.1]; exact inv.own_dad_inv
        own_refused_inv := by (try rw [hnd_f.1]); (try rw [hnd_f.2.1]); (try rw [hnd_f.2.2.2.2.2.2.1]); exact inv.own_refused_inv
        active_count_lt := by rw [hnd_f.2.2.1]; exact inv.active_count_lt
        cache_nodup := by rw [hnd_f.2.2.1]; exact inv.cache_nodup
        cache_nonmcast := by rw [hnd_f.2.2.1]; exact inv.cache_nonmcast
        cache_eq := by rw [hnd_f.2.2.1]; exact inv.cache_eq
        cache_fields := by
          intro nb hnb hnz
          rw [hnd_f.2.2.1] at hnb
          have hcf := inv.cache_fields nb hnb hnz
          simpa [cacheDeadline, hnd_f.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.1] using hcf
        cache_failed := by rw [hnd_f.2.2.1]; exact inv.cache_failed
        nd_cooldown := by rw [hnd_f.2.2.1]; exact inv.nd_cooldown
        owedNs_perm := by rw [hnd_f.2.2.1]; exact inv.owedNs_perm
        nsTimes_bound := by rw [hnd_f.2.2.1, hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact inv.nsTimes_bound
        ns_unheld_le := by rw [hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact inv.ns_unheld_le
        cache_spaced_le_since := by rw [hnd_f.2.2.1]; exact inv.cache_spaced_le_since
        routers_nodup := by rw [hnd_f.2.2.2.1]; exact inv.routers_nodup
        routers_eq := by rw [hnd_f.2.2.2.1]; exact inv.routers_eq
        routers_fields := by rw [hnd_f.2.2.2.1]; exact inv.routers_fields
        dests_nodup := hnodup'
        dests_nonmcast := hnonmcast'
        dest_next_lt := hnext'
        dests_eq := hdeq
        vars_eq := by
          rw [hnd_f.2.2.2.2.1, hnd_f.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.1,
              hnd_f.2.2.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.2.2.1]
          exact inv.vars_eq
        mtu_bounds := by rw [hnd_f.2.2.2.2.2.2.2.2.1]; exact inv.mtu_bounds
        retrans_bounds := by rw [hnd_f.2.2.2.2.2.2.1]; exact inv.retrans_bounds
        reachable_bounds := by rw [hnd_f.2.2.2.2.1, hnd_f.2.2.2.2.2.1]; exact inv.reachable_bounds
        enabled_eq := by rw [hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.enabled_eq
        enabled_inv := by rw [hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.enabled_inv
        rs_len := by rw [hnd_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_len
        rs_last := by rw [hnd_f.2.2.2.2.2.2.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_last
        rs_solicit_at := by rw [hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_solicit_at
        due_bound := by
          obtain ⟨h1, h2, h3, h4⟩ := inv.due_bound
          refine ⟨by rw [hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h1,
                  by rw [hnd_f.1, hnd_f.2.1]; exact h2,
                  by rw [hnd_f.2.2.1, hnd_f.2.2.2.2.2.2.1]; exact h3,
                  by rw [hnd_f.2.2.2.1]; exact h4⟩ }
  rcases hcase with ⟨d, hd, hcase1⟩ | ⟨d, hd, hdnz, hdne⟩
  · -- No eviction: 0 steps
    refine ⟨nd', [], q, hset, hnd'_eq, .nil rfl, by simp, rfl, ?_⟩
    apply hfields_eq _ rfl
    intro a
    simp only [_root_.Link.Nd.Host.DestinationCache.sent, hdests', hfind a]
    have hd_el : s.nd.dests.val[at2.val]'hat2_len = d := by
      have h := List.getElem?_eq_getElem hat2_len; rw [hd] at h; exact Option.some.inj h.symm
    rw [hd_el]
    by_cases ha : a = ip6Of dst
    · subst ha; simp [hdst_nz]
    · have hne' : ip6Of dst ≠ a := fun e => ha e.symm
      simp only [ha, ↓reduceIte, hne', and_false]
      rcases hcase1 with heq | hz
      · simp [heq, hne', inv.dests_eq]
      · simp [hz, inv.dests_eq]
  · -- Evicting `d.destination ≠ 0` via `.collectDest (ip6Of d.destination)`
    let q1 : _root_.Link.Calls.State :=
      { q with nd := { q.nd with dest := q.nd.dest.collect (ip6Of d.destination) } }
    have hstep : _root_.Link.Calls.Step c q (.collectDest (ip6Of d.destination)) q1 := rfl
    refine ⟨nd', [.collectDest (ip6Of d.destination)], q1, hset, hnd'_eq,
      runs_single_step hstep,
      fun e he => by simp at he; subst he; exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩,
      rfl, ?_⟩
    apply hfields_eq _ rfl
    intro a
    simp only [q1, _root_.Link.Nd.Host.DestinationCache.sent, _root_.Link.Nd.Host.DestinationCache.collect,
      hdests', hfind a]
    have hd_el : s.nd.dests.val[at2.val]'hat2_len = d := by
      have h := List.getElem?_eq_getElem hat2_len; rw [hd] at h; exact Option.some.inj h.symm
    rw [hd_el]
    by_cases ha : a = ip6Of dst
    · subst ha; simp [hdst_nz]
    · have hne' : ip6Of dst ≠ a := fun e => ha e.symm
      simp only [ha, ↓reduceIte, hne', and_false]
      by_cases had : a = ip6Of d.destination
      · subst had; simp [hdnz]
      · have hned : ip6Of d.destination ≠ a := fun e => had e.symm
        simp [had, hned, inv.dests_eq]

theorem drop_router_loop_spec (router : U128) :
    ∀ (k : Nat) (n : ArrayNd) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ n', nd.Nd.drop_router_loop n router at' = ok n' ∧
        n' = { n with dests := n'.dests } ∧
        (∀ j < 8, n'.dests.val[j]? =
          if at'.val ≤ j then (n.dests.val[j]?).map (fun d => if d.hop = router then nd.NO_DEST6 else d)
          else n.dests.val[j]?) := by
  intro k
  induction k with
  | zero =>
    intro n at' hk hle
    rw [nd.Nd.drop_router_loop.eq_1]
    have hnot : ¬ (at' < nd.DESTS6) := by simp [nd.DESTS6]; scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨n, rfl, rfl, fun j hj => by
      have hge : ¬ (at'.val ≤ j) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]⟩
  | succ k ih =>
    intro n at' hk hle
    rw [nd.Nd.drop_router_loop.eq_1]
    have hlt : at' < nd.DESTS6 := by simp [nd.DESTS6]; scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat8 : at'.val < n.dests.val.length := by rw [dests_len_8]; omega
    obtain ⟨d, hd, hdv⟩ := LinkStationSend.ok_of_spec
      (Array.index_usize_spec n.dests at' (by simp [dests_len_8]; omega))
    rw [hd, Std.bind_ok]
    have hget : n.dests.val[at'.val]? = some d := by rw [List.getElem?_eq_getElem hat8, hdv]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hat1e : at1.val = at'.val + 1 := by scalar_tac
    by_cases hhop : d.hop = router
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hhop)]
      obtain ⟨arr1, harr1, harr1v⟩ := LinkStationSend.ok_of_spec
        (Array.update_spec n.dests at' nd.NO_DEST6 (by simp [dests_len_8]; omega))
      rw [harr1, Std.bind_ok, hat1, Std.bind_ok]
      let n1 : ArrayNd := { n with dests := arr1 }
      have hn1_val : n1.dests.val = n.dests.val.set at'.val nd.NO_DEST6 := by
        change arr1.val = _; rw [harr1v, array_set_val]
      obtain ⟨n', hn', hn'_eq, hgets⟩ := ih n1 at1 (by omega) (by omega)
      refine ⟨n', hn', ?_, fun j hj => ?_⟩
      · rw [hn'_eq]
      · rw [hgets j hj]
        by_cases hjeq : j = at'.val
        · subst hjeq
          have hnot1 : ¬ (at1.val ≤ at'.val) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_left_of_eq_true _ _ (eq_true (le_refl _)),
              hn1_val, List.getElem?_set_self hat8, hget]
          simp [hhop]
        · have hne : at'.val ≠ j := Ne.symm hjeq
          have harr_j : n1.dests.val[j]? = n.dests.val[j]? := by
            rw [hn1_val, List.getElem?_set_ne hne]
          by_cases hjgt : at'.val ≤ j
          · have hjgt1 : at1.val ≤ j := by omega
            rw [ite_eq_left_of_eq_true _ _ (eq_true hjgt1), ite_eq_left_of_eq_true _ _ (eq_true hjgt), harr_j]
          · have hnot1 : ¬ (at1.val ≤ j) := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_right_of_eq_false _ _ (eq_false hjgt), harr_j]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hhop), hat1, Std.bind_ok]
      obtain ⟨n', hn', hn'_eq, hgets⟩ := ih n at1 (by omega) (by omega)
      refine ⟨n', hn', hn'_eq, fun j hj => ?_⟩
      rw [hgets j hj]
      by_cases hjeq : j = at'.val
      · subst hjeq
        have hnot1 : ¬ (at1.val ≤ at'.val) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_left_of_eq_true _ _ (eq_true (le_refl _)), hget]
        simp [hhop]
      · by_cases hjgt : at'.val ≤ j
        · have hjgt1 : at1.val ≤ j := by omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hjgt1), ite_eq_left_of_eq_true _ _ (eq_true hjgt)]
        · have hnot1 : ¬ (at1.val ≤ j) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_right_of_eq_false _ _ (eq_false hjgt)]

theorem drop_router_spec (n : ArrayNd) (router : U128) :
    ∃ n', nd.Nd.drop_router Mem n router = ok n' ∧
      n' = { n with dests := n'.dests } ∧
      (router = 0#u128 → n' = n) ∧
      (router ≠ 0#u128 →
        n'.dests.val = n.dests.val.map (fun d => if d.hop = router then nd.NO_DEST6 else d)) := by
  unfold nd.Nd.drop_router
  by_cases hz : router = 0#u128
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
    exact ⟨n, rfl, rfl, fun _ => rfl, fun h => absurd hz h⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
    obtain ⟨n', hn', hn'_eq, hgets⟩ := drop_router_loop_spec router 8 n 0#usize (by decide) (by decide)
    refine ⟨n', hn', hn'_eq, fun h => absurd h hz, fun _ => ?_⟩
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 8
    · have h1 := hgets j hj
      have hz0 : (0#usize).val ≤ j := Nat.zero_le _
      rw [ite_eq_left_of_eq_true _ _ (eq_true hz0)] at h1
      rw [h1, List.getElem?_map]
    · rw [List.getElem?_eq_none (by rw [dests_len_8]; omega),
          List.getElem?_eq_none (by rw [List.length_map, dests_len_8]; omega)]

theorem dests_find?_drop_router (dests : List nd.Dest6) (router : U128) (hrouter_nz : router ≠ 0#u128)
    (hnodup : ∀ i j, i < dests.length → j < dests.length → i ≠ j →
      ∀ d1 d2, dests[i]? = some d1 → dests[j]? = some d2 →
        d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination)
    (a : _root_.Link.Nd.Ip6) :
    ((dests.map (fun d => if d.hop = router then nd.NO_DEST6 else d)).find?
        (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map (fun d => ip6Of d.hop) =
      _root_.Link.Nd.Host.DestinationCache.dropRouter
        (fun x => (dests.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = x))).map
          (fun d => ip6Of d.hop))
        (ip6Of router) a := by
  have hnodest : nd.NO_DEST6.destination = 0#u128 := by simp [nd.NO_DEST6]
  unfold _root_.Link.Nd.Host.DestinationCache.dropRouter
  induction dests with
  | nil => simp
  | cons d ds ih =>
    have hnodup_ds : ∀ i j, i < ds.length → j < ds.length → i ≠ j →
        ∀ d1 d2, ds[i]? = some d1 → ds[j]? = some d2 →
          d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination :=
      fun i j hi hj hij d1 d2 h1 h2 =>
        hnodup (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega) d1 d2 h1 h2
    simp only [List.map_cons, List.find?_cons]
    by_cases hmatch : (d.destination != 0#u128 && decide (ip6Of d.destination = a)) = true
    · by_cases hhr : d.hop = router
      · have hnone : (ds.map (fun d => if d.hop = router then nd.NO_DEST6 else d)).find?
            (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a)) = none := by
          rw [List.find?_eq_none]
          intro x hx
          obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hx
          by_cases h' : d'.hop = router
          · simp [h', hnodest]
          · simp only [h', ↓reduceIte, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
            intro hnz' heq'
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hmatch
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd'
            exact hnodup 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (by omega)
              d _ rfl (List.getElem?_eq_getElem hj) hmatch.1 hnz' (ip6Of_inj (hmatch.2.trans heq'.symm))
        simp [hhr, hnodest, hmatch, hnone]
      · have hne : ip6Of d.hop ≠ ip6Of router := fun e => hhr (ip6Of_inj e)
        simp [hhr, hmatch, hne]
    · have hmatch_f : (d.destination != 0#u128 && decide (ip6Of d.destination = a)) = false :=
        Bool.eq_false_iff.mpr hmatch
      by_cases hhr : d.hop = router
      · simp only [hhr, ↓reduceIte, hnodest, bne_self_eq_false, Bool.false_and, hmatch_f]
        exact ih hnodup_ds
      · simp only [hhr, ↓reduceIte, hmatch_f]
        exact ih hnodup_ds

/-! ## Part 2: Owed and owed-up queue helpers -/

theorem schedule_spec (s : ArrayLink) (at' : U64) :
    fictionet_layer_link.Link.schedule Mem s at' =
      ok { s with due := if at' < s.due then at' else s.due } := by
  unfold fictionet_layer_link.Link.schedule
  split <;> rfl

theorem schedule_due_val (s : ArrayLink) (at' : U64) :
    (if at' < s.due then at' else s.due).val = min at'.val s.due.val := by
  split <;> rename_i h
  · have : at'.val < s.due.val := by scalar_tac
    omega
  · have : ¬ (at'.val < s.due.val) := fun hc => h (by scalar_tac)
    omega

export LinkLayerState (owe_up_spec)

theorem owe_up_any_spec (s : ArrayLink) (item : OwedUp)
    (hs : s.owed_up_start.val < 16) (hlen : s.owed_up_len.val ≤ 16) :
    ∃ b s', fictionet_layer_link.Link.owe_up Mem s item = ok (b, s') ∧
      s'.owed_up_start = s.owed_up_start ∧
      s'.owed_up_len.val ≤ 16 ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      s' = { s with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } ∧
      (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 16).map readOwedUp =
        _root_.Link.Calls.pushOwedUp (some 16)
          ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 16).map readOwedUp)
          [readOwedUp item] := by
  by_cases hlt : s.owed_up_len.val < 16
  · obtain ⟨s', howe, hst, hlen', heq, hring⟩ := owe_up_spec s item hs hlt
    refine ⟨true, s', howe, hst, by omega, by omega, heq, ?_⟩
    rw [hring, List.map_append, List.map_singleton]
    have hrl : ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 16).map readOwedUp).length =
        s.owed_up_len.val := by simp [ringElems]
    simp [_root_.Link.Calls.pushOwedUp, hrl, Nat.not_le.mpr hlt]
  · have h16 : (OWED_UP : Usize).val = 16 := by simp [OWED_UP]
    have hnot : ¬ (s.owed_up_len < OWED_UP) := fun h => hlt (by scalar_tac)
    have heq16 : s.owed_up_len.val = 16 := by omega
    refine ⟨false, s, ?_, rfl, hlen, le_refl _, rfl, ?_⟩
    · unfold fictionet_layer_link.Link.owe_up
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    · have hrl : ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 16).map readOwedUp).length = 16 := by
        simp [ringElems, heq16]
      simp [_root_.Link.Calls.pushOwedUp, hrl]

theorem owedArps_append (l1 l2 : List Owed) : owedArps (l1 ++ l2) = owedArps l1 ++ owedArps l2 :=
  List.filterMap_append

theorem owedNds_append (l1 l2 : List Owed) : owedNds (l1 ++ l2) = owedNds l1 ++ owedNds l2 :=
  List.filterMap_append

theorem unresolvedCount_append (l1 l2 : List Owed) :
    unresolvedCount (l1 ++ l2) = unresolvedCount l1 + unresolvedCount l2 :=
  List.countP_append

theorem unresolvedCount_filter_le (l : List Owed) (p : Owed → Bool) :
    unresolvedCount (l.filter p) ≤ unresolvedCount l := by
  induction l with
  | nil => simp [unresolvedCount]
  | cons x xs ih =>
    unfold unresolvedCount at ih ⊢
    simp only [List.filter_cons]
    by_cases hp : p x = true
    · simp only [hp, ↓reduceIte, List.countP_cons]; omega
    · simp only [hp, ↓reduceIte, List.countP_cons]
      cases x with
      | Arp _ => simpa using ih
      | Nd out => cases out.target_link <;> simp <;> omega

theorem owedArps_filter_nd_only (l : List Owed) (p : ndwire.NdOut → Bool) :
    owedArps (l.filter fun | .Arp _ => true | .Nd out => p out) = owedArps l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | Arp a =>
      simp only [List.filter_cons, ↓reduceIte, owedArps, List.filterMap_cons]
      exact congrArg (List.cons a) ih
    | Nd out =>
      simp only [List.filter_cons]
      by_cases h : p out = true
      · simp only [h, ↓reduceIte, owedArps, List.filterMap_cons]; exact ih
      · simp only [h, ↓reduceIte, owedArps, List.filterMap_cons]; exact ih

theorem owedNds_filter_nd_only (l : List Owed) (p : ndwire.NdOut → Bool) :
    owedNds (l.filter fun | .Arp _ => true | .Nd out => p out) = (owedNds l).filter p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | Arp a =>
      simp only [List.filter_cons, ↓reduceIte, owedNds, List.filterMap_cons]
      exact ih
    | Nd out =>
      simp only [List.filter_cons, owedNds, List.filterMap_cons]
      by_cases h : p out = true
      · simp only [h, ↓reduceIte, List.filterMap_cons]; exact congrArg (List.cons out) ih
      · simp only [h, ↓reduceIte]; exact ih

theorem drop_owed_na_loop_spec (addr : U128) :
    ∀ (m : Nat) (s : ArrayLink) (k : Usize),
      s.owed_start.val < 8 → s.owed_len.val ≤ 8 → k.val ≤ s.owed_len.val →
      s.owed_len.val - k.val = m →
      let keep : Owed → Bool := fun
        | .Arp _ => true
        | .Nd out => match out.header with
            | .NeighborAdvertisement _ _ _ target => target != addr
            | _ => true
      ∃ s' : ArrayLink,
        discovery.Link.drop_owed_na_loop Mem s addr 8#usize k =
          ok (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
            s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
            s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
            s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
        ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++
          ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val).filter keep := by
  intro m
  induction m with
  | zero =>
    intro s k hs hlen hk hm keep
    rw [discovery.Link.drop_owed_na_loop.eq_1]
    have hnot : ¬ (k < s.owed_len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
    have hdrop : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val = [] :=
      List.drop_eq_nil_of_le (by omega)
    have htake : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val =
        ringElems s.owed.val s.owed_start.val s.owed_len.val 8 :=
      List.take_of_length_le (by omega)
    exact ⟨s, rfl, rfl, hs, le_refl _, by rw [hdrop, htake]; simp⟩
  | succ m ih =>
    intro s k hs hlen hk hm keep
    rw [discovery.Link.drop_owed_na_loop.eq_1]
    have hlt : k < s.owed_len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have h8v : (8#usize).val = 8 := rfl
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize hs (by omega) (by decide)
    rw [h8v] at hidxv
    rw [hidx, Std.bind_ok, mem_owed_ref, Std.bind_ok]
    have hidx8 : idx.val < 8 := by rw [hidxv]; omega
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; omega))
    rw [hitem, Std.bind_ok]
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
    have hitem_eq : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
      simp only [ringElems, List.getElem_map, List.getElem_range]
      have hlt_o : idx.val < s.owed.val.length := by rw [owed_len_8]; omega
      rw [← hidxv, LinkStationSend.getD_eq _ _ _ hlt_o]
      simpa [Array.val_to_slice] using hitemv.symm
    have hdrop_cons : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val =
        item :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), hitem_eq]
    have hdrop_match :
        (match item with
          | Owed.Arp _ => ok false
          | Owed.Nd out => match out.header with
              | .RouterSolicitation => ok false
              | .RouterAdvertisement _ _ _ _ _ _ => ok false
              | .NeighborSolicitation _ => ok false
              | .NeighborAdvertisement _ _ _ target => ok (decide (target = addr))
              | .Redirect _ _ => ok false) = ok (!keep item) := by
      cases item with
      | Arp a => rfl
      | Nd out =>
        cases hhdr : out.header with
        | NeighborAdvertisement _ _ _ target =>
          by_cases h : target = addr <;> simp [keep, hhdr, h]
        | RouterSolicitation | RouterAdvertisement _ _ _ _ _ _ | NeighborSolicitation _ | Redirect _ _ =>
          simp [keep, hhdr]
    have h1v : (1#usize).val = 1 := rfl
    by_cases hkeep : keep item = true
    · obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
      obtain ⟨s', hs', hs'_eq, hs'_st, hs'_le, hs'_ring⟩ := ih s k1 hs hlen (by omega) (by omega)
      refine ⟨s', ?_, hs'_eq, hs'_st, hs'_le, ?_⟩
      · refine Eq.trans (congrArg (· >>= _) hdrop_match) ?_
        simp [hkeep, hk1, hs']
      · rw [hs'_ring, hk1e, List.take_succ_eq_append_getElem (by omega), hitem_eq, hdrop_cons, List.filter_cons, hkeep]
        simp [keep, List.append_assoc]
    · have hkeep_f : keep item = false := Bool.eq_false_iff.mpr hkeep
      obtain ⟨item', s1, hpop, hs1_st, hs1_len, hs1_eq, hsplit, hs1_ring⟩ :=
        pop_owed_spec s k hs hlen (by omega)
      obtain ⟨s', hs', hs'_eq, hs'_st, hs'_le, hs'_ring⟩ :=
        ih s1 k hs1_st (by omega) (by omega) (by omega)
      refine ⟨s', ?_, ?_, hs'_st, by omega, ?_⟩
      · refine Eq.trans (congrArg (· >>= _) hdrop_match) ?_
        simp [hkeep_f, hpop, hs']
      · rw [hs'_eq, hs1_eq]
      · rw [hs'_ring, hs1_ring]
        have htl : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val).length = k.val := by
          rw [List.length_take, hrl]; omega
        rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self,
            List.drop_append, htl, Nat.sub_self, List.drop_zero,
            List.drop_eq_nil_of_le (by omega), List.nil_append,
            hdrop_cons, List.filter_cons, hkeep_f]
        rfl

theorem drop_owed_na_spec (s : ArrayLink) (addr : U128)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) :
    let keep : Owed → Bool := fun
      | .Arp _ => true
      | .Nd out => match out.header with
          | .NeighborAdvertisement _ _ _ target => target != addr
          | _ => true
    ∃ s', discovery.Link.drop_owed_na Mem s addr = ok s' ∧
      s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
      s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
      ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
        (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).filter keep := by
  intro keep
  unfold discovery.Link.drop_owed_na
  simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok]
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  rw [hlen8]
  obtain ⟨s', hs', hs'_eq, hs'_st, hs'_le, hs'_ring⟩ :=
    drop_owed_na_loop_spec addr s.owed_len.val s 0#usize hs hlen (Nat.zero_le _) (by simp)
  rw [hs', Std.bind_ok]
  exact ⟨s', rfl, hs'_eq, hs'_st, hs'_le, by simpa using hs'_ring⟩

theorem drop_owed_na_to_loop_spec (dst : U128) :
    ∀ (m : Nat) (s : ArrayLink) (k : Usize),
      s.owed_start.val < 8 → s.owed_len.val ≤ 8 → k.val ≤ s.owed_len.val →
      s.owed_len.val - k.val = m →
      let keep : Owed → Bool := fun
        | .Arp _ => true
        | .Nd out => !((out.destination == dst) && (out.destination != nd.ALL_NODES))
      ∃ s' : ArrayLink,
        discovery.Link.drop_owed_na_to_loop Mem s dst 8#usize k =
          ok (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
            s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
            s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
            s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
        ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++
          ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val).filter keep := by
  intro m
  induction m with
  | zero =>
    intro s k hs hlen hk hm keep
    rw [discovery.Link.drop_owed_na_to_loop.eq_1]
    have hnot : ¬ (k < s.owed_len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
    have hdrop : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val = [] :=
      List.drop_eq_nil_of_le (by omega)
    have htake : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val =
        ringElems s.owed.val s.owed_start.val s.owed_len.val 8 :=
      List.take_of_length_le (by omega)
    exact ⟨s, rfl, rfl, hs, le_refl _, by rw [hdrop, htake]; simp⟩
  | succ m ih =>
    intro s k hs hlen hk hm keep
    rw [discovery.Link.drop_owed_na_to_loop.eq_1]
    have hlt : k < s.owed_len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have h8v : (8#usize).val = 8 := rfl
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize hs (by omega) (by decide)
    rw [h8v] at hidxv
    rw [hidx, Std.bind_ok, mem_owed_ref, Std.bind_ok]
    have hidx8 : idx.val < 8 := by rw [hidxv]; omega
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; omega))
    rw [hitem, Std.bind_ok]
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
    have hitem_eq : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
      simp only [ringElems, List.getElem_map, List.getElem_range]
      have hlt_o : idx.val < s.owed.val.length := by rw [owed_len_8]; omega
      rw [← hidxv, LinkStationSend.getD_eq _ _ _ hlt_o]
      simpa [Array.val_to_slice] using hitemv.symm
    have hdrop_cons : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val =
        item :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), hitem_eq]
    have hdrop_match :
        (match item with
          | Owed.Arp _ => ok false
          | Owed.Nd out => ok ((decide (out.destination = dst)) && (out.destination != nd.ALL_NODES))) =
        ok (!keep item) := by
      cases item with
      | Arp a => rfl
      | Nd out =>
        simp only [keep, Bool.not_not, ok.injEq]
        congr 1
        by_cases h : out.destination = dst <;> simp [h]
    have h1v : (1#usize).val = 1 := rfl
    by_cases hkeep : keep item = true
    · obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
      obtain ⟨s', hs', hs'_eq, hs'_st, hs'_le, hs'_ring⟩ := ih s k1 hs hlen (by omega) (by omega)
      refine ⟨s', ?_, hs'_eq, hs'_st, hs'_le, ?_⟩
      · refine Eq.trans (congrArg (· >>= _) hdrop_match) ?_
        simp [hkeep, hk1, hs']
      · rw [hs'_ring, hk1e, List.take_succ_eq_append_getElem (by omega), hitem_eq, hdrop_cons, List.filter_cons, hkeep]
        simp [keep, List.append_assoc]
    · have hkeep_f : keep item = false := Bool.eq_false_iff.mpr hkeep
      obtain ⟨item', s1, hpop, hs1_st, hs1_len, hs1_eq, hsplit, hs1_ring⟩ :=
        pop_owed_spec s k hs hlen (by omega)
      obtain ⟨s', hs', hs'_eq, hs'_st, hs'_le, hs'_ring⟩ :=
        ih s1 k hs1_st (by omega) (by omega) (by omega)
      refine ⟨s', ?_, ?_, hs'_st, by omega, ?_⟩
      · refine Eq.trans (congrArg (· >>= _) hdrop_match) ?_
        simp [hkeep_f, hpop, hs']
      · rw [hs'_eq, hs1_eq]
      · rw [hs'_ring, hs1_ring]
        have htl : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val).length = k.val := by
          rw [List.length_take, hrl]; omega
        rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self,
            List.drop_append, htl, Nat.sub_self, List.drop_zero,
            List.drop_eq_nil_of_le (by omega), List.nil_append,
            hdrop_cons, List.filter_cons, hkeep_f]
        rfl

theorem drop_owed_na_to_spec (s : ArrayLink) (dst : U128)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) :
    let keep : Owed → Bool := fun
      | .Arp _ => true
      | .Nd out => !((out.destination == dst) && (out.destination != nd.ALL_NODES))
    ∃ s', discovery.Link.drop_owed_na_to Mem s dst = ok s' ∧
      s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
      s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
      ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
        (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).filter keep := by
  intro keep
  unfold discovery.Link.drop_owed_na_to
  simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok]
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  rw [hlen8]
  obtain ⟨s', hs', hs'_eq, hs'_st, hs'_le, hs'_ring⟩ :=
    drop_owed_na_to_loop_spec dst s.owed_len.val s 0#usize hs hlen (Nat.zero_le _) (by simp)
  rw [hs', Std.bind_ok]
  exact ⟨s', rfl, hs'_eq, hs'_st, hs'_le, by simpa [keep] using hs'_ring⟩

/-- A queued unicast Neighbor Advertisement to `dst` still waiting for `dst`'s
link-layer address (the native `drop_oldest_unresolved` test). -/
def isResolve : ndwire.TargetLink → Bool
  | .Resolve => true
  | .Known => false

def pendingFor (dst : U128) : Owed → Bool
  | .Arp _ => false
  | .Nd out => decide (out.destination = dst) && isResolve out.target_link

theorem pendingFor_nd {dst : U128} {out : ndwire.NdOut} :
    pendingFor dst (.Nd out) = true ↔ out.destination = dst ∧ out.target_link = .Resolve := by
  cases h : out.target_link <;> simp [pendingFor, isResolve, h]

theorem drop_oldest_unresolved_loop_spec (s : ArrayLink) (dst : U128)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) :
    ∀ (m : Nat) (k : Usize), s.owed_len.val - k.val = m → k.val ≤ s.owed_len.val →
      (∀ i < k.val, ∀ x, (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[i]? = some x →
        pendingFor dst x = false) →
      ∃ s',
        discovery.Link.drop_oldest_unresolved_loop Mem
          s.medium s.address s.addresses s.addresses_len s.ipv4_broadcasts s.neighbours s.keep_ms s.nd
          s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start s.owed_up_len
          s.now s.due s.unheld_since s.arp_due dst 8#usize k = ok s' ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
        (((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).all (fun x => !pendingFor dst x) ∧ s' = s) ∨
         (∃ off out, off < s.owed_len.val ∧ out.target_link = .Resolve ∧ out.destination = dst ∧
           (∀ i < off, ∀ x, (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[i]? = some x →
             pendingFor dst x = false) ∧
           ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
             (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off ++
               Owed.Nd out :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1) ∧
           ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
             (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off ++
               (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1) ∧
           s'.owed_len.val = s.owed_len.val - 1)) := by
  intro m
  induction m with
  | zero =>
    intro k hm hk hpre
    rw [discovery.Link.drop_oldest_unresolved_loop.eq_1]
    have hnot : ¬ (k < s.owed_len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    refine ⟨s, rfl, rfl, hs, le_refl _, Or.inl ⟨?_, rfl⟩⟩
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
    have hjlt : j < k.val := by omega
    simp [hpre j hjlt _ (List.getElem?_eq_getElem hj)]
  | succ m ih =>
    intro k hm hk hpre
    rw [discovery.Link.drop_oldest_unresolved_loop.eq_1]
    have hlt : k < s.owed_len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have h8v : (8#usize).val = 8 := rfl
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize hs (by omega) (by decide)
    rw [h8v] at hidxv
    rw [hidx, Std.bind_ok, mem_owed_ref, Std.bind_ok]
    have hidx8 : idx.val < 8 := by rw [hidxv]; omega
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; omega))
    rw [hitem, Std.bind_ok]
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
    have hitem_eq : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
      simp only [ringElems, List.getElem_map, List.getElem_range]
      have hlt_o : idx.val < s.owed.val.length := by rw [owed_len_8]; omega
      rw [← hidxv, LinkStationSend.getD_eq _ _ _ hlt_o]
      simpa [Array.val_to_slice] using hitemv.symm
    have hmatch : (match item with
        | Owed.Arp _ => ok false
        | Owed.Nd out => do
          let b ← match out.target_link with | .Known => ok false | .Resolve => ok true
          ok ((out.destination = dst) && b)) = ok (pendingFor dst item) := by
      cases item with
      | Arp _ => rfl
      | Nd out => cases h : out.target_link <;> simp [pendingFor, isResolve, h]
    cases hr_b : pendingFor dst item with
    | true =>
      cases item with
      | Arp _ => simp [pendingFor] at hr_b
      | Nd out =>
        obtain ⟨hdst, htl⟩ := pendingFor_nd.mp hr_b
        obtain ⟨item', s1, hpop, hs1_st, hs1_len, hs1_eq, hsplit, hs1_ring⟩ :=
          pop_owed_spec s k hs hlen (by scalar_tac)
        have hitem'_eq : item' = .Nd out := by
          have hget := congrArg (fun l => l[k.val]?) hsplit
          rw [List.getElem?_eq_getElem (by omega), hitem_eq] at hget
          have htl_len : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val).length = k.val := by
            rw [List.length_take, hrl]; omega
          rw [List.getElem?_append_right (by omega), htl_len, Nat.sub_self, List.getElem?_cons_zero] at hget
          exact (Option.some.inj hget).symm
        subst hitem'_eq
        refine ⟨s1, ?_, hs1_eq, hs1_st, by omega,
          Or.inr ⟨k.val, out, by omega, htl, hdst, hpre, hsplit, hs1_ring, hs1_len⟩⟩
        refine Eq.trans (congrArg (· >>= _) hmatch) ?_
        simp [hr_b, hpop]
    | false =>
      have h1v : (1#usize).val = 1 := rfl
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
      obtain ⟨s', hs', hs'_rest⟩ := ih k1 (by omega) (by omega) (by
        intro i hi x hx
        by_cases hik : i < k.val
        · exact hpre i hik x hx
        · have heq : i = k.val := by omega
          subst heq
          rw [List.getElem?_eq_getElem (by omega), hitem_eq] at hx
          cases hx
          exact hr_b)
      refine ⟨s', ?_, hs'_rest⟩
      refine Eq.trans (congrArg (· >>= _) hmatch) ?_
      simp [hr_b, hk1, hs']

/-- `drop_oldest_unresolved s dst` removes the first queued advertisement to
`dst` still waiting for resolution, or changes nothing when none is queued. -/
theorem drop_oldest_unresolved_pure (s : ArrayLink) (dst : U128)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) :
    ∃ s', discovery.Link.drop_oldest_unresolved Mem s dst = ok s' ∧
      s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
      s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
      (((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).all (fun x => !pendingFor dst x) ∧ s' = s) ∨
       (∃ off out, off < s.owed_len.val ∧ out.target_link = .Resolve ∧ out.destination = dst ∧
         (∀ i < off, ∀ x, (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[i]? = some x →
           pendingFor dst x = false) ∧
         ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
           (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off ++
             Owed.Nd out :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1) ∧
         ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
           (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off ++
             (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1) ∧
         s'.owed_len.val = s.owed_len.val - 1)) := by
  unfold discovery.Link.drop_oldest_unresolved
  simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok]
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  rw [hlen8]
  exact drop_oldest_unresolved_loop_spec s dst hs hlen s.owed_len.val 0#usize (by simp) (Nat.zero_le _)
    (fun i hi => by simp at hi)

/-- The full-ring admission checks the cache before removing the first pending
reply to the same source. A refusal leaves the whole station unchanged. -/
theorem replace_pending_reply_spec (s : ArrayLink) (source : U128) (learned : Option nd.Entry)
    (hstart : s.owed_start.val < 8) (hfull : s.owed_len.val = 8) :
    let queue := ringElems s.owed.val s.owed_start.val s.owed_len.val 8
    ∃ admitted s', discovery.Link.replace_pending_reply Mem s source learned = ok (admitted, s') ∧
      (admitted = false → s' = s) ∧
      (admitted = true → source ≠ 0#u128 ∧
        (∀ entry, learned = some entry → entry.reach ≠ .Incomplete →
          nd.Nd.place Mem s.nd source = ok 8#usize ∧ nd.Nd.victim Mem s.nd = ok 8#usize) ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_start.val < 8 ∧ s'.owed_len.val + 1 = s.owed_len.val ∧
        ∃ off out, off < s.owed_len.val ∧ out.target_link = .Resolve ∧ out.destination = source ∧
          (∀ i < off, ∀ x, queue[i]? = some x →
            (match x with
             | .Arp _ => false
             | .Nd item => decide (item.destination = source) &&
                 (match item.target_link with | .Resolve => true | .Known => false)) = false) ∧
          queue = queue.take off ++ .Nd out :: queue.drop (off + 1) ∧
          ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 = queue.eraseIdx off) := by
  intro queue
  by_cases hsource : source = 0#u128
  · exact ⟨false, s, by simp [discovery.Link.replace_pending_reply, hsource], fun _ => rfl, by simp⟩
  obtain ⟨sq, hdrop, hframe, hstart', _, hresult⟩ :=
    drop_oldest_unresolved_pure s source hstart (by omega)
  have hsize : sq.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  let admitted : Bool := decide (sq.owed_len < 8#usize)
  have hno (h : admitted = false) : sq = s := by
    rcases hresult with ⟨_, hsame⟩ | ⟨off, out, hoff, _, _, _, _, _, hlen⟩
    · exact hsame
    · have hroom : sq.owed_len < 8#usize := by
        change sq.owed_len.val < 8
        omega
      exact False.elim (by simp [admitted, hroom] at h)
  have hyes (h : admitted = true) : sq.owed_len.val + 1 = s.owed_len.val ∧
      ∃ off out, off < s.owed_len.val ∧ out.target_link = .Resolve ∧ out.destination = source ∧
        (∀ i < off, ∀ x, queue[i]? = some x →
          (match x with
           | .Arp _ => false
           | .Nd item => decide (item.destination = source) &&
               (match item.target_link with | .Resolve => true | .Known => false)) = false) ∧
        queue = queue.take off ++ .Nd out :: queue.drop (off + 1) ∧
        ringElems sq.owed.val sq.owed_start.val sq.owed_len.val 8 = queue.eraseIdx off := by
    rcases hresult with ⟨_, heq⟩ | ⟨off, out, hoff, hlink, hdst, hfirst, hbefore, hafter, hlen⟩
    · have hnoRoom : ¬ sq.owed_len < 8#usize := by
        change ¬ sq.owed_len.val < 8
        rw [heq, hfull]
        exact Nat.lt_irrefl 8
      simp [admitted, hnoRoom] at h
    · exact ⟨by omega, off, out, hoff, hlink, hdst, hfirst, hbefore,
        by rw [List.eraseIdx_eq_take_drop_succ]; exact hafter⟩
  cases learned with
  | none =>
    refine ⟨admitted, sq, ?_, hno, fun h => ⟨hsource, by simp, hframe, hstart', hyes h⟩⟩
    simp only [discovery.Link.replace_pending_reply, hsource, ↓reduceIte, hdrop, mem_owed_ref,
      array_as_ref_eq, Std.bind_ok, hsize, admitted]
  | some entry =>
    by_cases hinc : entry.reach = .Incomplete
    · refine ⟨admitted, sq, ?_, hno, fun h => ⟨hsource, ?_, hframe, hstart', hyes h⟩⟩
      · simp only [discovery.Link.replace_pending_reply, hsource, ↓reduceIte, cache_len_eq,
          Std.bind_ok, hinc, hdrop, mem_owed_ref, array_as_ref_eq, hsize, admitted]
      · intro other he hother
        cases he
        exact (hother hinc).elim
    · obtain ⟨place, hplace, hplace_le, _⟩ := place_spec s.nd source
      by_cases hplace_lt : place < 8#usize
      · refine ⟨false, s, ?_, fun _ => rfl, by simp⟩
        cases hr : entry.reach <;> first | exact (hinc hr).elim |
          simp only [discovery.Link.replace_pending_reply, hsource, ↓reduceIte, cache_len_eq, Std.bind_ok,
            hr, Bool.false_eq_true, hplace, hplace_lt]
      obtain ⟨victim, hvictim, hvictim_le, _⟩ := victim_spec s.nd
      by_cases hvictim_lt : victim < 8#usize
      · refine ⟨false, s, ?_, fun _ => rfl, by simp⟩
        cases hr : entry.reach <;> first | exact (hinc hr).elim |
          simp only [discovery.Link.replace_pending_reply, hsource, ↓reduceIte, cache_len_eq, Std.bind_ok,
            hr, Bool.false_eq_true, hplace, hplace_lt, hvictim, hvictim_lt]
      refine ⟨admitted, sq, ?_, hno, fun h => ⟨hsource, ?_, hframe, hstart', hyes h⟩⟩
      · cases hr : entry.reach <;> first | exact (hinc hr).elim |
          simp only [discovery.Link.replace_pending_reply, hsource, ↓reduceIte, cache_len_eq, Std.bind_ok,
            hr, Bool.false_eq_true, hplace, hplace_lt, hvictim, hvictim_lt, hdrop,
            mem_owed_ref, array_as_ref_eq, hsize, admitted]
      · change ¬ place.val < 8 at hplace_lt
        change ¬ victim.val < 8 at hvictim_lt
        have place_eq : place = 8#usize := UScalar.eq_of_val_eq (by change place.val = 8; omega)
        have victim_eq : victim = 8#usize := UScalar.eq_of_val_eq (by change victim.val = 8; omega)
        exact fun _ _ _ => ⟨place_eq ▸ hplace, victim_eq ▸ hvictim⟩

theorem ready_owed_offset_loop_spec (s : ArrayLink) (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) :
    ∀ (m : Nat) (k : Usize), s.owed_len.val - k.val = m → k.val ≤ s.owed_len.val →
      ∃ r, discovery.Link.ready_owed_offset_loop s.owed_start s.owed_len s.owed.to_slice 8#usize k = ok r ∧
        k.val ≤ r.val ∧ r.val ≤ s.owed_len.val ∧
        (∀ i, k.val ≤ i → i < r.val → ∃ out,
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[i]? = some (.Nd out) ∧
          out.target_link = .Resolve) ∧
        (r.val < s.owed_len.val →
          match (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[r.val]? with
          | some (.Arp _) => True
          | some (.Nd out) => out.target_link = .Known
          | none => False) := by
  intro m
  induction m with
  | zero =>
    intro k hm hk
    rw [discovery.Link.ready_owed_offset_loop.eq_1]
    have hnot : ¬ (k < s.owed_len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨s.owed_len, rfl, hk, le_refl _, fun i h1 h2 => by omega, fun h => by omega⟩
  | succ m ih =>
    intro k hm hk
    rw [discovery.Link.ready_owed_offset_loop.eq_1]
    have hlt : k < s.owed_len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have h8v : (8#usize).val = 8 := rfl
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize hs (by omega) (by decide)
    rw [h8v] at hidxv
    rw [hidx, Std.bind_ok]
    have hidx8 : idx.val < 8 := by rw [hidxv]; omega
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; omega))
    rw [hitem, Std.bind_ok]
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
    have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]? = some item := by
      rw [List.getElem?_eq_getElem (by omega)]
      simp only [ringElems, List.getElem_map, List.getElem_range]
      have hlt_o : idx.val < s.owed.val.length := by rw [owed_len_8]; omega
      rw [← hidxv, LinkStationSend.getD_eq _ _ _ hlt_o]
      simpa [Array.val_to_slice] using congrArg some hitemv.symm
    cases item with
    | Arp a =>
      exact ⟨k, rfl, le_refl _, hk, fun i h1 h2 => by omega, fun _ => by rw [hget]; trivial⟩
    | Nd out =>
      cases htl : out.target_link with
      | Known =>
        simp only [htl, Std.bind_ok, ↓reduceIte]
        exact ⟨k, rfl, le_refl _, hk, fun i h1 h2 => by omega, fun _ => by rw [hget]; exact htl⟩
      | Resolve =>
        simp only [htl, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        rw [hk1, Std.bind_ok]
        obtain ⟨r, hr, h1, h2, h3, h4⟩ := ih k1 (by scalar_tac) (by scalar_tac)
        refine ⟨r, hr, by omega, h2, fun i hi1 hi2 => ?_, h4⟩
        by_cases hik : i = k.val
        · subst hik; exact ⟨out, hget, htl⟩
        · exact h3 i (by scalar_tac) hi2

theorem ready_owed_offset_spec (s : ArrayLink)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) :
    ∃ r, discovery.Link.ready_owed_offset Mem s = ok r ∧
      r.val ≤ s.owed_len.val ∧
      (∀ i < r.val, ∃ out,
        (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[i]? = some (.Nd out) ∧
        out.target_link = .Resolve) ∧
      (r.val < s.owed_len.val →
        match (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[r.val]? with
        | some (.Arp _) => True
        | some (.Nd out) => out.target_link = .Known
        | none => False) := by
  unfold discovery.Link.ready_owed_offset
  simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok]
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  rw [hlen8]
  obtain ⟨r, hr, -, hle, hall, hlt⟩ :=
    ready_owed_offset_loop_spec s hs hlen s.owed_len.val 0#usize (by simp) (Nat.zero_le _)
  exact ⟨r, hr, hle, fun i hi => hall i (Nat.zero_le _) hi, hlt⟩

theorem ready_owed_offset_lt_8 (s : ArrayLink)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val = 8)
    (hunres : unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) < 8) :
    ∃ r, discovery.Link.ready_owed_offset Mem s = ok r ∧ r.val < 8 := by
  obtain ⟨r, hr, hle, hall, -⟩ := ready_owed_offset_spec s hs (by omega)
  refine ⟨r, hr, ?_⟩
  by_contra hge
  have hr8 : r.val = 8 := by omega
  have hcnt : unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) = 8 := by
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = 8 := by simp [ringElems, hlen]
    refine Eq.trans ?_ hrl
    unfold unresolvedCount
    rw [List.countP_eq_length]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨out, hout, htl⟩ := hall i (by omega)
    rw [List.getElem?_eq_getElem hi] at hout
    have heq := Option.some.inj hout
    rw [heq]; simp [htl]
  omega

/-! ## Part 2 (continued): `drop_oldest_unresolved_spec` and `resolve_owed_na_spec` -/

/-- An unresolved `NdOut` (`target_link = .Resolve`) under `NdNaRel` always has a non-unspecified
unicast source whose Neighbor Cache entry is absent or incomplete. -/
theorem ndNaRel_resolve_src {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    {mac : Std.Array U8 6#usize} {out : ndwire.NdOut} {sol : _root_.Link.Calls.Solicited}
    (hrel : NdNaRel c q mac out sol) (htl : out.target_link = .Resolve) :
    _root_.Link.Nd.isUnspecified sol.ip.src = false ∧
    (q.nd.cache sol.ip.src).all (·.reach == .incomplete) = true ∧
    ip6Of out.destination = sol.ip.src := by
  unfold NdNaRel at hrel
  obtain ⟨_, _, hdst, _, hlink, _⟩ := hrel
  rw [htl] at hlink
  dsimp only [_root_.Link.Nd.Host.naReply] at hdst hlink
  by_cases hunspec : sol.ip.src = _root_.Link.Nd.unspecified
  · simp only [hunspec, ↓reduceIte] at hlink
    have hall : _root_.Link.Nd.isMulticast _root_.Link.Nd.allNodes = true := by decide
    rw [hall] at hlink; exact absurd hlink.1 (by decide)
  · simp only [hunspec, ↓reduceIte] at hdst hlink
    have hnu : _root_.Link.Nd.isUnspecified sol.ip.src = false := by
      rw [← hdst, LinkLayerState.isUnspecified_ip6Of]
      simp only [decide_eq_false_iff_not]
      intro e; exact hunspec (by rw [← hdst, e, LinkLayerState.ip6Of_zero])
    exact ⟨hnu, hlink.2, hdst⟩

/-- A `NdOut` whose destination is not `ALL_NODES` has `sol.ip.src = ip6Of out.destination` and
`isUnspecified sol.ip.src = false`. -/
theorem ndNaRel_non_allNodes_src {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    {mac : Std.Array U8 6#usize} {out : ndwire.NdOut} {sol : _root_.Link.Calls.Solicited}
    (hrel : NdNaRel c q mac out sol) (hne : out.destination ≠ nd.ALL_NODES) :
    _root_.Link.Nd.isUnspecified sol.ip.src = false ∧
    ip6Of out.destination = sol.ip.src := by
  unfold NdNaRel at hrel
  obtain ⟨_, _, hdst, _⟩ := hrel
  dsimp only [_root_.Link.Nd.Host.naReply] at hdst
  by_cases hunspec : sol.ip.src = _root_.Link.Nd.unspecified
  · simp only [hunspec, ↓reduceIte] at hdst
    exact absurd (ip6Of_inj (hdst.trans ip6Of_allNodes.symm)) hne
  · simp only [hunspec, ↓reduceIte] at hdst
    have hnu : _root_.Link.Nd.isUnspecified sol.ip.src = false := by
      rw [← hdst, LinkLayerState.isUnspecified_ip6Of]
      simp only [decide_eq_false_iff_not]
      intro e; exact hunspec (by rw [← hdst, e, LinkLayerState.ip6Of_zero])
    exact ⟨hnu, hdst⟩

theorem isMulticast_ip6Of_iff (x : U128) :
    _root_.Link.Nd.isMulticast (ip6Of x) = true ↔ x.val / 2 ^ 120 = 0xff := by
  obtain ⟨b, hb, hbv⟩ := LinkStationSend.ok_of_spec (LinkNdHostRfc.is_multicast_spec x)
  unfold nd.is_multicast at hb
  obtain ⟨z, hz, hzv1, _⟩ := LinkStationSend.ok_of_spec
    (U128.ShiftRight_IScalar_spec x 120#i32 (by decide) (by decide))
  rw [hz, Std.bind_ok, ok.injEq] at hb
  have hzv' : z.val = x.val / 2 ^ 120 := by simpa [Nat.shiftRight_eq_div_pow] using hzv1
  have hmc : _root_.Link.Nd.isMulticast (ip6Of x) = decide (z = 255#u128) := by
    have h1 : _root_.Link.Nd.isMulticast (ip6Of x) = b := by simpa [ip6Of, LinkLayerState.bytes16] using hbv.symm
    rw [h1, ← hb]
  rw [hmc, decide_eq_true_eq]
  exact ⟨fun e => by rw [← hzv', e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [hzv', e]; rfl)⟩

theorem isMulticast_ip6Of_false (x : U128) (h : x.val / 2 ^ 120 ≠ 0xff) :
    _root_.Link.Nd.isMulticast (ip6Of x) = false :=
  Bool.eq_false_iff.mpr fun ht => h ((isMulticast_ip6Of_iff x).mp ht)

theorem isUnspecified_ip6Of_iff (x : U128) :
    _root_.Link.Nd.isUnspecified (ip6Of x) = true ↔ x = 0#u128 := by
  rw [isUnspecified_ip6Of, decide_eq_true_eq]

theorem isLoopback_ip6Of_iff (x : U128) :
    _root_.Link.Nd.isLoopback (ip6Of x) = true ↔ x = 1#u128 := by
  rw [isLoopback_ip6Of, decide_eq_true_eq]

theorem list_forall2_append {α β : Type} {R : α → β → Prop} {l1 l2 : List α} {y1 y2 : List β}
    (h1 : List.Forall₂ R l1 y1) (h2 : List.Forall₂ R l2 y2) :
    List.Forall₂ R (l1 ++ l2) (y1 ++ y2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact .cons hab ih

theorem list_forall2_mem_left {α β : Type} {R : α → β → Prop} {l : List α} {ys : List β}
    (h : List.Forall₂ R l ys) {a : α} (ha : a ∈ l) : ∃ b ∈ ys, R a b := by
  induction h with
  | nil => cases ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, hr⟩ := ih ha'; exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem list_forall2_split_mid {α β : Type} {R : α → β → Prop} :
    ∀ {l1 l2 : List α} {a : α} {ys : List β},
      List.Forall₂ R (l1 ++ a :: l2) ys →
      ∃ y1 b y2, ys = y1 ++ b :: y2 ∧ List.Forall₂ R l1 y1 ∧ R a b ∧ List.Forall₂ R l2 y2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 a ys h
    cases h with
    | cons hab h2 => exact ⟨[], _, _, rfl, .nil, hab, h2⟩
  | cons x xs ih =>
    intro l2 a ys h
    cases h with
    | cons hxy hrest =>
      obtain ⟨y1, b, y2, rfl, h1, hab, h2⟩ := ih hrest
      exact ⟨_ :: y1, b, y2, rfl, .cons hxy h1, hab, h2⟩

theorem unresolvedCount_pos_iff_exists (l : List Owed) :
    0 < unresolvedCount l ↔ ∃ out ∈ owedNds l, out.target_link = .Resolve := by
  induction l with
  | nil => simp [unresolvedCount, owedNds]
  | cons x xs ih =>
    cases x with
    | Arp a =>
      unfold unresolvedCount at ih ⊢
      simp only [List.countP_cons, Bool.false_eq_true, ↓reduceIte, owedNds, List.filterMap_cons]
      exact ih
    | Nd out =>
      unfold unresolvedCount at ih ⊢
      simp only [List.countP_cons, owedNds, List.filterMap_cons, List.mem_cons]
      rcases out with ⟨hdr, src, dst, opt, dstm, anyc, tl⟩
      cases tl with
      | Resolve =>
        simp only [↓reduceIte]
        exact ⟨fun _ => ⟨_, Or.inl rfl, rfl⟩, fun _ => by omega⟩
      | Known =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h; obtain ⟨o, ho, hr⟩ := ih.mp h; exact ⟨o, Or.inr ho, hr⟩
        · rintro ⟨o, rfl | ho, hr⟩
          · cases hr
          · exact ih.mpr ⟨o, ho, hr⟩

/-- Core step lemma for `drop_oldest_unresolved`: works even when `unresolvedCount = 8` (as happens
transiently inside `prune_owed` before calling `drop_oldest_unresolved`). -/
theorem drop_oldest_unresolved_step {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State}
    (hclk : q.arp.clock = s.now.val) (hipv6 : q.nd.ipv6Disabled = false)
    (dst : U128) (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8)
    (hpend : ∃ x ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8, pendingFor dst x = true)
    (hge2 : 2 ≤ unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8))
    (hnd : ∃ dropped live,
      q.nd.owedNa.Perm (dropped ++ live) ∧
      (∀ x ∈ dropped, q.nd.missedDeadline = true ∨
        ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s.now.val)) ∧
      List.Forall₂ (NdNaRel c q s.address)
        (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live) :
    ∃ s' sol q',
      discovery.Link.drop_oldest_unresolved Mem s dst = ok s' ∧
      s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
      s'.owed_start.val < 8 ∧ s'.owed_len.val = s.owed_len.val - 1 ∧
      owedArps (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
        owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) ∧
      unresolvedCount (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) + 1 =
        unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) ∧
      _root_.Link.Calls.Step c q (.dropUnresolvedNa s.now.val sol) q' ∧
      SilentAt c s.now.val (.dropUnresolvedNa s.now.val sol) ∧
      (∃ m, _root_.Link.Calls.missedAt c q.nd s.now.val m ∧
        q' = { q with nd := { q.nd with owedNa := q'.nd.owedNa, missedDeadline := m } }) ∧
      (∃ dropped live',
        q'.nd.owedNa.Perm (dropped ++ live') ∧
        (∀ x ∈ dropped, q'.nd.missedDeadline = true ∨
          ((q'.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
            (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
              (q'.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
            x.received + 1000 < s.now.val)) ∧
        List.Forall₂ (NdNaRel c q' s.address)
          (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live') := by
  obtain ⟨s', hdrop, hs'_eq, hs'_st, -, hres⟩ := drop_oldest_unresolved_pure s dst hs hlen
  obtain ⟨off, out, hoff, htl, -, -, hsplit, hring, hs'_len⟩ : ∃ off out, off < s.owed_len.val ∧
      out.target_link = .Resolve ∧ out.destination = dst ∧
      (∀ i < off, ∀ x, (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[i]? = some x →
        pendingFor dst x = false) ∧
      ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
        (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off ++
          Owed.Nd out :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1) ∧
      ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
        (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off ++
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1) ∧
      s'.owed_len.val = s.owed_len.val - 1 := by
    rcases hres with ⟨hall, -⟩ | h
    · obtain ⟨x, hx, hpx⟩ := hpend
      have := List.all_eq_true.mp hall x hx
      simp [hpx] at this
    · exact h
  have hcnt : unresolvedCount (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) + 1 =
      unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
    have hc : unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) =
        unresolvedCount ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off) +
        (1 + unresolvedCount ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1))) := by
      conv_lhs => rw [hsplit]
      rw [unresolvedCount_append]
      unfold unresolvedCount
      rw [List.countP_cons]
      simp [htl]; omega
    rw [hring, unresolvedCount_append]; omega
  have harps : owedArps (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
      owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
    rw [hring]; conv_rhs => rw [hsplit]
    rw [owedArps_append, owedArps_append]; simp [owedArps, List.filterMap_cons]
  have hnds_s : owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) =
      owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off) ++
        out :: owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1)) := by
    conv_lhs => rw [hsplit]
    rw [owedNds_append]; simp [owedNds, List.filterMap_cons]
  have hnds_s' : owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
      owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off) ++
        owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1)) := by
    rw [hring, owedNds_append]
  obtain ⟨dropped, live, hperm, hdrop_inv, hlive⟩ := hnd
  rw [hnds_s] at hlive
  obtain ⟨l1, sol, l2, rfl, hl1, hrel_sol, hl2⟩ := list_forall2_split_mid hlive
  have hlive' := list_forall2_append hl1 hl2
  have hsol_mem : sol ∈ q.nd.owedNa :=
    hperm.mem_iff.mpr (List.mem_append_right dropped (List.mem_append_right l1 (List.mem_cons_self ..)))
  obtain ⟨pre, post, hsplit_q⟩ := List.append_of_mem hsol_mem
  have hperm_rem : (pre ++ post).Perm (dropped ++ (l1 ++ l2)) := by
    have h1 : (sol :: (pre ++ post)).Perm q.nd.owedNa := by
      rw [hsplit_q]; exact List.perm_middle.symm
    have h2 : (sol :: (dropped ++ (l1 ++ l2))).Perm (dropped ++ (l1 ++ sol :: l2)) := by
      have ha : dropped ++ (l1 ++ sol :: l2) = (dropped ++ l1) ++ sol :: l2 := by simp [List.append_assoc]
      have hb : dropped ++ (l1 ++ l2) = (dropped ++ l1) ++ l2 := by simp [List.append_assoc]
      rw [ha, hb]; exact List.perm_middle.symm
    exact (List.perm_cons sol).mp ((h1.trans hperm).trans h2.symm)
  obtain ⟨hsrc_nu, hsrc_cache, _⟩ := ndNaRel_resolve_src hrel_sol htl
  obtain ⟨out2, hout2_mem, hout2_tl⟩ := (unresolvedCount_pos_iff_exists _).mp (by omega : 0 < unresolvedCount (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8))
  rw [hnds_s'] at hout2_mem
  obtain ⟨sol2, hsol2_mem, hrel_sol2⟩ := list_forall2_mem_left hlive' hout2_mem
  obtain ⟨hsrc2_nu, hsrc2_cache, _⟩ := ndNaRel_resolve_src hrel_sol2 hout2_tl
  have hsol2_in : sol2 ∈ pre ++ post := hperm_rem.mem_iff.mpr (List.mem_append_right dropped hsol2_mem)
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  let q' : _root_.Link.Calls.State :=
    { q.at s.now.val with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } }
  have hq'_eq : q' = { q with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } } := by
    cases q with
    | mk arp addrs4 dups nd =>
      cases arp with
      | mk table asked owed clock =>
        simp only [_root_.Link.Calls.State.at, q']
        dsimp only at hclk; subst hclk; rfl
  have hstep : _root_.Link.Calls.Step c q (.dropUnresolvedNa s.now.val sol) q' :=
    ⟨by omega, hipv6, pre, post, m, hsplit_q, hm, hsrc_nu, hsrc_cache, ⟨sol2, hsol2_in, hsrc2_nu, hsrc2_cache⟩, rfl⟩
  have hsilent : SilentAt c s.now.val (.dropUnresolvedNa s.now.val sol) :=
    ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩
  refine ⟨s', sol, q', hdrop, hs'_eq, hs'_st, hs'_len, harps, hcnt, hstep, hsilent, ⟨m, hm, hq'_eq⟩,
    dropped, l1 ++ l2, hperm_rem, fun x hx => ?_, ?_⟩
  · rcases hdrop_inv x hx with hmd | hrest
    · exact Or.inl (hm.mpr (Or.inl hmd))
    · exact Or.inr (by simpa [hq'_eq] using hrest)
  · rw [hnds_s']
    exact hlive'.imp fun {o1 o2} h => by simpa [hq'_eq, NdNaRel, _root_.Link.Calls.NdState.assigned] using h

/-- Full `StateInv` spec for `drop_oldest_unresolved`. -/
theorem drop_oldest_unresolved_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (dst : U128)
    (hpend : ∃ x ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8, pendingFor dst x = true)
    (hge2 : 2 ≤ unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) :
    ∃ s' sol q',
      discovery.Link.drop_oldest_unresolved Mem s dst = ok s' ∧
      s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
      s'.owed_len.val = s.owed_len.val - 1 ∧
      unresolvedCount (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) + 1 =
        unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) ∧
      _root_.Link.Calls.Step c q (.dropUnresolvedNa s.now.val sol) q' ∧
      SilentAt c s.now.val (.dropUnresolvedNa s.now.val sol) ∧
      StateInv c s' q' := by
  obtain ⟨s', sol, q', hdrop, hs'_eq, hs'_st, hs'_len, harps, hcnt, hstep, hsilent, ⟨m, hm, hq'_eq⟩, hnd'⟩ :=
    drop_oldest_unresolved_step inv.clock_eq inv.ipv6_enabled dst inv.owed_start_lt inv.owed_len_le hpend hge2 inv.owed_nd_rel
  refine ⟨s', sol, q', hdrop, hs'_eq, hs'_len, hcnt, hstep, hsilent, ?_⟩
  have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
  have hsf : s'.medium = s.medium ∧ s'.address = s.address ∧ s'.addresses = s.addresses ∧
      s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧ s'.keep_ms = s.keep_ms ∧
      s'.nd = s.nd ∧ s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧
      s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now ∧ s'.due = s.due ∧
      s'.unheld_since = s.unheld_since ∧ s'.arp_due = s.arp_due := by
    rw [hs'_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hq'_eq] at hnd' ⊢
  exact
    { hinv_m with
      medium := hsf.1.trans inv.medium
      station_hw := by rw [hsf.2.1]; exact inv.station_hw
      station_mac := by rw [hsf.2.1]; exact inv.station_mac
      station_timeout := by rw [hsf.2.2.2.2.2.1]; exact inv.station_timeout
      station_broadcasts := by rw [hs'_eq]; exact inv.station_broadcasts
      nb_arp_unresolved_wanted := by rw [hs'_eq]; exact inv.nb_arp_unresolved_wanted
      nb_arp_attempts := by rw [hs'_eq]; exact inv.nb_arp_attempts
      nb_arp_waiting := by rw [hs'_eq]; exact inv.nb_arp_waiting
      nb_arp_cooldown := by rw [hs'_eq]; exact inv.nb_arp_cooldown
      keep_ms_eq := by rw [hsf.2.2.2.2.2.1]; exact inv.keep_ms_eq
      transmits_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.transmits_eq
      dad_one := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dad_one
      loopback_s := by rw [hsf.2.2.2.2.2.2.1]; exact inv.loopback_s
      clock_eq := by rw [hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.clock_eq
      addrs4_len := by rw [hsf.2.2.2.1]; exact inv.addrs4_len
      addrs4_nodup := by rw [hsf.2.2.1, hsf.2.2.2.1]; exact inv.addrs4_nodup
      addrs4_eq := by rw [hsf.2.2.1, hsf.2.2.2.1]; exact inv.addrs4_eq
      nb_nodup := by rw [hsf.2.2.2.2.1]; exact inv.nb_nodup
      nb_resolved_in_table := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_resolved_in_table
      table_in_nb := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_in_nb
      table_pro := by rw [hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_pro
      asked_bound := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.asked_bound
      nb_asked_le := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_asked_le
      unheld_le := by rw [hsf.2.2.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.unheld_le
      arp_due_bound := by rw [hsf.2.2.2.1, hsf.2.2.2.2.1, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact inv.arp_due_bound
      nb_want_unicast := by rw [hsf.2.2.2.2.1]; exact inv.nb_want_unicast
      owed_start_lt := hs'_st
      owed_len_le := by have := inv.owed_len_le; omega
      owed_arp_rel := by rw [hsf.2.1, harps]; exact inv.owed_arp_rel
      owed_nd_rel := by simpa [hsf.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1] using hnd'
      owed_up_start_lt := by rw [hsf.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_start_lt
      owed_up_len_le := by rw [hsf.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_len_le
      owed_up_eq := by rw [hsf.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_eq
      own_len_le := by rw [hsf.2.2.2.2.2.2.1]; exact inv.own_len_le
      own_nonzero := by rw [hsf.2.2.2.2.2.2.1]; exact inv.own_nonzero
      own_nodup := by rw [hsf.2.2.2.2.2.2.1]; exact inv.own_nodup
      own_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.own_eq
      dups_mem := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dups_mem
      own_dad_inv := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.own_dad_inv
      own_refused_inv := by (try rw [hsf.2.2.2.2.2.2.1]); (try rw [hsf.2.2.2.2.2.2.2.2.2.2.1]); exact inv.own_refused_inv
      active_count_lt := by rw [hsf.2.2.2.2.2.2.1]; exact inv.active_count_lt
      cache_nodup := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_nodup
      cache_nonmcast := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_nonmcast
      cache_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_eq
      cache_fields := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.cache_fields
      cache_failed := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_failed
      nd_cooldown := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nd_cooldown
      owedNs_perm := by rw [hsf.2.2.2.2.2.2.1]; exact inv.owedNs_perm
      nsTimes_bound := by rw [hsf.2.2.2.2.2.2.1]; exact inv.nsTimes_bound
      ns_unheld_le := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.ns_unheld_le
      cache_spaced_le_since := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_spaced_le_since
      retransChangedAt_le := by rw [hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.retransChangedAt_le
      routers_nodup := by rw [hsf.2.2.2.2.2.2.1]; exact inv.routers_nodup
      routers_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.routers_eq
      routers_fields := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.routers_fields
      dests_nodup := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dests_nodup
      dests_nonmcast := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dests_nonmcast
      dest_next_lt := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dest_next_lt
      dests_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dests_eq
      vars_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.vars_eq
      mtu_bounds := by rw [hsf.2.2.2.2.2.2.1]; exact inv.mtu_bounds
      retrans_bounds := by rw [hsf.2.2.2.2.2.2.1]; exact inv.retrans_bounds
      reachable_bounds := by rw [hsf.2.2.2.2.2.2.1]; exact inv.reachable_bounds
      enabled_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.enabled_eq
      enabled_inv := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.enabled_inv
      rs_len := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_len
      rs_last := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_last
      rs_solicit_at := by rw [hsf.2.2.2.2.2.2.1]; exact inv.rs_solicit_at
      due_bound := by
        obtain ⟨h1, h2, h3, h4⟩ := inv.due_bound
        exact ⟨by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.1]; exact h1,
               by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.1]; exact h2,
               by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.1]; exact h3,
               by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.1]; exact h4⟩ }

theorem ringElems_set_at {α : Type} [Inhabited α] (buf : List α) (start len cap k : Nat) (v : α)
    (hlen_buf : buf.length = cap) (hstart : start < cap) (hlen : len ≤ cap) (hk : k < len) :
    ringElems (buf.set ((start + k) % cap) v) start len cap =
      (ringElems buf start len cap).set k v := by
  apply List.ext_getElem
  · simp [ringElems]
  · intro i hi1 hi2
    have hilen : i < len := by simpa [ringElems] using hi1
    simp only [ringElems, List.getElem_map, List.getElem_range, List.getElem_set]
    have hlt_b : (start + i) % cap < buf.length := by rw [hlen_buf]; exact Nat.mod_lt _ (by omega)
    have hlt_s : (start + i) % cap < (buf.set ((start + k) % cap) v).length := by
      rw [List.length_set]; exact hlt_b
    rw [LinkStationSend.getD_eq _ _ _ hlt_s]
    by_cases hik : k = i
    · subst hik
      simp only [↓reduceIte]
      rw [List.getElem_set_self]
    · have hne_mod : (start + k) % cap ≠ (start + i) % cap := by
        intro heq
        have h1 : (start + k) % cap = if start + k < cap then start + k else start + k - cap := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2 : (start + i) % cap = if start + i < cap then start + i else start + i - cap := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at heq
        split_ifs at heq <;> omega
      simp only [hik, ↓reduceIte]
      rw [List.getElem_set_ne hne_mod, LinkStationSend.getD_eq _ _ _ hlt_b]

theorem usize_add1_bound {k : Usize} (hk : k.val < 16) : k.val + (1#usize).val ≤ Usize.max := by
  scalar_tac

private theorem nat_sub_sub_one {a b c m : Nat} (h1 : a = b - 1) (h2 : c ≤ b) (h3 : b - c = m + 1) :
    c ≤ a ∧ a - c = m := by omega

private theorem nat_sub_succ {b c d m : Nat} (h1 : d = c + 1) (h2 : c ≤ b) (h3 : b - c = m + 1) :
    d ≤ b ∧ b - d = m := by omega

theorem resolve_owed_na_loop_spec {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    (dst : U128) (en : nd.Entry)
    (hdst_ne : dst ≠ nd.ALL_NODES)
    (hreach : en.reach ≠ .Incomplete)
    (hcache : q.nd.cache (ip6Of dst) = some (readEntry en)) :
    ∀ (m : Nat) (s : ArrayLink) (k : Usize),
      StateInv c s q →
      k.val ≤ s.owed_len.val →
      s.owed_len.val - k.val = m →
      ∃ s' : ArrayLink,
        discovery.Link.resolve_owed_na_loop Mem s s.now dst en.link 8#usize k =
          ok (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
            s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
            s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
            s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        StateInv c s' q := by
  intro m
  induction m with
  | zero =>
    intro s k inv hk hm
    rw [discovery.Link.resolve_owed_na_loop.eq_1]
    have hnot : ¬ (k < s.owed_len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨s, rfl, rfl, inv⟩
  | succ m ih =>
    intro s k inv hk hm
    rw [discovery.Link.resolve_owed_na_loop.eq_1]
    have hlt : k < s.owed_len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have h8v : (8#usize).val = 8 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have hs := inv.owed_start_lt
    have hlen := inv.owed_len_le
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize hs (by omega) (by decide)
    rw [h8v] at hidxv
    rw [hidx, Std.bind_ok, mem_owed_ref, Std.bind_ok]
    have hidx8 : idx.val < 8 := by rw [hidxv]; omega
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; omega))
    rw [hitem, Std.bind_ok]
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
    have hitem_eq : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
      simp only [ringElems, List.getElem_map, List.getElem_range]
      have hlt_o : idx.val < s.owed.val.length := by rw [owed_len_8]; omega
      rw [← hidxv, LinkStationSend.getD_eq _ _ _ hlt_o]
      simpa [Array.val_to_slice] using hitemv.symm
    cases item with
    | Arp a =>
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
      obtain ⟨s', hs', hs'_eq, inv'⟩ := ih s k1 inv (by omega) (by omega)
      exact ⟨s', by simp only [hk1, Std.bind_ok, hs'], hs'_eq, inv'⟩
    | Nd out =>
      by_cases hdeq : out.destination = dst
      · simp only [hdeq, ↓reduceIte]
        have hexp : ∃ (w : When) (expired : Bool),
            (match out.anycast_at with
             | When.Never => ok (When.Never, false)
             | When.At t => do
                 let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
                 let expired1 ← elapsed s.now t i
                 ok (out.anycast_at, expired1)) = ok (w, expired) ∧
            w = out.anycast_at ∧
            (expired = true ↔ ∃ t : U64, out.anycast_at = .At t ∧ t.val + 1001 ≤ s.now.val) := by
          cases hat : out.anycast_at with
          | Never => exact ⟨When.Never, false, rfl, rfl, by simp⟩
          | At t =>
            obtain ⟨c1, hc1, hc1v⟩ := LinkStationSend.ok_of_spec
              (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64) (by
                simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; scalar_tac))
            have hc1_val : c1.val = 1001 := by
              have h1000 : nd.MAX_RTR_SOLICITATION_DELAY_MS.val = 1000 := by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]
              have h1 : (1#u64).val = 1 := rfl
              omega
            have hb := elapsed_spec s.now t c1
            refine ⟨When.At t, decide (t.val + c1.val ≤ s.now.val), ?_, rfl, ?_⟩
            · simp only [hc1, hb, Std.bind_ok]
            · simp only [decide_eq_true_eq, When.At.injEq, exists_eq_left']
              omega
        obtain ⟨w, expired, hexp_eq, hw_eq, hexp_iff⟩ := hexp
        have hsplit_r : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
            (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++
              Owed.Nd out :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
          rw [← hitem_eq, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
        have hnds_split : owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) =
            owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val) ++
              out :: owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1)) := by
          conv_lhs => rw [hsplit_r]
          rw [owedNds_append]; simp [owedNds, List.filterMap_cons]
        have hre_ne : (readEntry en).reach ≠ .incomplete := by
          cases hrc : en.reach <;> simp [readEntry, readReach, hrc] at hreach ⊢
        have hre_link : (readEntry en).linkAddr = some (macOf en.link) := by
          cases hrc : en.reach <;> simp [readEntry, hrc] at hreach ⊢
        cases hexp_b : expired with
        | true =>
          obtain ⟨t, ht_eq, ht_le⟩ := hexp_iff.mp hexp_b
          obtain ⟨item', s1, hpop, hs1_st, hs1_len, hs1_eq, hsplit_pop, hs1_ring⟩ :=
            pop_owed_spec s k hs hlen (by omega)
          have hinv1 : StateInv c s1 q := by
            obtain ⟨dropped, live, hperm, hdrop_inv, hlive⟩ := inv.owed_nd_rel
            rw [hnds_split] at hlive
            obtain ⟨l1, sol, l2, rfl, hl1, hrel_sol, hl2⟩ := list_forall2_split_mid hlive
            have hlive' := list_forall2_append hl1 hl2
            obtain ⟨hsrc_nu, hsrc_eq⟩ := ndNaRel_non_allNodes_src hrel_sol (hdeq ▸ hdst_ne)
            have hanyc : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true ∧ t.val = sol.received := by
              unfold NdNaRel at hrel_sol
              have ha := hrel_sol.2.2.2.2.2.1
              split_ifs at ha with h
              · obtain ⟨t', ht', ht'v⟩ := ha
                rw [ht_eq] at ht'; cases ht'; exact ⟨h, ht'v⟩
              · rw [ht_eq] at ha; cases ha
            have hperm1 : q.nd.owedNa.Perm ((sol :: dropped) ++ (l1 ++ l2)) := by
              have hmove : (dropped ++ (l1 ++ sol :: l2)).Perm ((sol :: dropped) ++ (l1 ++ l2)) := by
                have h1 : dropped ++ (l1 ++ sol :: l2) = (dropped ++ l1) ++ sol :: l2 := by simp [List.append_assoc]
                have h2 : (sol :: dropped) ++ (l1 ++ l2) = sol :: ((dropped ++ l1) ++ l2) := by simp [List.append_assoc]
                rw [h1, h2]; exact List.perm_middle
              exact hperm.trans hmove
            have harps1 : owedArps (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
                owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
              rw [hs1_ring]; conv_rhs => rw [hsplit_r]
              rw [owedArps_append, owedArps_append]; simp [owedArps, List.filterMap_cons]
            have hnds1 : owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
                owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val) ++
                  owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1)) := by
              rw [hs1_ring, owedNds_append]
            have hunres1 : unresolvedCount (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) ≤
                unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
              rw [hs1_ring]; conv_rhs => rw [hsplit_r]
              rw [unresolvedCount_append, unresolvedCount_append]
              unfold unresolvedCount; rw [List.countP_cons]; cases out.target_link <;> simp
            have hsf : s1.medium = s.medium ∧ s1.address = s.address ∧ s1.addresses = s.addresses ∧
                s1.addresses_len = s.addresses_len ∧ s1.neighbours = s.neighbours ∧ s1.keep_ms = s.keep_ms ∧
                s1.nd = s.nd ∧ s1.owed_up = s.owed_up ∧ s1.owed_up_start = s.owed_up_start ∧
                s1.owed_up_len = s.owed_up_len ∧ s1.now = s.now ∧ s1.due = s.due ∧
                s1.unheld_since = s.unheld_since ∧ s1.arp_due = s.arp_due := by
              rw [hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            exact
              { inv with
                medium := hsf.1.trans inv.medium
                station_hw := by rw [hsf.2.1]; exact inv.station_hw
                station_mac := by rw [hsf.2.1]; exact inv.station_mac
                station_timeout := by rw [hsf.2.2.2.2.2.1]; exact inv.station_timeout
                station_broadcasts := by rw [hs1_eq]; exact inv.station_broadcasts
                nb_arp_unresolved_wanted := by rw [hs1_eq]; exact inv.nb_arp_unresolved_wanted
                nb_arp_attempts := by rw [hs1_eq]; exact inv.nb_arp_attempts
                nb_arp_waiting := by rw [hs1_eq]; exact inv.nb_arp_waiting
                nb_arp_cooldown := by rw [hs1_eq]; exact inv.nb_arp_cooldown
                keep_ms_eq := by rw [hsf.2.2.2.2.2.1]; exact inv.keep_ms_eq
                transmits_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.transmits_eq
                dad_one := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dad_one
                loopback_s := by rw [hsf.2.2.2.2.2.2.1]; exact inv.loopback_s
                clock_eq := by rw [hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.clock_eq
                addrs4_len := by rw [hsf.2.2.2.1]; exact inv.addrs4_len
                addrs4_nodup := by rw [hsf.2.2.1, hsf.2.2.2.1]; exact inv.addrs4_nodup
                addrs4_eq := by rw [hsf.2.2.1, hsf.2.2.2.1]; exact inv.addrs4_eq
                nb_nodup := by rw [hsf.2.2.2.2.1]; exact inv.nb_nodup
                nb_resolved_in_table := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_resolved_in_table
                table_in_nb := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_in_nb
                table_pro := by rw [hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_pro
                asked_bound := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.asked_bound
                nb_asked_le := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_asked_le
                unheld_le := by rw [hsf.2.2.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.unheld_le
                arp_due_bound := by rw [hsf.2.2.2.1, hsf.2.2.2.2.1, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact inv.arp_due_bound
                nb_want_unicast := by rw [hsf.2.2.2.2.1]; exact inv.nb_want_unicast
                owed_start_lt := hs1_st
                owed_len_le := by omega
                owed_arp_rel := by rw [hsf.2.1, harps1]; exact inv.owed_arp_rel
                owed_nd_rel := ⟨sol :: dropped, l1 ++ l2, hperm1, fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · refine Or.inr ⟨hanyc.1, Or.inr ?_, by rw [hsf.2.2.2.2.2.2.2.2.2.2.1]; omega⟩
                    rw [← hsrc_eq, hdeq, hcache]
                    simp [hre_ne]
                  · simpa [hsf.2.2.2.2.2.2.2.2.2.2.1] using hdrop_inv x hx',
                  by rw [hsf.2.1, hnds1]; exact hlive'⟩
                owed_up_start_lt := by rw [hsf.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_start_lt
                owed_up_len_le := by rw [hsf.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_len_le
                owed_up_eq := by rw [hsf.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_eq
                own_len_le := by rw [hsf.2.2.2.2.2.2.1]; exact inv.own_len_le
                own_nonzero := by rw [hsf.2.2.2.2.2.2.1]; exact inv.own_nonzero
                own_nodup := by rw [hsf.2.2.2.2.2.2.1]; exact inv.own_nodup
                own_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.own_eq
                dups_mem := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dups_mem
                own_dad_inv := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.own_dad_inv
                own_refused_inv := by (try rw [hsf.2.2.2.2.2.2.1]); (try rw [hsf.2.2.2.2.2.2.2.2.2.2.1]); exact inv.own_refused_inv
                active_count_lt := by rw [hsf.2.2.2.2.2.2.1]; exact inv.active_count_lt
                cache_nodup := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_nodup
                cache_nonmcast := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_nonmcast
                cache_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_eq
                cache_fields := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.cache_fields
                cache_failed := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_failed
                nd_cooldown := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nd_cooldown
                owedNs_perm := by rw [hsf.2.2.2.2.2.2.1]; exact inv.owedNs_perm
                nsTimes_bound := by rw [hsf.2.2.2.2.2.2.1]; exact inv.nsTimes_bound
                ns_unheld_le := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.ns_unheld_le
                cache_spaced_le_since := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_spaced_le_since
                retransChangedAt_le := by rw [hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.retransChangedAt_le
                routers_nodup := by rw [hsf.2.2.2.2.2.2.1]; exact inv.routers_nodup
                routers_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.routers_eq
                routers_fields := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.routers_fields
                dests_nodup := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dests_nodup
                dests_nonmcast := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dests_nonmcast
                dest_next_lt := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dest_next_lt
                dests_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dests_eq
                vars_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.vars_eq
                mtu_bounds := by rw [hsf.2.2.2.2.2.2.1]; exact inv.mtu_bounds
                retrans_bounds := by rw [hsf.2.2.2.2.2.2.1]; exact inv.retrans_bounds
                reachable_bounds := by rw [hsf.2.2.2.2.2.2.1]; exact inv.reachable_bounds
                enabled_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.enabled_eq
                enabled_inv := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.enabled_inv
                rs_len := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_len
                rs_last := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_last
                rs_solicit_at := by rw [hsf.2.2.2.2.2.2.1]; exact inv.rs_solicit_at
                due_bound := by
                  obtain ⟨h1, h2, h3, h4⟩ := inv.due_bound
                  exact ⟨by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.1]; exact h1,
                         by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.1]; exact h2,
                         by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.1]; exact h3,
                         by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.1]; exact h4⟩ }
          have hs1_now : s1.now = s.now := by rw [hs1_eq]
          have ⟨hkle1, hrem1⟩ := nat_sub_sub_one hs1_len hk hm
          obtain ⟨s', hs', hs'_eq, inv'⟩ := ih s1 k hinv1 hkle1 hrem1
          refine ⟨s', ?_, by rw [hs'_eq, hs1_eq], inv'⟩
          refine Eq.trans (congrArg (· >>= _) hexp_eq) ?_
          rw [bind_tc_ok]
          change (if expired = true then do let (_, self1) ← Link.pop_owed Mem s k; discovery.Link.resolve_owed_na_loop Mem self1 s.now dst en.link 8#usize k else _) = _
          rw [hexp_b, ite_eq_left_of_eq_true _ _ (eq_true rfl), hpop, bind_tc_ok]
          change discovery.Link.resolve_owed_na_loop Mem s1 s.now dst en.link 8#usize k = _
          rw [← hs1_now]; exact hs'
        | false =>
          let out' : ndwire.NdOut := { out with «to» := en.link, anycast_at := w, target_link := .Known }
          obtain ⟨s2, hs2, hs2v⟩ := LinkStationSend.ok_of_spec
            (Slice.update_spec s.owed.to_slice idx (Owed.Nd out') (by simp [Slice.length, Array.val_to_slice, owed_len_8]; omega))
          obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
          have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
          let s1 : ArrayLink := { s with owed := arrayMutBack s.owed s2 }
          have hs1_len_eq : s1.owed_len = s.owed_len := rfl
          have hs1_val : s1.owed.val = s.owed.val.set ((s.owed_start.val + k.val) % 8) (Owed.Nd out') := by
            have hpl : s2.val = s.owed.val.set idx.val (Owed.Nd out') := by
              rw [hs2v, slice_set_val, Array.val_to_slice]
            change (arrayMutBack s.owed s2).val = _
            rw [arrayMutBack_val s.owed s2 (by rw [hpl, List.length_set, owed_len_8]; rfl), hpl, hidxv]
          have hs1_ring : ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8 =
              (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++
                Owed.Nd out' :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
            change ringElems s1.owed.val s.owed_start.val s.owed_len.val 8 = _
            rw [hs1_val, ringElems_set_at _ _ _ _ _ _ (owed_len_8 s) hs hlen (by omega)]
            conv_lhs => rw [hsplit_r]
            have htl : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val).length = k.val := by
              rw [List.length_take, hrl]; omega
            rw [List.set_append, ite_eq_right (by omega : ¬ k.val < ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val).length),
                htl, Nat.sub_self, List.set_cons_zero]
          have harps1 : owedArps (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
              owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
            rw [hs1_ring]; conv_rhs => rw [hsplit_r]
            rw [owedArps_append, owedArps_append]; simp [owedArps, List.filterMap_cons]
          have hnds1 : owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
              owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val) ++
                out' :: owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1)) := by
            rw [hs1_ring, owedNds_append]; simp [owedNds, List.filterMap_cons]
          have hunres1 : unresolvedCount (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) ≤
              unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
            rw [hs1_ring]; conv_rhs => rw [hsplit_r]
            rw [unresolvedCount_append, unresolvedCount_append]
            unfold unresolvedCount; rw [List.countP_cons, List.countP_cons]
            cases htl : out.target_link <;> simp [out', htl]
          have hinv1 : StateInv c s1 q := by
            obtain ⟨dropped, live, hperm, hdrop_inv, hlive⟩ := inv.owed_nd_rel
            rw [hnds_split] at hlive
            obtain ⟨l1, sol, l2, rfl, hl1, hrel_sol, hl2⟩ := list_forall2_split_mid hlive
            obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrel_sol
            have hrel' : NdNaRel c q s.address out' sol := by
              refine ⟨h1, h2, h3, h4, ?_, by simpa [out', hw_eq] using h6⟩
              dsimp only [out']
              split_ifs with hmcast
              · exfalso
                have hdst_rep : ip6Of dst = (_root_.Link.Nd.Host.naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target
                    (q.nd.own.any fun o => o.address == sol.target && o.anycast) false true).destination := by
                  rw [← hdeq]; exact h3
                have hcb := inv.cache_eq (ip6Of dst)
                rw [hcache] at hcb
                cases hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of dst)) with
                | none => rw [hf] at hcb; simp at hcb
                | some nb =>
                  have hmem := List.mem_of_find?_eq_some hf
                  have hp := List.find?_some hf
                  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
                  have hmc_f := isMulticast_ip6Of_false nb.address (inv.cache_nonmcast nb hmem hp.1)
                  rw [hp.2, hdst_rep] at hmc_f
                  rw [hmc_f] at hmcast; cases hmcast
              · intro en' hen' _
                have hdst_rep : ip6Of dst = (_root_.Link.Nd.Host.naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target
                    (q.nd.own.any fun o => o.address == sol.target && o.anycast) false true).destination := by
                  rw [← hdeq]; exact h3
                rw [← hdst_rep, hcache] at hen'
                cases hen'
                exact hre_link
            have hlive1 : List.Forall₂ (NdNaRel c q s.address)
                (owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8)) (l1 ++ sol :: l2) := by
              rw [hnds1]
              exact list_forall2_append hl1 (List.Forall₂.cons hrel' hl2)
            exact { inv with
              owed_arp_rel := by rw [harps1]; exact inv.owed_arp_rel
              owed_nd_rel := ⟨dropped, l1 ++ sol :: l2, hperm, hdrop_inv, hlive1⟩ }
          have ⟨hk1le, hk1rem⟩ := nat_sub_succ hk1e hk hm
          rw [← hs1_len_eq] at hk1le hk1rem
          obtain ⟨s', hs', hs'_eq, inv'⟩ := ih s1 k1 hinv1 hk1le hk1rem
          refine ⟨s', ?_, by rw [hs'_eq], inv'⟩
          refine Eq.trans (congrArg (· >>= _) hexp_eq) ?_
          rw [bind_tc_ok]
          have hout_eq : { out with destination := dst, «to» := en.link, anycast_at := w, target_link := .Known } = out' := by
            simp [out', hdeq]
          change (if expired = true then _ else do
            let (s1_, as_mut_back) ← Array.Insts.CoreConvertAsMutSlice.as_mut s.owed
            let s2_ ← Slice.update s1_ idx (Owed.Nd { out with destination := dst, «to» := en.link, anycast_at := w, target_link := .Known })
            let k1_ ← k + 1#usize
            discovery.Link.resolve_owed_na_loop Mem { s with owed := as_mut_back s2_ } s.now dst en.link 8#usize k1_) = _
          rw [hexp_b, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), array_as_mut_eq, bind_tc_ok, hout_eq]
          change (do
            let s2_ ← Slice.update s.owed.to_slice idx (Owed.Nd out')
            let k1_ ← k + 1#usize
            discovery.Link.resolve_owed_na_loop Mem { s with owed := arrayMutBack s.owed s2_ } s.now dst en.link 8#usize k1_) = _
          rw [hs2, bind_tc_ok, hk1, bind_tc_ok]; exact hs'
      · simp only [hdeq, ↓reduceIte]
        obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
        obtain ⟨s', hs', hs'_eq, inv'⟩ := ih s k1 inv (by omega) (by omega)
        exact ⟨s', by simp only [hk1, Std.bind_ok, hs'], hs'_eq, inv'⟩

theorem resolve_owed_na_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (dst : U128) (en : nd.Entry)
    (hcache : en.reach ≠ .Incomplete → dst ≠ nd.ALL_NODES → q.nd.cache (ip6Of dst) = some (readEntry en)) :
    ∃ s', discovery.Link.resolve_owed_na Mem s s.now dst en = ok s' ∧
      s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
      StateInv c s' q := by
  unfold discovery.Link.resolve_owed_na
  by_cases hinc : en.reach = .Incomplete
  · refine ⟨s, ?_, rfl, inv⟩
    simp [hinc]
  · have hmatch : (match en.reach with
        | nd.Reach.Incomplete => ok true | nd.Reach.Reachable => ok false | nd.Reach.Stale => ok false
        | nd.Reach.Delay => ok false | nd.Reach.Probe => ok false) = ok false := by
      cases h : en.reach <;> simp [h] at hinc ⊢
    by_cases hskip : s.owed_len = 0#usize ∨ dst = nd.ALL_NODES
    · refine ⟨s, ?_, rfl, inv⟩
      refine Eq.trans (congrArg (· >>= _) hmatch) ?_
      rcases hskip with h0 | hall
      · simp [h0]
      · simp [hall]
    · have hne1 : s.owed_len ≠ 0#usize := fun h => hskip (Or.inl h)
      have hne2 : dst ≠ nd.ALL_NODES := fun h => hskip (Or.inr h)
      obtain ⟨s', hs', hs'_eq, inv'⟩ :=
        resolve_owed_na_loop_spec dst en hne2 hinc (hcache hinc hne2)
          s.owed_len.val s 0#usize inv (Nat.zero_le _) (by simp)
      refine ⟨s', ?_, hs'_eq, inv'⟩
      refine Eq.trans (congrArg (· >>= _) hmatch) ?_
      have hlen8 : s.owed.to_slice.len = 8#usize := by
        apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
      simp [hne1, hne2, mem_owed_ref, array_as_ref_eq, hlen8, hs']

/-! ## Part 3: ND state transitions and API calls -/

/-! ### `next_due` -/

theorem next_due_loop0_spec (sl : Slice nd.Own) (hlen : sl.val.length ≤ 4) :
    ∀ (k : Nat) (due : U64) (at' : Usize), sl.val.length - at'.val = k → at'.val ≤ sl.val.length →
      ∃ d, discovery.Link.next_due_loop0 due sl at' = ok d ∧
        d.val ≤ due.val ∧
        (∀ j, at'.val ≤ j → j < sl.val.length → ∀ o, sl.val[j]? = some o → o.state = .Tentative →
          d.val ≤ o.deadline.val) ∧
        (d = due ∨ ∃ j, at'.val ≤ j ∧ j < sl.val.length ∧ ∃ o, sl.val[j]? = some o ∧
          o.state = .Tentative ∧ d = o.deadline) := by
  intro k
  induction k with
  | zero =>
    intro due at' hk hle
    rw [discovery.Link.next_due_loop0.eq_1]
    have hsl : sl.len.val = sl.val.length := by simp [Slice.len, Slice.length]
    have hnot : ¬ (at' < sl.len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨due, rfl, le_refl _, fun j h1 h2 => by omega, Or.inl rfl⟩
  | succ k ih =>
    intro due at' hk hle
    rw [discovery.Link.next_due_loop0.eq_1]
    have hsl : sl.len.val = sl.val.length := by simp [Slice.len, Slice.length]
    have hlt : at' < sl.len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat_lt : at'.val < sl.val.length := by omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl at' (by simp [Slice.length]; omega))
    rw [ho, Std.bind_ok]
    have hget : sl.val[at'.val]? = some o := by rw [List.getElem?_eq_getElem hat_lt, hov]
    have h1v : (1#usize).val = 1 := rfl
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hat1e : at1.val = at'.val + 1 := by rw [hat1v, h1v]
    have hb_eq : (match o.state with
        | nd.OwnState.Tentative => ok true
        | nd.OwnState.Assigned => ok false
        | nd.OwnState.Duplicate => ok false) = ok (decide (o.state = .Tentative)) := by
      cases o.state <;> rfl
    have hstep : ∃ due1 : U64,
        (if (decide (o.state = .Tentative) && decide (o.deadline < due)) = true then ok o.deadline else ok due) = ok due1 ∧
        due1.val ≤ due.val ∧
        (o.state = .Tentative → due1.val ≤ o.deadline.val) ∧
        (due1 = due ∨ (o.state = .Tentative ∧ due1 = o.deadline)) := by
      by_cases ht : o.state = .Tentative
      · simp only [ht, decide_true, Bool.true_and]
        by_cases hdl : o.deadline < due
        · simp only [hdl, decide_true, ↓reduceIte]
          exact ⟨o.deadline, rfl, by scalar_tac, fun _ => le_refl _, Or.inr ⟨trivial, rfl⟩⟩
        · simp only [hdl, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨due, rfl, le_refl _, fun _ => by scalar_tac, Or.inl rfl⟩
      · simp only [ht, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨due, rfl, le_refl _, fun h => False.elim h, Or.inl rfl⟩
    obtain ⟨due1, hdue1, hle1, hdl1, hcase1⟩ := hstep
    obtain ⟨d, hd, hd_le, hd_all, hd_wit⟩ := ih due1 at1 (by omega) (by omega)
    refine ⟨d, ?_, by omega, fun j hj1 hj2 o' ho' ht => ?_, ?_⟩
    · refine Eq.trans (congrArg (· >>= _) hb_eq) ?_
      rw [bind_tc_ok]
      refine Eq.trans (congrArg (· >>= _) hdue1) ?_
      simp only [bind_tc_ok, Std.bind_ok, hat1, hd]
    · by_cases hj : j = at'.val
      · subst hj; rw [hget] at ho'; cases ho'; exact Nat.le_trans hd_le (hdl1 ht)
      · exact hd_all j (by omega) hj2 o' ho' ht
    · rcases hd_wit with rfl | ⟨j, hj1, hj2, o', ho', ht, rfl⟩
      · rcases hcase1 with rfl | ⟨ht, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨at'.val, le_refl _, hat_lt, o, hget, ht, rfl⟩
      · exact Or.inr ⟨j, by omega, hj2, o', ho', ht, rfl⟩

theorem ns_ready_at_spec (s : ArrayLink) (ns_spaced_from : When) :
    ∃ r, discovery.Link.ns_ready_at Mem s ns_spaced_from = ok r ∧
      r.val = whenReady ns_spaced_from s.nd.retrans_ms.val := by
  unfold discovery.Link.ns_ready_at
  obtain ⟨r, hr, hrv⟩ := when_ready_at_spec ns_spaced_from s.nd.retrans_ms
  exact ⟨r, hr, by cases h : ns_spaced_from <;> simpa [whenReady, h] using hrv⟩

theorem next_due_loop1_spec (s : ArrayLink) :
    ∀ (k : Nat) (due : U64) (place : Usize), 8 - place.val = k → place.val ≤ 8 →
      ∃ d, discovery.Link.next_due_loop1 Mem
        s.medium s.address s.addresses s.addresses_len s.ipv4_broadcasts s.neighbours s.keep_ms
        s.nd.own s.nd.own_len s.nd.cache s.nd.routers
        s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms
        s.nd.cur_hop_limit s.nd.link_mtu s.nd.dad_transmits
        s.nd.loopback s.nd.solicitations s.nd.solicit_at s.nd.seed
        s.nd.generation s.nd.dests s.nd.enabled s.nd.enabled_at
        s.nd.rs_delay s.nd.last_rs s.nd.ns_unheld s.nd.dest_next
        s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start
        s.owed_up_len s.now s.due s.unheld_since s.arp_due due s.nd.cache.to_slice place = ok d ∧
      d.val ≤ due.val ∧
      (∀ j, place.val ≤ j → j < 8 → ∀ n, s.nd.cache.val[j]? = some n → n.address ≠ 0#u128 →
        d.val ≤ n.deadline.val ∧
        (n.want_ns ≠ .Nothing →
          d.val ≤ activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val))) ∧
      (d = due ∨ ∃ j, place.val ≤ j ∧ j < 8 ∧ ∃ n, s.nd.cache.val[j]? = some n ∧ n.address ≠ 0#u128 ∧
        (d = n.deadline ∨ (n.want_ns ≠ .Nothing ∧
          d.val = activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val)))) := by
  intro k
  induction k with
  | zero =>
    intro due place hk hle
    rw [discovery.Link.next_due_loop1.eq_1]
    have hlen8 : s.nd.cache.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
    rw [hlen8]
    have hnot : ¬ (place < 8#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨due, rfl, le_refl _, fun j h1 h2 => by omega, Or.inl rfl⟩
  | succ k ih =>
    intro due place hk hle
    rw [discovery.Link.next_due_loop1.eq_1]
    have hlen8 : s.nd.cache.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
    rw [hlen8]
    have hlt : place < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hpl8 : place.val < s.nd.cache.val.length := by rw [cache_len_8]; omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
    rw [hn, Std.bind_ok]
    have hget : s.nd.cache.val[place.val]? = some n := by
      rw [List.getElem?_eq_getElem hpl8]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    have h1v : (1#usize).val = 1 := rfl
    obtain ⟨p1, hp1, hp1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
    have hp1e : p1.val = place.val + 1 := by rw [hp1v, h1v]
    have hstep : ∃ due1 : U64,
        (if n.address != 0#u128 then do
          let due2 ← if n.deadline < due then ok n.deadline else ok due
          let b ← match n.want_ns with
            | nd.Solicit.Nothing => ok true | nd.Solicit.Multicast => ok false | nd.Solicit.Unicast => ok false
          if b then ok due2
          else do
            let i24 ← discovery.Link.ns_ready_at Mem s n.ns_spaced_from
            let ready ← discovery.active_at i24
            if ready < due2 then ok ready else ok due2
        else ok due) = ok due1 ∧
        due1.val ≤ due.val ∧
        (n.address ≠ 0#u128 →
          due1.val ≤ n.deadline.val ∧
          (n.want_ns ≠ .Nothing →
            due1.val ≤ activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val))) ∧
        (due1 = due ∨ (n.address ≠ 0#u128 ∧
          (due1 = n.deadline ∨ (n.want_ns ≠ .Nothing ∧
            due1.val = activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val))))) := by
      by_cases hnz : n.address ≠ 0#u128
      · have hnzb : (n.address != 0#u128) = true := bne_iff_ne.mpr hnz
        rw [ite_eq_left_of_eq_true _ _ (eq_true hnzb)]
        have hdue2 : ∃ due2 : U64, (if n.deadline < due then ok n.deadline else ok due) = ok due2 ∧
            due2.val ≤ due.val ∧ due2.val ≤ n.deadline.val ∧ (due2 = due ∨ due2 = n.deadline) := by
          by_cases hdl : n.deadline < due
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hdl)]
            exact ⟨n.deadline, rfl, by scalar_tac, le_refl _, Or.inr rfl⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hdl)]
            exact ⟨due, rfl, le_refl _, by scalar_tac, Or.inl rfl⟩
        obtain ⟨due2, hdue2_eq, hle2_d, hle2_n, hcase2⟩ := hdue2
        rw [hdue2_eq, Std.bind_ok]
        cases hwn : n.want_ns with
        | Nothing =>
          simp only [Std.bind_ok, ↓reduceIte]
          exact ⟨due2, rfl, hle2_d, fun _ => ⟨hle2_n, fun h => absurd rfl h⟩,
            hcase2.imp id (fun h => ⟨hnz, Or.inl h⟩)⟩
        | Multicast | Unicast =>
          simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨r, hr, hrv⟩ := ns_ready_at_spec s n.ns_spaced_from
          obtain ⟨ready, hready, hreadyv, _⟩ := active_at_val r
          rw [hr, Std.bind_ok, hready, Std.bind_ok]
          have hrv_act : ready.val = activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val) := by
            unfold activeAt; rw [hreadyv, hrv]
          by_cases hrlt : ready < due2
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hrlt)]
            exact ⟨ready, rfl, by scalar_tac, fun _ => ⟨by scalar_tac, fun _ => by omega⟩,
              Or.inr ⟨hnz, Or.inr ⟨by simp [hwn], hrv_act⟩⟩⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hrlt)]
            have hle_rd : due2.val ≤ ready.val := by scalar_tac
            exact ⟨due2, rfl, hle2_d, fun _ => ⟨hle2_n, fun _ => by omega⟩,
              hcase2.imp id (fun h => ⟨hnz, Or.inl h⟩)⟩
      · have hnzb : ¬ ((n.address != 0#u128) = true) := by simp [hnz]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnzb)]
        exact ⟨due, rfl, le_refl _, fun h => absurd h hnz, Or.inl rfl⟩
    obtain ⟨due1, hdue1, hle1, hbound1, hcase1⟩ := hstep
    obtain ⟨d, hd, hd_le, hd_all, hd_wit⟩ := ih due1 p1 (by omega) (by omega)
    refine ⟨d, ?_, by omega, fun j hj1 hj2 n' hn' hnz => ?_, ?_⟩
    · refine Eq.trans (congrArg (· >>= _) hdue1) ?_
      simp [hp1, hd]
    · by_cases hj : j = place.val
      · subst hj; rw [hget] at hn'; cases hn'
        obtain ⟨hb1, hb2⟩ := hbound1 hnz
        exact ⟨by omega, fun hwn => Nat.le_trans hd_le (hb2 hwn)⟩
      · exact hd_all j (by omega) hj2 n' hn' hnz
    · rcases hd_wit with rfl | ⟨j, hj1, hj2, n', hn', hnz, hwc⟩
      · rcases hcase1 with rfl | ⟨hnz, hwc⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨place.val, le_refl _, by omega, n, hget, hnz, hwc⟩
      · exact Or.inr ⟨j, by omega, hj2, n', hn', hnz, hwc⟩

theorem next_due_loop2_spec (sl : Slice nd.Router6) (hlen : sl.val.length = 2) :
    ∀ (k : Nat) (due : U64) (r : Usize), 2 - r.val = k → r.val ≤ 2 →
      ∃ d, discovery.Link.next_due_loop2 due sl r = ok d ∧
        d.val ≤ due.val ∧
        (∀ j, r.val ≤ j → j < 2 → ∀ rt, sl.val[j]? = some rt → rt.address ≠ 0#u128 → d.val ≤ rt.until.val) ∧
        (d = due ∨ ∃ j, r.val ≤ j ∧ j < 2 ∧ ∃ rt, sl.val[j]? = some rt ∧ rt.address ≠ 0#u128 ∧ d = rt.until) := by
  intro k
  induction k with
  | zero =>
    intro due r hk hle
    rw [discovery.Link.next_due_loop2.eq_1]
    have hsl : sl.len.val = 2 := by simp [Slice.len, Slice.length, hlen]
    have hnot : ¬ (r < sl.len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨due, rfl, le_refl _, fun j h1 h2 => by omega, Or.inl rfl⟩
  | succ k ih =>
    intro due r hk hle
    rw [discovery.Link.next_due_loop2.eq_1]
    have hsl : sl.len.val = 2 := by simp [Slice.len, Slice.length, hlen]
    have hlt : r < sl.len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hr2 : r.val < sl.val.length := by omega
    obtain ⟨rt, hrt, hrtv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl r (by simp [Slice.length]; omega))
    rw [hrt, Std.bind_ok]
    have hget : sl.val[r.val]? = some rt := by rw [List.getElem?_eq_getElem hr2, hrtv]
    have h1v : (1#usize).val = 1 := rfl
    obtain ⟨r1, hr1, hr1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := r) (y := 1#usize) (by scalar_tac))
    have hr1e : r1.val = r.val + 1 := by rw [hr1v, h1v]
    by_cases hcond : ((rt.address != 0#u128) && (rt.until < due)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), Std.bind_ok, hr1, Std.bind_ok]
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
      obtain ⟨d, hd, hd_le, hd_all, hd_wit⟩ := ih rt.until r1 (by omega) (by omega)
      refine ⟨d, hd, by scalar_tac, fun j hj1 hj2 rt' hrt' hnz => ?_, ?_⟩
      · by_cases hj : j = r.val
        · subst hj; rw [hget] at hrt'; cases hrt'; exact hd_le
        · exact hd_all j (by omega) hj2 rt' hrt' hnz
      · rcases hd_wit with rfl | ⟨j, hj1, hj2, rt', hrt', hnz, rfl⟩
        · exact Or.inr ⟨r.val, le_refl _, by omega, rt, hget, hcond.1, rfl⟩
        · exact Or.inr ⟨j, by omega, hj2, rt', hrt', hnz, rfl⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), Std.bind_ok, hr1, Std.bind_ok]
      obtain ⟨d, hd, hd_le, hd_all, hd_wit⟩ := ih due r1 (by omega) (by omega)
      refine ⟨d, hd, hd_le, fun j hj1 hj2 rt' hrt' hnz => ?_, ?_⟩
      · by_cases hj : j = r.val
        · subst hj; rw [hget] at hrt'; cases hrt'
          have hge : ¬ (rt.until < due) := fun hc => hcond (by simp [hnz, hc])
          have : due.val ≤ rt.until.val := by scalar_tac
          omega
        · exact hd_all j (by omega) hj2 rt' hrt' hnz
      · rcases hd_wit with rfl | ⟨j, hj1, hj2, rt', hrt', hnz, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j, by omega, hj2, rt', hrt', hnz, rfl⟩

/-- Exact minimum and `dueBound` characterization of `discovery.Link.next_due`. -/
theorem next_due_spec (s : ArrayLink) (hown : s.nd.own_len.val ≤ 4) :
    ∃ d, discovery.Link.next_due Mem s = ok d ∧
      dueBound { s with due := d } ∧
      (d = s.nd.solicit_at ∨
        (∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧ o.state = .Tentative ∧ d = o.deadline) ∨
        (∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧
          (d = n.deadline ∨ (n.want_ns ≠ .Nothing ∧
            d.val = activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val)))) ∨
        (∃ r ∈ s.nd.routers.val, r.address ≠ 0#u128 ∧ d = r.until)) := by
  unfold discovery.Link.next_due
  obtain ⟨sl, hsl, hsl_val, hsl_len'⟩ := owned_spec s.nd hown
  have hsl_len : sl.val.length = s.nd.own_len.val := by
    rw [hsl_val, List.length_take, own_len_4]; omega
  rw [hsl, Std.bind_ok]
  obtain ⟨d0, hd0, hd0_le, hd0_all, hd0_wit⟩ :=
    next_due_loop0_spec sl (by omega) sl.val.length s.nd.solicit_at 0#usize (by simp) (Nat.zero_le _)
  rw [hd0, Std.bind_ok, mem_cache_ref, Std.bind_ok]
  obtain ⟨d1, hd1, hd1_le, hd1_all, hd1_wit⟩ :=
    next_due_loop1_spec s 8 d0 0#usize (by decide) (by decide)
  rw [hd1, Std.bind_ok, mem_routers_ref, Std.bind_ok]
  obtain ⟨d2, hd2, hd2_le, hd2_all, hd2_wit⟩ :=
    next_due_loop2_spec s.nd.routers.to_slice (by simp [Array.val_to_slice, routers_len_2]) 2 d1 0#usize (by decide) (by decide)
  rw [hd2]
  refine ⟨d2, rfl, ⟨by dsimp only; omega, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi o ho ht
    dsimp only at hi ho ⊢
    have hget : sl.val[i]? = some o := by rw [hsl_val, List.getElem?_take_of_lt hi, ho]
    exact Nat.le_trans (Nat.le_trans hd2_le hd1_le) (hd0_all i (Nat.zero_le _) (by omega) o hget ht)
  · intro n hn hnz
    dsimp only at hn ⊢
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
    obtain ⟨h1, h2⟩ := hd1_all j (Nat.zero_le _) hj8 _ (List.getElem?_eq_getElem hj) hnz
    exact ⟨by omega, fun hwn => Nat.le_trans hd2_le (h2 hwn)⟩
  · intro r hr hnz
    dsimp only at hr ⊢
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have hj2 : j < 2 := by rw [routers_len_2] at hj; exact hj
    exact hd2_all j (Nat.zero_le _) hj2 _ (by simp [Array.val_to_slice, List.getElem?_eq_getElem hj]) hnz
  · rcases hd2_wit with rfl | ⟨j, -, hj2, rt, hrt, hnz, rfl⟩
    · rcases hd1_wit with rfl | ⟨j, -, hj8, n, hn, hnz, hwc⟩
      · rcases hd0_wit with rfl | ⟨j, -, hjl, o, ho, ht, rfl⟩
        · exact Or.inl rfl
        · rw [hsl_val, List.getElem?_take_of_lt (by omega)] at ho
          exact Or.inr (Or.inl ⟨j, by omega, o, ho, ht, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨n, List.mem_of_getElem? hn, hnz, hwc⟩))
    · simp only [Array.val_to_slice] at hrt
      exact Or.inr (Or.inr (Or.inr ⟨rt, List.mem_of_getElem? hrt, hnz, rfl⟩))

/-- `next_due = U64.MAX` iff there are no active timers (no tentative own, no active/reachable cache
entry, no `want_ns ≠ Nothing`, no router, and `solicit_at = U64.MAX`). -/
theorem next_due_eq_max_iff {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {d : U64} (hd : discovery.Link.next_due Mem s = ok d) :
    d = core.num.U64.MAX ↔
      s.nd.solicit_at = core.num.U64.MAX ∧
      (∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.state ≠ .Tentative) ∧
      (∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.entry.reach = .Stale ∧ n.want_ns = .Nothing) ∧
      (∀ r ∈ s.nd.routers.val, r.address = 0#u128) := by
  obtain ⟨d', hd', hdb, hwit⟩ := next_due_spec s inv.own_len_le
  rw [hd, ok.injEq] at hd'; subst hd'
  have hmax : (core.num.U64.MAX : U64).val = U64.max := u64_max_val
  have hact_lt : ∀ x, activeAt x < U64.max := fun x => by unfold activeAt; have := u64_max_nat; omega
  constructor
  · intro heq
    subst heq
    obtain ⟨h1, h2, h3, h4⟩ := hdb
    dsimp only at h1 h2 h3 h4
    rw [hmax] at h1
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply UScalar.eq_of_val_eq
      have := s.nd.solicit_at.hBounds; have := u64_max_nat; simp [UScalarTy.numBits] at *
      omega
    · intro i hi o ho ht
      have hdl_le := h2 i hi o ho ht
      rw [hmax] at hdl_le
      have hdad := inv.own_dad_inv i hi o ho ht
      have hdl_lt : o.deadline.val < U64.max := by
        by_cases hs0 : o.dad.sent.val = 0
        · rw [(hdad.2.2.2.1 hs0).2]; exact hact_lt _
        · have hs1 : o.dad.sent.val = 1 := by omega
          rw [(hdad.2.2.2.2 hs1).2.2]; exact hact_lt _
      omega
    · intro n hn hnz
      obtain ⟨hnl, hnw⟩ := h3 n hn hnz
      rw [hmax] at hnl
      have hcf := inv.cache_fields n hn hnz
      have hwn : n.want_ns = .Nothing := by
        by_contra hne
        have hle := hnw hne
        rw [hmax] at hle
        have := hact_lt (whenReady n.ns_spaced_from s.nd.retrans_ms.val)
        omega
      refine ⟨?_, hwn⟩
      cases hfl : n.failed with
      | true =>
        have := (inv.cache_failed n hn hnz hfl).2.2
        omega
      | false =>
        have hdl_eq := hcf.2.2.2.2.2.2.2.2.1 hfl
        rw [hdl_eq] at hnl
        cases hrc : n.entry.reach with
        | Stale => rfl
        | Reachable =>
          simp [cacheDeadline, hrc] at hnl
          have := hact_lt (n.since.val + s.nd.reachable_ms.val); omega
        | Delay =>
          simp [cacheDeadline, hrc] at hnl
          have := hact_lt (n.since.val + 5000); omega
        | Incomplete | Probe =>
          simp [cacheDeadline, hrc, hwn] at hnl
          have := hact_lt (n.since.val + s.nd.retrans_ms.val); omega
    · intro r hr
      by_contra hnz
      have hrf := (inv.routers_fields r hr hnz).2
      have hru := h4 r hr hnz
      rw [hmax] at hru
      have := hact_lt (r.since.val + r.lifetime_ms.val)
      omega
  · rintro ⟨hsol, hown, hcache, hrt⟩
    rcases hwit with rfl | ⟨i, hi, o, ho, ht, rfl⟩ | ⟨n, hn, hnz, hwc⟩ | ⟨r, hr, hnz, rfl⟩
    · exact hsol
    · exact absurd ht (hown i hi o ho)
    · obtain ⟨hst, hwn⟩ := hcache n hn hnz
      rcases hwc with rfl | ⟨hne, _⟩
      · have hcf := inv.cache_fields n hn hnz
        have hfl : n.failed = false := by
          cases hf : n.failed
          · rfl
          · have := (inv.cache_failed n hn hnz hf).1; rw [hst] at this; cases this
        have hdl := hcf.2.2.2.2.2.2.2.2.1 hfl
        simp only [cacheDeadline, hst] at hdl
        exact UScalar.eq_of_val_eq (hdl.trans hmax.symm)
      · exact absurd hwn hne
    · exact absurd (hrt r hr) hnz

/-! ### `remove_router`, `found_duplicate`, `refresh_deadlines`, `router_place`, `router_victim`, `router_lifetime` -/

theorem remove_router_loop_spec (router : U128) :
    ∀ (k : Nat) (sl : Slice nd.Router6) (removed : U64) (at' : Usize),
      sl.val.length = 2 → 2 - at'.val = k → at'.val ≤ 2 → removed.val ≤ at'.val →
      ∃ sl' rem', discovery.Link.remove_router_loop router sl removed at' = ok (sl', rem') ∧
        sl'.val.length = 2 ∧
        (∀ j < 2, sl'.val[j]? =
          if at'.val ≤ j then (sl.val[j]?).map (fun r => if r.address = router then nd.NO_ROUTER6 else r)
          else sl.val[j]?) := by
  intro k
  induction k with
  | zero =>
    intro sl removed at' hsl hk hle hrem
    rw [discovery.Link.remove_router_loop.eq_1]
    have hlen2 : sl.len = 2#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, hsl]
    rw [hlen2]
    have hnot : ¬ (at' < 2#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    refine ⟨sl, removed, rfl, hsl, fun j hj => ?_⟩
    have hge : ¬ (at'.val ≤ j) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
  | succ k ih =>
    intro sl removed at' hsl hk hle hrem
    rw [discovery.Link.remove_router_loop.eq_1]
    have hlen2 : sl.len = 2#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, hsl]
    rw [hlen2]
    have hlt : at' < 2#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat2 : at'.val < sl.val.length := by omega
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl at' (by simp [Slice.length]; omega))
    rw [hr, Std.bind_ok]
    have hget : sl.val[at'.val]? = some r := by rw [List.getElem?_eq_getElem hat2, hrv]
    have h1v : (1#usize).val = 1 := rfl
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hat1e : at1.val = at'.val + 1 := by rw [hat1v, h1v]
    by_cases heq : r.address = router
    · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
      obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec sl at' nd.NO_ROUTER6 (by simp [Slice.length]; omega))
      obtain ⟨rem1, hrem1, hrem1v⟩ := LinkStationSend.ok_of_spec
        (U64.add_spec (x := removed) (y := 1#u64) (by scalar_tac))
      rw [hsl1, Std.bind_ok, hrem1, Std.bind_ok, hat1, Std.bind_ok]
      have hsl1_val : sl1.val = sl.val.set at'.val nd.NO_ROUTER6 := by rw [hsl1v, slice_set_val]
      have hsl1_len : sl1.val.length = 2 := by rw [hsl1_val, List.length_set, hsl]
      obtain ⟨sl', rem', hres, hsl'_len, hgets⟩ := ih sl1 rem1 at1 hsl1_len (by omega) (by omega) (by scalar_tac)
      refine ⟨sl', rem', hres, hsl'_len, fun j hj => ?_⟩
      rw [hgets j hj]
      by_cases hjeq : j = at'.val
      · subst hjeq
        have hnot1 : ¬ (at1.val ≤ at'.val) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_left_of_eq_true _ _ (eq_true (le_refl _)),
            hsl1_val, List.getElem?_set_self hat2, hget]
        simp [heq]
      · by_cases hjgt : at'.val ≤ j
        · have hge1 : at1.val ≤ j := by omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hge1), ite_eq_left_of_eq_true _ _ (eq_true hjgt),
              hsl1_val, List.getElem?_set_ne (Ne.symm hjeq)]
        · have hlt1 : ¬ (at1.val ≤ j) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hlt1), ite_eq_right_of_eq_false _ _ (eq_false hjgt),
              hsl1_val, List.getElem?_set_ne (Ne.symm hjeq)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false heq), hat1, Std.bind_ok]
      obtain ⟨sl', rem', hres, hsl'_len, hgets⟩ := ih sl removed at1 hsl (by omega) (by omega) (by omega)
      refine ⟨sl', rem', hres, hsl'_len, fun j hj => ?_⟩
      rw [hgets j hj]
      by_cases hjeq : j = at'.val
      · subst hjeq
        have hnot1 : ¬ (at1.val ≤ at'.val) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_left_of_eq_true _ _ (eq_true (le_refl _)), hget]
        simp [heq]
      · by_cases hjgt : at'.val ≤ j
        · have hge1 : at1.val ≤ j := by omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hge1), ite_eq_left_of_eq_true _ _ (eq_true hjgt)]
        · have hlt1 : ¬ (at1.val ≤ j) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hlt1), ite_eq_right_of_eq_false _ _ (eq_false hjgt)]

theorem routers_find?_remove (l : List nd.Router6) (router : U128) (l' : List nd.Router6)
    (hlen : l.length = 2) (hlen' : l'.length = 2)
    (hgets : ∀ j < 2, l'[j]? = (l[j]?).map (fun r => if r.address = router then nd.NO_ROUTER6 else r))
    (a : _root_.Link.Nd.Ip6) :
    (l'.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map (fun r => r.since.val + r.lifetime_ms.val) =
      if a = ip6Of router then none
      else (l.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map (fun r => r.since.val + r.lifetime_ms.val) := by
  have hmap : l' = l.map (fun r => if r.address = router then nd.NO_ROUTER6 else r) := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 2
    · rw [hgets j hj, List.getElem?_map]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp [hlen]; omega)]
  rw [hmap]
  clear hmap hgets hlen hlen' l'
  have hnr0 : nd.NO_ROUTER6.address = 0#u128 := by simp [nd.NO_ROUTER6]
  induction l with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases ha : a = ip6Of router
    · subst ha
      simp only [↓reduceIte] at ih ⊢
      by_cases hrr : r.address = router
      · simp only [hrr, ↓reduceIte, hnr0, bne_self_eq_false, Bool.false_and, ih, Option.map_none]
      · have hne : ip6Of r.address ≠ ip6Of router := fun e => hrr (ip6Of_inj e)
        simp only [hrr, ↓reduceIte, hne, decide_false, Bool.and_false, ih, Option.map_none]
    · simp only [ha, ↓reduceIte] at ih ⊢
      by_cases hrr : r.address = router
      · have hne : ip6Of router ≠ a := fun e => ha e.symm
        simp only [hrr, ↓reduceIte, hnr0, bne_self_eq_false, Bool.false_and, hne, decide_false, Bool.and_false, ih, Option.map_none]
      · simp only [hrr, ↓reduceIte]
        cases h : (r.address != 0#u128 && decide (ip6Of r.address = a)) <;> simp only [ih, Option.map_some]

/-- Pure spec for `discovery.Link.remove_router` (updating `routers`, `dests`, `generation`,
no overflow because `generation` uses `wrapping_add`). -/
theorem remove_router_spec (s : ArrayLink) (router : U128) :
    ∃ s', discovery.Link.remove_router Mem s router = ok s' ∧
      s' = { s with nd := { s.nd with routers := s'.nd.routers, dests := s'.nd.dests, generation := s'.nd.generation } } ∧
      (∀ j < 2, s'.nd.routers.val[j]? =
        if router = 0#u128 then s.nd.routers.val[j]?
        else (s.nd.routers.val[j]?).map (fun r => if r.address = router then nd.NO_ROUTER6 else r)) ∧
      (∀ j < 8, s'.nd.dests.val[j]? =
        if router = 0#u128 then s.nd.dests.val[j]?
        else (s.nd.dests.val[j]?).map (fun d => if d.hop = router then nd.NO_DEST6 else d)) := by
  unfold discovery.Link.remove_router
  by_cases hz : router = 0#u128
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
    exact ⟨s, rfl, rfl, fun j _ => by simp [hz], fun j _ => by simp [hz]⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
    simp only [mem_routers_mut, array_as_mut_eq, Std.bind_ok]
    obtain ⟨sl', rem', hloop, hsl'_len, hgets_r⟩ :=
      remove_router_loop_spec router 2 s.nd.routers.to_slice 0#u64 0#usize
        (by simp [Array.val_to_slice, routers_len_2]) (by decide) (by decide) (by decide)
    let n0 : ArrayNd := { s.nd with routers := arrayMutBack s.nd.routers sl' }
    obtain ⟨n1, hdrop, hn1_eq, _, hdrop_map⟩ := drop_router_spec n0 router
    let s' : ArrayLink := { s with nd := { n1 with generation := core.num.U64.wrapping_add n1.generation rem' } }
    have hn1_r : n1.routers = arrayMutBack s.nd.routers sl' := by rw [hn1_eq]
    have hr_val : s'.nd.routers.val = sl'.val := by
      change n1.routers.val = sl'.val
      rw [hn1_r, arrayMutBack_val s.nd.routers sl' (by rw [hsl'_len]; rfl)]
    refine ⟨s', ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
    · change (do
        let (routers1, removed) ← discovery.Link.remove_router_loop router s.nd.routers.to_slice 0#u64 0#usize
        let n ← nd.Nd.drop_router Mem { s.nd with routers := arrayMutBack s.nd.routers routers1 } router
        let i ← lift (core.num.U64.wrapping_add n.generation removed)
        ok { s with nd := { n with generation := i } }) = ok s'
      rw [hloop, Std.bind_ok]
      change (do let n ← nd.Nd.drop_router Mem n0 router; let i ← lift (core.num.U64.wrapping_add n.generation rem'); ok { s with nd := { n with generation := i } }) = ok s'
      rw [hdrop, Std.bind_ok]; simp only [lift, bind_tc_ok, Std.bind_ok]; rfl
    · change s' = { s with nd := { s.nd with routers := n1.routers, dests := n1.dests, generation := s'.nd.generation } }
      simp only [s']; congr 1; rw [hn1_eq]
    · simp only [hz, ↓reduceIte, hr_val, hgets_r j hj]
      simp [Array.val_to_slice]
    · simp only [hz, ↓reduceIte]
      change n1.dests.val[j]? = _
      rw [hdrop_map hz, List.getElem?_map]

/-- Pure spec for `discovery.Link.found_duplicate` (marks `own[at']` as `Duplicate` with
`deadline = U64.MAX`, increments `generation` with `wrapping_add`, pushes `AddressReport.Duplicate`). -/
theorem found_duplicate_spec (s : ArrayLink) (at' : Usize) (o : nd.Own)
    (hat : at'.val < 4) (ho : s.nd.own.val[at'.val]? = some o)
    (hup_st : s.owed_up_start.val < 16) (hup_len : s.owed_up_len.val ≤ 16) :
    ∃ s', discovery.Link.found_duplicate Mem s at' = ok s' ∧
      s' = { s with
        nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } ∧
      s'.nd.own.val = s.nd.own.val.set at'.val { o with state := .Duplicate, deadline := core.num.U64.MAX } ∧
      s'.owed_up_len.val ≤ 16 ∧
      (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 16).map readOwedUp =
        _root_.Link.Calls.pushOwedUp (some 16)
          ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 16).map readOwedUp)
          [readOwedUp (OwedUp.Address (.Duplicate o.address false))] := by
  unfold discovery.Link.found_duplicate
  rw [mem_own_ref, Std.bind_ok]
  have hat_len : at'.val < s.nd.own.val.length := by rw [own_len_4]; exact hat
  obtain ⟨o0, ho0, ho0v⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, own_len_4]; exact hat))
  have ho0_eq : o0 = o := by
    have h := List.getElem?_eq_getElem hat_len; rw [ho] at h
    simp only [Array.val_to_slice] at ho0v; rw [ho0v]; exact Option.some.inj h.symm
  obtain ⟨⟨o1, back1⟩, hmut1, ho1v, hback1⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, own_len_4]; exact hat))
  have ho1_eq : o1 = o := by
    simp only [Array.val_to_slice] at ho0v ho1v; rw [ho1v, ← ho0v, ho0_eq]
  rw [ho0_eq] at ho0
  rw [ho1_eq] at hmut1
  rw [ho0, Std.bind_ok, mem_own_mut, array_as_mut_eq, Std.bind_ok]
  let t : Std.Array nd.Own 4#usize := arrayMutBack s.nd.own (back1 { o with state := .Duplicate })
  have ht_val : t.val = s.nd.own.val.set at'.val { o with state := .Duplicate } := by
    have hb : (back1 { o with state := .Duplicate }).val = s.nd.own.val.set at'.val { o with state := .Duplicate } := by
      rw [hback1, slice_set_val, Array.val_to_slice]
    exact (arrayMutBack_val s.nd.own _ (by rw [hb, List.length_set, own_len_4]; rfl)).trans hb
  obtain ⟨⟨o2, back2⟩, hmut2, ho2v, hback2⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec t.to_slice at' (by simp [Slice.length, Array.val_to_slice, t.property]; exact hat))
  have ho2_eq : o2 = { o with state := .Duplicate } := by
    simp only [Array.val_to_slice] at ho2v
    have hget : t.val[at'.val]'(by rw [t.property]; exact hat) = { o with state := .Duplicate } := by
      simp [ht_val]
    exact ho2v.trans hget
  let t1 : Std.Array nd.Own 4#usize := arrayMutBack t (back2 { o2 with deadline := core.num.U64.MAX })
  have ht1_val : t1.val = s.nd.own.val.set at'.val { o with state := .Duplicate, deadline := core.num.U64.MAX } := by
    have hb : (back2 { o2 with deadline := core.num.U64.MAX }).val =
        t.val.set at'.val { o2 with deadline := core.num.U64.MAX } := by
      rw [hback2, slice_set_val, Array.val_to_slice]
    rw [arrayMutBack_val t _ (by rw [hb, List.length_set, t.property]), hb, ht_val, ho2_eq, List.set_set]
  let s0 : ArrayLink := { s with nd := { s.nd with own := t1, generation := core.num.U64.wrapping_add s.nd.generation 1#u64 } }
  obtain ⟨_, s', hs', _, hs'_len, _, hs'_eq, hs'_ring⟩ :=
    owe_up_any_spec s0 (OwedUp.Address (.Duplicate o.address false)) hup_st hup_len
  refine ⟨s', ?_, ?_, ?_, hs'_len, hs'_ring⟩
  · change (do
      let (o1, index_mut_back) ← s.nd.own.to_slice.index_mut_usize at'
      let s2 := index_mut_back { o1 with state := .Duplicate }
      let t_ := arrayMutBack s.nd.own s2
      let (s3, as_mut_back1) ← Mem.coreconvertAsMutSelf_OwnSliceOwnInst.as_mut t_
      let (o2, index_mut_back1) ← s3.index_mut_usize at'
      let g ← lift (core.num.U64.wrapping_add s.nd.generation 1#u64)
      let s4 := index_mut_back1 { o2 with deadline := core.num.U64.MAX }
      let t1_ := as_mut_back1 s4
      let (_, self1) ← Link.owe_up Mem { s with nd := { s.nd with own := t1_, generation := g } } (OwedUp.Address (.Duplicate o.address false))
      ok self1) = ok s'
    rw [hmut1, Std.bind_ok]
    change (do
      let (s3, as_mut_back1) ← Mem.coreconvertAsMutSelf_OwnSliceOwnInst.as_mut t
      let (o2, index_mut_back1) ← s3.index_mut_usize at'
      let g ← lift (core.num.U64.wrapping_add s.nd.generation 1#u64)
      let s4 := index_mut_back1 { o2 with deadline := core.num.U64.MAX }
      let t1_ := as_mut_back1 s4
      let (_, self1) ← Link.owe_up Mem { s with nd := { s.nd with own := t1_, generation := g } } (OwedUp.Address (.Duplicate o.address false))
      ok self1) = ok s'
    rw [mem_own_mut, array_as_mut_eq, Std.bind_ok]
    change (do
      let (o2, index_mut_back1) ← t.to_slice.index_mut_usize at'
      let g ← lift (core.num.U64.wrapping_add s.nd.generation 1#u64)
      let s4 := index_mut_back1 { o2 with deadline := core.num.U64.MAX }
      let t1_ := arrayMutBack t s4
      let (_, self1) ← Link.owe_up Mem { s with nd := { s.nd with own := t1_, generation := g } } (OwedUp.Address (.Duplicate o.address false))
      ok self1) = ok s'
    rw [hmut2, Std.bind_ok]; simp only [lift, bind_tc_ok, Std.bind_ok]
    change (do let (_, self1) ← Link.owe_up Mem s0 (OwedUp.Address (.Duplicate o.address false)); ok self1) = ok s'
    rw [hs', Std.bind_ok]; rfl
  · rw [hs'_eq]
  · have : s'.nd = s0.nd := by rw [hs'_eq]
    rw [this]; exact ht1_val

private theorem bind_pair_ok_nd {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  rw [Std.bind_ok]; rfl

theorem dad_deadline_spec (o : nd.Own) (retrans_ms : U64) :
    ∃ d, discovery.dad_deadline o retrans_ms = ok d ∧ d.val = dadDeadlineVal o retrans_ms := by
  unfold discovery.dad_deadline dadDeadlineVal
  cases hr : o.refused with
  | At t =>
    simp only [lift, Std.bind_ok]
    obtain ⟨dl, hdl, hdlv, -⟩ := active_at_val (core.num.U64.saturating_add t retrans_ms)
    refine ⟨dl, hdl, ?_⟩
    rw [hdlv, u64_saturating_add_val]; unfold activeAt; omega
  | Never =>
    by_cases h0 : o.dad.sent = 0#u32
    · have h0v : o.dad.sent.val = 0 := by rw [h0]; rfl
      simp only [h0, ↓reduceIte, h0v]
      exact ⟨o.deadline, rfl, rfl⟩
    · have h0v : o.dad.sent.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
      simp only [h0, ↓reduceIte, h0v, lift, Std.bind_ok]
      obtain ⟨dl, hdl, hdlv, -⟩ := active_at_val (core.num.U64.saturating_add o.last retrans_ms)
      refine ⟨dl, hdl, ?_⟩
      rw [hdlv, u64_saturating_add_val]; unfold activeAt; omega

theorem refresh_deadlines_loop0_spec (retrans_ms : U64) (own_len : Usize) (hlen : own_len.val ≤ 4) :
    ∀ (k : Nat) (arr : Std.Array nd.Own 4#usize) (at' : Usize),
      own_len.val - at'.val = k → at'.val ≤ own_len.val →
      ∃ arr', discovery.Link.refresh_deadlines_loop0 Mem arr retrans_ms own_len at' = ok arr' ∧
        ∀ j < 4, ∀ o, arr.val[j]? = some o →
          ∃ o', arr'.val[j]? = some o' ∧
            o' = { o with deadline := o'.deadline } ∧
            (at'.val ≤ j ∧ j < own_len.val ∧ o.state = .Tentative →
              o'.deadline.val = dadDeadlineVal o retrans_ms) ∧
            (¬ (at'.val ≤ j ∧ j < own_len.val ∧ o.state = .Tentative) → o' = o) := by
  intro k
  induction k with
  | zero =>
    intro arr at' hk hle
    rw [discovery.Link.refresh_deadlines_loop0.eq_1]
    have hnot : ¬ (at' < own_len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨arr, rfl, fun j hj o ho => ⟨o, ho, rfl, fun h => by omega, fun _ => rfl⟩⟩
  | succ k ih =>
    intro arr at' hk hle
    rw [discovery.Link.refresh_deadlines_loop0.eq_1]
    have hlt : at' < own_len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    simp only [mem_own_ref, array_as_ref_eq, Std.bind_ok]
    have hat4 : at'.val < arr.val.length := by
      have h4 : arr.val.length = 4 := arr.property
      omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec arr.to_slice at' (by simp [Slice.length, Array.val_to_slice, arr.property]; omega))
    rw [ho, Std.bind_ok]
    have hget : arr.val[at'.val]? = some o := by
      rw [List.getElem?_eq_getElem hat4]; simp only [Array.val_to_slice] at hov; rw [hov]
    have h1v : (1#usize).val = 1 := rfl
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hat1e : at1.val = at'.val + 1 := by rw [hat1v, h1v]
    cases hs : o.state
    case Tentative =>
      have ht : o.state = .Tentative := hs
      simp only [Std.bind_ok]
      obtain ⟨dl, hdl, hdl_val⟩ := dad_deadline_spec { o with state := .Tentative } retrans_ms
      have hdl_val' : dl.val = dadDeadlineVal o retrans_ms := hdl_val
      obtain ⟨⟨o1, back1⟩, hmut1, ho1v, hback1⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec arr.to_slice at' (by simp [Slice.length, Array.val_to_slice, arr.property]; omega))
      have ho1_eq : o1 = o := by simp only [Array.val_to_slice] at hov ho1v; rw [ho1v, ← hov]
      let arr1 : Std.Array nd.Own 4#usize := arrayMutBack arr (back1 { o1 with deadline := dl })
      have harr1_val : arr1.val = arr.val.set at'.val { o with deadline := dl } := by
        have hb : (back1 { o1 with deadline := dl }).val = arr.val.set at'.val { o1 with deadline := dl } := by
          rw [hback1, slice_set_val, Array.val_to_slice]
        exact (arrayMutBack_val arr _ (by rw [hb, List.length_set, arr.property])).trans (by rw [hb, ho1_eq])
      obtain ⟨arr', harr', hgets⟩ := ih arr1 at1 (by omega) (by omega)
      refine ⟨arr', ?_, fun j hj m hm => ?_⟩
      · simp only [uncurry_apply_pair, ↓reduceIte]
        rw [hdl, Std.bind_ok]
        (try rw [mem_own_mut])
        rw [array_as_mut_eq, bind_pair_ok_nd, hmut1, bind_pair_ok_nd, hat1, Std.bind_ok]
        exact harr'
      · by_cases hjeq : j = at'.val
        · subst hjeq
          rw [hget] at hm; cases hm
          have hm1 : arr1.val[at'.val]? = some { o with deadline := dl } := by
            rw [harr1_val, List.getElem?_set_self hat4]
          obtain ⟨m', hm', hm'_eq, _, hm'_id⟩ := hgets at'.val hj { o with deadline := dl } hm1
          have hmeq : m' = { o with deadline := dl } := hm'_id (by omega)
          subst hmeq
          exact ⟨{ o with deadline := dl }, hm', rfl, fun _ => hdl_val',
            fun h => absurd ⟨le_refl _, by omega, ht⟩ h⟩
        · have hm1 : arr1.val[j]? = some m := by rw [harr1_val, List.getElem?_set_ne (Ne.symm hjeq), hm]
          obtain ⟨m', hm', hm'_eq, hupd, hkeep⟩ := hgets j hj m hm1
          exact ⟨m', hm', hm'_eq, fun ⟨h1, h2, h3⟩ => hupd ⟨by omega, h2, h3⟩,
            fun hnot => hkeep (fun ⟨h1, h2, h3⟩ => hnot ⟨by omega, h2, h3⟩)⟩
    all_goals
      have ht : o.state ≠ .Tentative := by rw [hs]; decide
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hat1]
      obtain ⟨arr', harr', hgets⟩ := ih arr at1 (by omega) (by omega)
      refine ⟨arr', harr', fun j hj m hm => ?_⟩
      obtain ⟨m', hm', hm'_eq, hupd, hkeep⟩ := hgets j hj m hm
      by_cases hjeq : j = at'.val
      · subst hjeq
        rw [hget] at hm; have hmo : m = o := Option.some.inj hm.symm; subst m
        have hmeq : m' = o := hkeep (by omega)
        subst m'
        exact ⟨o, hm', rfl, fun ⟨_, _, h3⟩ => absurd h3 ht, fun _ => rfl⟩
      · exact ⟨m', hm', hm'_eq, fun ⟨h1, h2, h3⟩ => hupd ⟨by omega, h2, h3⟩,
          fun hnot => hkeep (fun ⟨h1, h2, h3⟩ => hnot ⟨by omega, h2, h3⟩)⟩

theorem refresh_deadlines_loop1_spec (retrans_ms reachable_ms : U64) :
    ∀ (k : Nat) (arr : Std.Array nd.Neighbour6 8#usize) (place : Usize),
      8 - place.val = k → place.val ≤ 8 →
      ∃ arr', discovery.Link.refresh_deadlines_loop1 Mem arr retrans_ms reachable_ms 8#usize place = ok arr' ∧
        ∀ j < 8, ∀ n, arr.val[j]? = some n →
          ∃ n', arr'.val[j]? = some n' ∧
            n' = { n with deadline := n'.deadline } ∧
            (place.val ≤ j ∧ n.address ≠ 0#u128 ∧ n.failed = false →
              n'.deadline.val = match n.entry.reach with
                | .Reachable => activeAt (n.since.val + reachable_ms.val)
                | .Delay => activeAt (n.since.val + 5000)
                | .Incomplete | .Probe =>
                    match n.want_ns with | .Nothing => activeAt (n.since.val + retrans_ms.val) | _ => U64.max
                | .Stale => U64.max) ∧
            (¬ (place.val ≤ j ∧ n.address ≠ 0#u128 ∧ n.failed = false) → n' = n) := by
  intro k
  induction k with
  | zero =>
    intro arr place hk hle
    rw [discovery.Link.refresh_deadlines_loop1.eq_1]
    have hnot : ¬ (place < 8#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨arr, rfl, fun j hj n hn => ⟨n, hn, rfl, fun h => by omega, fun _ => rfl⟩⟩
  | succ k ih =>
    intro arr place hk hle
    rw [discovery.Link.refresh_deadlines_loop1.eq_1]
    have hlt : place < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
    have hpl8 : place.val < arr.val.length := by
      have h8 : arr.val.length = 8 := arr.property; omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec arr.to_slice place (by simp [Slice.length, Array.val_to_slice, arr.property]; omega))
    rw [hn, Std.bind_ok]
    have hget : arr.val[place.val]? = some n := by
      rw [List.getElem?_eq_getElem hpl8]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    have h1v : (1#usize).val = 1 := rfl
    obtain ⟨p1, hp1, hp1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
    have hp1e : p1.val = place.val + 1 := by rw [hp1v, h1v]
    by_cases normal : n.address ≠ 0#u128 ∧ n.failed = false
    · have guard : ((n.address != 0#u128) && decide (¬ n.failed = true)) = true := by simp [normal.1, normal.2]
      rw [ite_eq_left_of_eq_true _ _ (eq_true guard)]
      have hdl : ∃ dl : U64,
          (match n.entry.reach with
           | nd.Reach.Incomplete => do
               let b ← match n.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
               if b then let i ← lift (core.num.U64.saturating_add n.since retrans_ms); discovery.active_at i
               else ok core.num.U64.MAX
           | nd.Reach.Reachable => do
               let i ← lift (core.num.U64.saturating_add n.since reachable_ms); discovery.active_at i
           | nd.Reach.Stale => ok core.num.U64.MAX
           | nd.Reach.Delay => do
               let i ← lift (core.num.U64.saturating_add n.since nd.DELAY_FIRST_PROBE_TIME_MS); discovery.active_at i
           | nd.Reach.Probe => do
               let b ← match n.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
               if b then let i ← lift (core.num.U64.saturating_add n.since retrans_ms); discovery.active_at i
               else ok core.num.U64.MAX) = ok dl ∧
          dl.val = match n.entry.reach with
            | .Reachable => activeAt (n.since.val + reachable_ms.val)
            | .Delay => activeAt (n.since.val + 5000)
            | .Incomplete | .Probe =>
                match n.want_ns with | .Nothing => activeAt (n.since.val + retrans_ms.val) | _ => U64.max
            | .Stale => U64.max := by
        cases hrc : n.entry.reach with
        | Stale => exact ⟨core.num.U64.MAX, rfl, u64_max_val⟩
        | Reachable =>
          obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add n.since reachable_ms)
          refine ⟨dl, by simp [lift, hdl], ?_⟩
          dsimp only; rw [hdlv, u64_saturating_add_val]; unfold activeAt; have := u64_max_nat; omega
        | Delay =>
          obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add n.since nd.DELAY_FIRST_PROBE_TIME_MS)
          refine ⟨dl, by simp [lift, hdl], ?_⟩
          dsimp only; rw [hdlv, u64_saturating_add_val]; unfold activeAt
          have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [nd.DELAY_FIRST_PROBE_TIME_MS]
          have := u64_max_nat; omega
        | Incomplete | Probe =>
          cases hwn : n.want_ns with
          | Nothing =>
            obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add n.since retrans_ms)
            refine ⟨dl, by simp [lift, hdl], ?_⟩
            dsimp only; rw [hdlv, u64_saturating_add_val]; unfold activeAt; have := u64_max_nat; omega
          | Multicast | Unicast =>
            exact ⟨core.num.U64.MAX, by simp, u64_max_val⟩
      obtain ⟨dl, hdl_eq, hdl_val⟩ := hdl
      obtain ⟨⟨n1, back1⟩, hmut1, hn1v, hback1⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec arr.to_slice place (by simp [Slice.length, Array.val_to_slice, arr.property]; omega))
      have hn1_eq : n1 = n := by simp only [Array.val_to_slice] at hnv hn1v; rw [hn1v, ← hnv]
      let arr1 : Std.Array nd.Neighbour6 8#usize := arrayMutBack arr (back1 { n1 with deadline := dl })
      have harr1_val : arr1.val = arr.val.set place.val { n with deadline := dl } := by
        have hb : (back1 { n1 with deadline := dl }).val = arr.val.set place.val { n1 with deadline := dl } := by
          rw [hback1, slice_set_val, Array.val_to_slice]
        exact (arrayMutBack_val arr _ (by rw [hb, List.length_set, arr.property])).trans (by rw [hb, hn1_eq])
      obtain ⟨arr', harr', hgets⟩ := ih arr1 p1 (by omega) (by omega)
      refine ⟨arr', ?_, fun j hj m hm => ?_⟩
      · refine Eq.trans (congrArg (· >>= _) hdl_eq) ?_
        simp [mem_cache_mut, array_as_mut_eq, hmut1, hp1, arr1, harr']
      · by_cases hjeq : j = place.val
        · subst hjeq
          rw [hget] at hm; have hmn : m = n := Option.some.inj hm.symm; subst m
          have hm1 : arr1.val[place.val]? = some { n with deadline := dl } := by
            rw [harr1_val, List.getElem?_set_self hpl8]
          obtain ⟨m', hm', hm'_eq, _, hm'_id⟩ := hgets place.val hj { n with deadline := dl } hm1
          have hmeq : m' = { n with deadline := dl } := hm'_id (by omega)
          subst m'
          exact ⟨{ n with deadline := dl }, hm', rfl, fun _ => hdl_val, fun h => absurd ⟨le_refl _, normal.1, normal.2⟩ h⟩
        · have hm1 : arr1.val[j]? = some m := by rw [harr1_val, List.getElem?_set_ne (Ne.symm hjeq), hm]
          obtain ⟨m', hm', hm'_eq, hupd, hkeep⟩ := hgets j hj m hm1
          exact ⟨m', hm', hm'_eq, fun ⟨hge, hnz, live⟩ => hupd ⟨by omega, hnz, live⟩,
            fun hnot => hkeep (fun ⟨hge, hnz, live⟩ => hnot ⟨by omega, hnz, live⟩)⟩
    · have guard : ¬ (((n.address != 0#u128) && decide (¬ n.failed = true)) = true) := by simpa using normal
      rw [ite_eq_right_of_eq_false _ _ (eq_false guard), hp1, Std.bind_ok]
      obtain ⟨arr', harr', hgets⟩ := ih arr p1 (by omega) (by omega)
      refine ⟨arr', harr', fun j hj m hm => ?_⟩
      obtain ⟨m', hm', hm'_eq, hupd, hkeep⟩ := hgets j hj m hm
      by_cases hjeq : j = place.val
      · subst hjeq
        rw [hget] at hm; have hmn : m = n := Option.some.inj hm.symm; subst m
        have hmeq : m' = n := hkeep (by omega)
        subst m'
        exact ⟨n, hm', rfl, fun ⟨_, hnz, live⟩ => absurd ⟨hnz, live⟩ normal, fun _ => rfl⟩
      · exact ⟨m', hm', hm'_eq, fun ⟨hge, hnz, live⟩ => hupd ⟨by omega, hnz, live⟩,
          fun hnot => hkeep (fun ⟨hge, hnz, live⟩ => hnot ⟨by omega, hnz, live⟩)⟩

/-- Recomputes tentative address deadlines and live Neighbor Cache deadlines using the current
retransmit and reachable parameters. Empty rows and rows in failure cooldown stay unchanged. -/
theorem refresh_deadlines_spec (s : ArrayLink) (hown : s.nd.own_len.val ≤ 4) :
    ∃ s', discovery.Link.refresh_deadlines Mem s = ok s' ∧
      s' = { s with nd := { s.nd with own := s'.nd.own, cache := s'.nd.cache } } ∧
      (∀ j < 4, ∀ o, s.nd.own.val[j]? = some o →
        ∃ o', s'.nd.own.val[j]? = some o' ∧
          o' = { o with deadline := o'.deadline } ∧
          (j < s.nd.own_len.val ∧ o.state = .Tentative →
            o'.deadline.val = dadDeadlineVal o s.nd.retrans_ms) ∧
          (¬ (j < s.nd.own_len.val ∧ o.state = .Tentative) → o' = o)) ∧
      (∀ j < 8, ∀ n, s.nd.cache.val[j]? = some n →
        ∃ n', s'.nd.cache.val[j]? = some n' ∧
          n' = { n with deadline := n'.deadline } ∧
          (n.address ≠ 0#u128 ∧ n.failed = false → n'.deadline.val = cacheDeadline s.nd n) ∧
          (n.address = 0#u128 ∨ n.failed = true → n' = n)) := by
  unfold discovery.Link.refresh_deadlines
  obtain ⟨own', hown', hown'_gets⟩ :=
    refresh_deadlines_loop0_spec s.nd.retrans_ms s.nd.own_len hown s.nd.own_len.val s.nd.own 0#usize (by simp) (Nat.zero_le _)
  rw [hown', Std.bind_ok, cache_len_eq, Std.bind_ok]
  obtain ⟨cache', hcache', hcache'_gets⟩ :=
    refresh_deadlines_loop1_spec s.nd.retrans_ms s.nd.reachable_ms 8 s.nd.cache 0#usize (by decide) (by decide)
  rw [hcache', Std.bind_ok]
  refine ⟨{ s with nd := { s.nd with own := own', cache := cache' } }, rfl, rfl, ?_, ?_⟩
  · intro j hj o ho
    obtain ⟨o', ho', ho'_eq, hupd, hkeep⟩ := hown'_gets j hj o ho
    exact ⟨o', ho', ho'_eq, fun ⟨h1, h2⟩ => hupd ⟨Nat.zero_le _, h1, h2⟩,
      fun hnot => hkeep (fun ⟨_, h1, h2⟩ => hnot ⟨h1, h2⟩)⟩
  · intro j hj n hn
    obtain ⟨n', hn', hn'_eq, hupd, hkeep⟩ := hcache'_gets j hj n hn
    refine ⟨n', hn', hn'_eq, fun ⟨hnz, live⟩ => hupd ⟨Nat.zero_le _, hnz, live⟩, ?_⟩
    intro skipped
    apply hkeep
    rintro ⟨_, hnz, live⟩
    rcases skipped with zero | failed
    · exact hnz zero
    · exact Bool.noConfusion (failed.symm.trans live)

/-- Refreshing reachability timers preserves each retained failure deadline. -/
theorem refresh_deadlines_cooldown {s s' : ArrayLink} {before after : _root_.Link.Calls.NdState}
    (hown : s.nd.own_len.val ≤ 4) (run : discovery.Link.refresh_deadlines Mem s = ok s')
    (inv : NdCooldownInv s.nd.cache.val s.now.val before)
    (kept : after.failedUntil = before.failedUntil) :
    NdCooldownInv s'.nd.cache.val s'.now.val after := by
  obtain ⟨refresh, hrun, hframe, _, hcache⟩ := refresh_deadlines_spec s hown
  rw [run, ok.injEq] at hrun
  subst refresh
  have hclock : s'.now = s.now := by rw [hframe]
  rw [hclock]
  intro address valid deadline live
  rw [kept, inv address valid deadline live]
  constructor
  · rintro ⟨row, member, same, failed, time⟩
    obtain ⟨i, inside, hrow⟩ := List.getElem_of_mem member
    have hi : i < 8 := by simpa [cache_len_8] using inside
    obtain ⟨row', hrow', _, _, skip⟩ :=
      hcache i hi row (List.getElem?_eq_some_iff.mpr ⟨inside, hrow⟩)
    have exactRow := skip (Or.inr failed)
    rw [exactRow] at hrow'
    exact ⟨row, List.mem_of_getElem? hrow', same, failed, time⟩
  · rintro ⟨row', member, same, failed, time⟩
    obtain ⟨i, inside, hrow'⟩ := List.getElem_of_mem member
    have hi : i < 8 := by simpa [cache_len_8] using inside
    have oldIndex : i < s.nd.cache.val.length := by simpa [cache_len_8] using hi
    let row := s.nd.cache.val[i]
    have hrow : s.nd.cache.val[i]? = some row := List.getElem?_eq_getElem oldIndex
    obtain ⟨row'', hrow'', changes, _, skip⟩ := hcache i hi row hrow
    have eq : row'' = row' := Option.some.inj (hrow''.symm.trans
      (List.getElem?_eq_some_iff.mpr ⟨inside, hrow'⟩))
    subst row''
    have sameFlag := congrArg (fun n : nd.Neighbour6 => n.failed) changes
    change row'.failed = row.failed at sameFlag
    have oldFailed : row.failed = true := sameFlag.symm.trans failed
    have exactRow := skip (Or.inr oldFailed)
    exact ⟨row, List.mem_of_getElem? hrow, exactRow ▸ same, oldFailed, exactRow ▸ time⟩

theorem router_place_loop_spec (sl : Slice nd.Router6) (router : U128) (hlen : sl.val.length = 2) :
    ∀ (k : Nat) (at' : Usize), 2 - at'.val = k → at'.val ≤ 2 →
      ∃ idx, discovery.Link.router_place_loop router sl at' = ok idx ∧
        at'.val ≤ idx.val ∧ idx.val ≤ 2 ∧
        (idx.val < 2 → ∃ r, sl.val[idx.val]? = some r ∧ r.address = router) ∧
        (∀ j, at'.val ≤ j → j < idx.val → ∀ r, sl.val[j]? = some r → r.address ≠ router) := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    rw [discovery.Link.router_place_loop.eq_1]
    have hsl : sl.len = 2#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, hlen]
    rw [hsl]
    have hnot : ¬ (at' < 2#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    have h2v : (2#usize).val = 2 := rfl
    exact ⟨2#usize, rfl, by omega, by omega, fun h => by omega, fun j h1 h2 => by omega⟩
  | succ k ih =>
    intro at' hk hle
    rw [discovery.Link.router_place_loop.eq_1]
    have hsl : sl.len = 2#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, hlen]
    rw [hsl]
    have hlt : at' < 2#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat2 : at'.val < sl.val.length := by omega
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl at' (by simp [Slice.length]; omega))
    rw [hr, Std.bind_ok]
    have hget : sl.val[at'.val]? = some r := by rw [List.getElem?_eq_getElem hat2, hrv]
    by_cases heq : r.address = router
    · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
      exact ⟨at', rfl, le_refl _, hle, fun _ => ⟨r, hget, heq⟩, fun j h1 h2 => by omega⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)]
      have h1v : (1#usize).val = 1 := rfl
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      have hat1e : at1.val = at'.val + 1 := by rw [hat1v, h1v]
      rw [hat1, Std.bind_ok]
      obtain ⟨idx, hidx, h1, h2, h3, h4⟩ := ih at1 (by omega) (by omega)
      refine ⟨idx, hidx, by omega, h2, h3, fun j hj1 hj2 r' hr' => ?_⟩
      by_cases hj : j = at'.val
      · subst hj; rw [hget] at hr'; cases hr'; exact heq
      · exact h4 j (by omega) hj2 r' hr'

theorem router_place_spec (s : ArrayLink) (router : U128) :
    ∃ idx, discovery.Link.router_place Mem s router = ok idx ∧
      idx.val ≤ 2 ∧
      (idx.val < 2 → ∃ r, s.nd.routers.val[idx.val]? = some r ∧ r.address = router) ∧
      (∀ j < idx.val, ∀ r, s.nd.routers.val[j]? = some r → r.address ≠ router) := by
  unfold discovery.Link.router_place
  simp only [mem_routers_ref, array_as_ref_eq, Std.bind_ok]
  obtain ⟨idx, hidx, -, hle, hlt, hne⟩ :=
    router_place_loop_spec s.nd.routers.to_slice router (by simp [Array.val_to_slice, routers_len_2]) 2 0#usize (by decide) (by decide)
  exact ⟨idx, hidx, hle, fun h => by simpa [Array.val_to_slice] using hlt h,
    fun j hj r hr => hne j (Nat.zero_le _) hj r (by simpa [Array.val_to_slice] using hr)⟩

theorem router_victim_spec (s : ArrayLink) :
    ∃ idx, discovery.Link.router_victim Mem s = ok idx ∧
      idx.val < 2 ∧
      ((∃ r, s.nd.routers.val[idx.val]? = some r ∧ r.address = 0#u128) ∨
        (∀ j < 2, ∀ r, s.nd.routers.val[j]? = some r → r.address ≠ 0#u128)) := by
  unfold discovery.Link.router_victim
  obtain ⟨emp, hemp, hemp_le, hemp_lt, hemp_ne⟩ := router_place_spec s 0#u128
  rw [hemp, Std.bind_ok, routers_len_eq, Std.bind_ok]
  by_cases hlt : emp < 2#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hlt2 : emp.val < 2 := by scalar_tac
    exact ⟨emp, rfl, hlt2, Or.inl (hemp_lt hlt2)⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
    have hemp2 : emp.val = 2 := by
      have : ¬ (emp.val < 2) := fun h => hlt (by scalar_tac)
      omega
    simp only [mem_routers_ref, array_as_ref_eq, Std.bind_ok]
    obtain ⟨r0, hr0, hr0v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.routers.to_slice 0#usize (by simp [Slice.length, Array.val_to_slice, routers_len_2]))
    rw [hr0, Std.bind_ok]
    -- Unroll `router_victim_loop` for 2 iterations (`r = 1`, then `r = 2`)
    rw [discovery.Link.router_victim_loop.eq_1]
    have hlen2 : s.nd.routers.to_slice.len = 2#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, routers_len_2]
    rw [hlen2]
    have h12 : (1#usize : Usize) < 2#usize := by decide
    rw [ite_eq_left_of_eq_true _ _ (eq_true h12)]
    obtain ⟨r1, hr1, hr1v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.routers.to_slice 1#usize (by simp [Slice.length, Array.val_to_slice, routers_len_2]))
    rw [hr1, Std.bind_ok]
    obtain ⟨u2, hu2, hu2v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
    have hu2_eq : u2 = 2#usize := UScalar.eq_of_val_eq (by rw [hu2v]; rfl)
    subst hu2_eq
    have hnot2 : ¬ ((2#usize : Usize) < 2#usize) := by decide
    by_cases hcmp : r1.until < r0.until
    · refine ⟨1#usize, ?_, by decide, Or.inr (fun j hj => hemp_ne j (by omega))⟩
      simp only [hcmp, ↓reduceIte, Std.bind_ok, hu2]
      change discovery.Link.router_victim_loop s.nd.routers.to_slice 1#usize r1.until 2#usize = ok 1#usize
      rw [discovery.Link.router_victim_loop.eq_1, hlen2, ite_eq_right_of_eq_false _ _ (eq_false hnot2)]
    · refine ⟨0#usize, ?_, by decide, Or.inr (fun j hj => hemp_ne j (by omega))⟩
      simp only [hcmp, ↓reduceIte, Std.bind_ok, hu2]
      change discovery.Link.router_victim_loop s.nd.routers.to_slice 0#usize r0.until 2#usize = ok 0#usize
      rw [discovery.Link.router_victim_loop.eq_1, hlen2, ite_eq_right_of_eq_false _ _ (eq_false hnot2)]

/-- Pure + optional `.collectRouter` spec for `discovery.Link.router_lifetime` (called after
`Step.nd` RA updates `q.nd.routers` and `q.nd.dest` for `router`, when all prior routers were live). -/
theorem router_lifetime_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (router : U128) (seconds : U16)
    (hrouter_nz : router ≠ 0#u128)
    (hlive : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val) :
    let q_ra : _root_.Link.Calls.State :=
      if seconds = 0#u16 then
        { q with nd := { q.nd with
            routers := fun x => if x = ip6Of router then none else q.nd.routers x
            dest := if (q.nd.routers (ip6Of router)).isSome then q.nd.dest.dropRouter (ip6Of router) else q.nd.dest } }
      else
        { q with nd := { q.nd with
            routers := fun x => if x = ip6Of router then some (s.now.val + 1000 * seconds.val) else q.nd.routers x } }
    ∃ s' es q',
      discovery.Link.router_lifetime Mem s s.now router seconds = ok s' ∧
      s' = { s with
        nd := { s.nd with routers := s'.nd.routers, dests := s'.nd.dests, generation := s'.nd.generation }
        due := s'.due } ∧
      Machines.Rfc.Runs (fun x => x = q_ra) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, ∃ a, e = .collectRouter s.now.val a) ∧
      (∃ m, (q_ra.nd.missedDeadline = true → m = true) ∧
        q' = { q_ra with nd := { q_ra.nd with routers := q'.nd.routers, dest := q'.nd.dest, missedDeadline := m } }) ∧
      StateInv c s' q' := by
  intro q_ra
  unfold discovery.Link.router_lifetime
  obtain ⟨at0, hat0, hat0_le, hat0_lt, hat0_ne⟩ := router_place_spec s router
  rw [hat0, Std.bind_ok]
  have hrlen2 : s.nd.routers.val.length = 2 := routers_len_2 s.nd
  by_cases hsec : seconds = 0#u16
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hsec), routers_len_eq, Std.bind_ok]
    have hqra_eq : q_ra = { q with nd := { q.nd with
        routers := fun x => if x = ip6Of router then none else q.nd.routers x
        dest := if (q.nd.routers (ip6Of router)).isSome then q.nd.dest.dropRouter (ip6Of router) else q.nd.dest } } := by
      simp [q_ra, hsec]
    by_cases hfound : at0 < 2#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfound)]
      have hat0_2 : at0.val < 2 := by scalar_tac
      obtain ⟨r0, hr0, hr0_eq⟩ := hat0_lt hat0_2
      simp only [mem_routers_mut, array_as_mut_eq, Std.bind_ok]
      obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec s.nd.routers.to_slice at0 nd.NO_ROUTER6 (by simp [Slice.length, Array.val_to_slice, hrlen2]; omega))
      let r_arr : Std.Array nd.Router6 2#usize := arrayMutBack s.nd.routers sl1
      have hr_arr_val : r_arr.val = s.nd.routers.val.set at0.val nd.NO_ROUTER6 := by
        have hb : sl1.val = s.nd.routers.val.set at0.val nd.NO_ROUTER6 := by rw [hsl1v, slice_set_val, Array.val_to_slice]
        rw [arrayMutBack_val s.nd.routers sl1 (by rw [hb, List.length_set, hrlen2]; rfl), hb]
      obtain ⟨n1, hdrop, hn1_eq, _, hdrop_map⟩ := drop_router_spec { s.nd with routers := r_arr } router
      let s' : ArrayLink := { s with nd := { n1 with generation := core.num.U64.wrapping_add n1.generation 1#u64 } }
      have hrl_exec : (let (s1, as_mut_back) := (s.nd.routers.to_slice, arrayMutBack s.nd.routers)
          do
          let s2 ← Slice.update s1 at0 nd.NO_ROUTER6
          let n ← nd.Nd.drop_router Mem { s.nd with routers := as_mut_back s2 } router
          let i ← lift (core.num.U64.wrapping_add n.generation 1#u64)
          ok { s with nd := { n with generation := i } }) = ok s' := by
        change (do
          let s2 ← Slice.update s.nd.routers.to_slice at0 nd.NO_ROUTER6
          let n ← nd.Nd.drop_router Mem { s.nd with routers := arrayMutBack s.nd.routers s2 } router
          let i ← lift (core.num.U64.wrapping_add n.generation 1#u64)
          ok { s with nd := { n with generation := i } }) = ok s'
        rw [hsl1, Std.bind_ok]
        change (do
          let n ← nd.Nd.drop_router Mem { s.nd with routers := r_arr } router
          let i ← lift (core.num.U64.wrapping_add n.generation 1#u64)
          ok { s with nd := { n with generation := i } }) = ok s'
        rw [hdrop, Std.bind_ok]; simp only [lift, bind_tc_ok, Std.bind_ok]; rfl
      have hwas_some : (q.nd.routers (ip6Of router)).isSome = true := by
        have h := is_router_iff inv router
        rw [is_router_spec, ok.injEq] at h
        rw [← h, decide_eq_true_eq]
        exact ⟨hrouter_nz, r0, List.mem_of_getElem? hr0, hr0_eq⟩
      have hnd_eq : s'.nd = { s.nd with routers := r_arr, dests := n1.dests, generation := s'.nd.generation } := by
        cases n1; simp only [nd.Nd.mk.injEq] at hn1_eq
        rcases hn1_eq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl
      have hn1_dmap : n1.dests.val = s.nd.dests.val.map (fun d => if d.hop = router then nd.NO_DEST6 else d) :=
        hdrop_map hrouter_nz
      have hnodup_r' : ∀ i j, i < 2 → j < 2 → i ≠ j →
          ∀ r1 r2, s'.nd.routers.val[i]? = some r1 → s'.nd.routers.val[j]? = some r2 →
            r1.address ≠ 0#u128 → r2.address ≠ 0#u128 → r1.address ≠ r2.address := by
        intro i j hi hj hij r1 r2 hr1 hr2 h1nz h2nz
        have hrs : s'.nd.routers = r_arr := by rw [hnd_eq]
        rw [hrs, hr_arr_val] at hr1 hr2
        by_cases hi0 : i = at0.val
        · subst hi0; rw [List.getElem?_set_self (by omega)] at hr1; cases hr1; simp [nd.NO_ROUTER6] at h1nz
        · rw [List.getElem?_set_ne (Ne.symm hi0)] at hr1
          by_cases hj0 : j = at0.val
          · subst hj0; rw [List.getElem?_set_self (by omega)] at hr2; cases hr2; simp [nd.NO_ROUTER6] at h2nz
          · rw [List.getElem?_set_ne (Ne.symm hj0)] at hr2
            exact inv.routers_nodup i j hi hj hij r1 r2 hr1 hr2 h1nz h2nz
      have hrouters_eq' : ∀ a, q_ra.nd.routers a =
          (s'.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map
            (fun r => r.since.val + r.lifetime_ms.val) := by
        intro a
        have hrs : s'.nd.routers = r_arr := by rw [hnd_eq]
        rw [hqra_eq, hrs, hr_arr_val]
        dsimp only
        rw [find?_set_key nd.Router6.address s.nd.routers.val at0.val nd.NO_ROUTER6 (by omega)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.routers_nodup i j (by omega) (by omega) hij x y hx hy h1 h2)
          (fun h => by simp [nd.NO_ROUTER6] at h) a]
        have hr0_el : s.nd.routers.val[at0.val]'(by omega) = r0 := by
          have h := List.getElem?_eq_getElem (by omega : at0.val < s.nd.routers.val.length)
          rw [hr0] at h; exact Option.some.inj h.symm
        rw [hr0_el, hr0_eq]
        by_cases ha : a = ip6Of router
        · subst ha; simp [nd.NO_ROUTER6, hrouter_nz]
        · have hne : ip6Of router ≠ a := fun e => ha e.symm
          simp [nd.NO_ROUTER6, ha, hne, inv.routers_eq]
      have hrouters_f' : ∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 →
          r.since.val ≤ s.now.val ∧ r.until.val = activeAt (r.since.val + r.lifetime_ms.val) := by
        intro r hr hnz
        have hrs : s'.nd.routers = r_arr := by rw [hnd_eq]
        rw [hrs, hr_arr_val] at hr
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        have hj2 : j < s.nd.routers.val.length := by simpa using hj
        by_cases hja : j = at0.val
        · subst hja; rw [List.getElem_set_self] at hnz; simp [nd.NO_ROUTER6] at hnz
        · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
          exact inv.routers_fields _ (List.getElem_mem hj2) hnz
      have hdests_nodup' : ∀ i j, i < 8 → j < 8 → i ≠ j →
          ∀ d1 d2, s'.nd.dests.val[i]? = some d1 → s'.nd.dests.val[j]? = some d2 →
            d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination := by
        intro i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
        have hds : s'.nd.dests = n1.dests := by rw [hnd_eq]
        rw [hds, hn1_dmap, List.getElem?_map] at hd1 hd2
        cases h1 : s.nd.dests.val[i]? with
        | none => rw [h1] at hd1; simp at hd1
        | some x1 =>
          rw [h1] at hd1; simp only [Option.map_some, Option.some.injEq] at hd1
          cases h2 : s.nd.dests.val[j]? with
          | none => rw [h2] at hd2; simp at hd2
          | some x2 =>
            rw [h2] at hd2; simp only [Option.map_some, Option.some.injEq] at hd2
            split_ifs at hd1 with hh1
            · subst hd1; simp [nd.NO_DEST6] at h1nz
            · split_ifs at hd2 with hh2
              · subst hd2; simp [nd.NO_DEST6] at h2nz
              · subst hd1; subst hd2; exact inv.dests_nodup i j hi hj hij x1 x2 h1 h2 h1nz h2nz
      have hdests_nm' : ∀ d ∈ s'.nd.dests.val, d.destination ≠ 0#u128 →
          d.destination.val / 2 ^ 120 ≠ 0xff ∧ d.hop ≠ 0#u128 ∧ d.hop.val / 2 ^ 120 ≠ 0xff := by
        intro d hd hnz
        have hds : s'.nd.dests = n1.dests := by rw [hnd_eq]
        rw [hds, hn1_dmap] at hd
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
        split_ifs at hnz ⊢ with hh
        · simp [nd.NO_DEST6] at hnz
        · exact inv.dests_nonmcast x hx hnz
      have hdests_eq' : ∀ a, q_ra.nd.dest a =
          (s'.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map
            (fun d => ip6Of d.hop) := by
        intro a
        have hds : s'.nd.dests = n1.dests := by rw [hnd_eq]
        rw [hqra_eq, hwas_some, hds, hn1_dmap]
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        rw [dests_find?_drop_router s.nd.dests.val router hrouter_nz
          (fun i j hi hj hij x y hx hy h1 h2 => inv.dests_nodup i j (by rw [dests_len_8] at hi; exact hi) (by rw [dests_len_8] at hj; exact hj) hij x y hx hy h1 h2) a]
        unfold _root_.Link.Nd.Host.DestinationCache.dropRouter
        rw [inv.dests_eq a]
      refine ⟨s', [], q_ra, hrl_exec, by change s' = _; simp only [s']; congr 1; rw [hn1_eq],
        .nil rfl, by simp, ⟨q_ra.nd.missedDeadline, id, rfl⟩, ?_⟩
      rw [hqra_eq] at hrouters_eq' hdests_eq' ⊢
      exact
        { inv with
          transmits_eq := by rw [hnd_eq]; exact inv.transmits_eq
          dad_one := by rw [hnd_eq]; exact inv.dad_one
          loopback_s := by rw [hnd_eq]; exact inv.loopback_s
          owed_nd_rel := by
            obtain ⟨dr, lv, hp, hd, hl⟩ := inv.owed_nd_rel
            exact ⟨dr, lv, hp, hd, hl.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h⟩
          own_len_le := by rw [hnd_eq]; exact inv.own_len_le
          own_nonzero := by rw [hnd_eq]; exact inv.own_nonzero
          own_nodup := by rw [hnd_eq]; exact inv.own_nodup
          own_eq := by rw [hnd_eq]; exact inv.own_eq
          dups_mem := by rw [hnd_eq]; exact inv.dups_mem
          own_dad_inv := by rw [hnd_eq]; exact inv.own_dad_inv
          own_refused_inv := by (try rw [hnd_eq]); exact inv.own_refused_inv
          active_count_lt := by rw [hnd_eq]; exact inv.active_count_lt
          cache_nodup := by rw [hnd_eq]; exact inv.cache_nodup
          cache_nonmcast := by rw [hnd_eq]; exact inv.cache_nonmcast
          cache_eq := by rw [hnd_eq]; exact inv.cache_eq
          cache_fields := by rw [hnd_eq]; exact inv.cache_fields
          cache_failed := by rw [hnd_eq]; exact inv.cache_failed
          nd_cooldown := by rw [hnd_eq]; exact inv.nd_cooldown
          owedNs_perm := by rw [hnd_eq]; exact inv.owedNs_perm
          nsTimes_bound := by rw [hnd_eq]; exact inv.nsTimes_bound
          ns_unheld_le := by rw [hnd_eq]; exact inv.ns_unheld_le
          cache_spaced_le_since := by rw [hnd_eq]; exact inv.cache_spaced_le_since
          routers_nodup := hnodup_r'
          routers_eq := hrouters_eq'
          routers_fields := hrouters_f'
          dests_nodup := hdests_nodup'
          dests_nonmcast := hdests_nm'
          dest_next_lt := by rw [hnd_eq]; exact inv.dest_next_lt
          dests_eq := hdests_eq'
          vars_eq := by rw [hnd_eq]; exact inv.vars_eq
          mtu_bounds := by rw [hnd_eq]; exact inv.mtu_bounds
          retrans_bounds := by rw [hnd_eq]; exact inv.retrans_bounds
          reachable_bounds := by rw [hnd_eq]; exact inv.reachable_bounds
          enabled_eq := by rw [hnd_eq]; exact inv.enabled_eq
          enabled_inv := by rw [hnd_eq]; exact inv.enabled_inv
          rs_len := by rw [hnd_eq]; exact inv.rs_len
          rs_last := by rw [hnd_eq]; exact inv.rs_last
          rs_solicit_at := by rw [hnd_eq]; exact inv.rs_solicit_at
          due_bound := by
            obtain ⟨h1, h2, h3, h4⟩ := inv.due_bound
            refine ⟨by rw [hnd_eq]; exact h1, by rw [hnd_eq]; exact h2, by rw [hnd_eq]; exact h3, ?_⟩
            intro r hr hnz
            have hrs : s'.nd.routers = r_arr := by rw [hnd_eq]
            rw [hrs, hr_arr_val] at hr
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
            have hj2 : j < s.nd.routers.val.length := by simpa using hj
            by_cases hja : j = at0.val
            · subst hja; rw [List.getElem_set_self] at hnz; simp [nd.NO_ROUTER6] at hnz
            · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
              exact h4 _ (List.getElem_mem hj2) hnz }
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfound)]
      have hat0_2 : at0.val = 2 := by
        have : ¬ (at0.val < 2) := fun h => hfound (by scalar_tac)
        omega
      have hnone : q.nd.routers (ip6Of router) = none := by
        rw [inv.routers_eq, Option.map_eq_none_iff, List.find?_eq_none]
        intro r hr
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        have hj2 : j < 2 := by omega
        have hne := hat0_ne j (by omega) _ (List.getElem?_eq_getElem hj)
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
        intro _ heq; exact hne (ip6Of_inj heq)
      have hqra_id : q_ra = q := by
        rw [hqra_eq, hnone]
        cases q with
        | mk arp a4 d nd =>
          dsimp only; congr 1
          cases nd; dsimp only; congr 1
          funext a; split_ifs with ha
          · subst ha; exact hnone.symm
          · rfl
      refine ⟨s, [], q_ra, rfl, rfl, .nil rfl, by simp, ⟨q_ra.nd.missedDeadline, id, rfl⟩, ?_⟩
      rw [hqra_id]; exact inv
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hsec)]
    have hqra_eq : q_ra = { q with nd := { q.nd with
        routers := fun x => if x = ip6Of router then some (s.now.val + 1000 * seconds.val) else q.nd.routers x } } := by
      simp [q_ra, hsec]
    have hsec_pos : 0 < seconds.val := by
      by_contra h0; apply hsec; apply UScalar.eq_of_val_eq
      have h0v : (0#u16).val = 0 := rfl; omega
    simp only [lift, Std.bind_ok]
    have hcast_val : (UScalar.cast .U64 seconds).val = seconds.val := by
      have hb := seconds.hBounds; simp [UScalarTy.numBits] at hb
      simp only [UScalar.cast_val_eq, UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨lm, hlm, hlmv⟩ := LinkStationSend.ok_of_spec
      (U64.mul_spec (x := 1000#u64) (y := UScalar.cast .U64 seconds) (by
        have hsb := seconds.hBounds; have hm64 := u64_max_nat; simp [UScalarTy.numBits] at hsb
        have h1000 : (1000#u64).val = 1000 := rfl
        rw [h1000, hcast_val]; omega))
    have hlm_val : lm.val = 1000 * seconds.val := by
      have : (1000#u64).val = 1000 := rfl
      rw [hlmv, this, hcast_val]
    rw [hlm, Std.bind_ok]
    obtain ⟨unt, hunt, huntv, _⟩ := active_at_val (core.num.U64.saturating_add s.now lm)
    have hunt_val : unt.val = activeAt (s.now.val + lm.val) := by
      rw [huntv, u64_saturating_add_val]; unfold activeAt; omega
    rw [hunt, Std.bind_ok, routers_len_eq, Std.bind_ok]
    -- Both cases (`at0 = 2` vs `at0 < 2`) produce `(n_pre, at1, es, q')` and then update `routers[at1]` and `schedule unt`.
    have hbranch : ∃ (n_pre : ArrayNd) (at1 : Usize) (es : List _root_.Link.Calls.Ev) (q1 : _root_.Link.Calls.State) (m : Bool),
        (if at0 = 2#usize then do
          let at2 ← discovery.Link.router_victim Mem s
          let s1 ← Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref s.nd.routers
          let r ← Slice.index_usize s1 at2
          let n1 ← if r.address != 0#u128 then nd.Nd.drop_router Mem s.nd r.address else ok s.nd
          ok ({ n1 with generation := core.num.U64.wrapping_add n1.generation 1#u64 }, at2)
        else ok (s.nd, at0)) = ok (n_pre, at1) ∧
        at1.val < 2 ∧
        n_pre = { s.nd with dests := n_pre.dests, generation := n_pre.generation } ∧
        (∀ j < 2, j ≠ at1.val → ∀ r, s.nd.routers.val[j]? = some r → r.address ≠ router) ∧
        Machines.Rfc.Runs (fun x => x = q_ra) (_root_.Link.Calls.Step c) es q1 ∧
        (∀ e ∈ es, ∃ a, e = .collectRouter s.now.val a) ∧
        (q_ra.nd.missedDeadline = true → m = true) ∧
        q1 = { q_ra with nd := { q_ra.nd with routers := q1.nd.routers, dest := q1.nd.dest, missedDeadline := m } } ∧
        (∀ a, q1.nd.routers a =
          ((s.nd.routers.val.set at1.val { address := router, since := s.now, lifetime_ms := lm, «until» := unt }).find?
            (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map (fun r => r.since.val + r.lifetime_ms.val)) ∧
        (∀ i j, i < 8 → j < 8 → i ≠ j → ∀ d1 d2, n_pre.dests.val[i]? = some d1 → n_pre.dests.val[j]? = some d2 →
          d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination) ∧
        (∀ d ∈ n_pre.dests.val, d.destination ≠ 0#u128 →
          d.destination.val / 2 ^ 120 ≠ 0xff ∧ d.hop ≠ 0#u128 ∧ d.hop.val / 2 ^ 120 ≠ 0xff) ∧
        (∀ a, q1.nd.dest a =
          (n_pre.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map (fun d => ip6Of d.hop)) := by
      by_cases hnotfound : at0 = 2#usize
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hnotfound)]
        have hat0_2 : at0.val = 2 := by rw [hnotfound]; rfl
        obtain ⟨at2, hat2, hat2_lt, hvictim⟩ := router_victim_spec s
        rw [hat2, Std.bind_ok, mem_routers_ref, Std.bind_ok]
        obtain ⟨rv, hrv, hrvv⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s.nd.routers.to_slice at2 (by simp [Slice.length, Array.val_to_slice, hrlen2]; omega))
        rw [hrv, Std.bind_ok]
        have hget_v : s.nd.routers.val[at2.val]? = some rv := by
          rw [List.getElem?_eq_getElem (by omega)]; simp only [Array.val_to_slice] at hrvv; rw [hrvv]
        have hrv_el : s.nd.routers.val[at2.val]'(by omega) = rv := by
          have h := List.getElem?_eq_getElem (by omega : at2.val < s.nd.routers.val.length)
          rw [hget_v] at h; exact Option.some.inj h.symm
        by_cases hrv_nz : rv.address ≠ 0#u128
        · have hrv_nzb : (rv.address != 0#u128) = true := bne_iff_ne.mpr hrv_nz
          rw [ite_eq_left_of_eq_true _ _ (eq_true hrv_nzb)]
          obtain ⟨n1, hdrop, hn1_eq, _, hdrop_map⟩ := drop_router_spec s.nd rv.address
          have hn1_dmap : n1.dests.val = s.nd.dests.val.map (fun d => if d.hop = rv.address then nd.NO_DEST6 else d) :=
            hdrop_map hrv_nz
          rw [hdrop, Std.bind_ok]
          simp only [lift, Std.bind_ok]
          -- Both slots are non-zero (by `hvictim`), and the OTHER slot `1 - at2.val` is live,
          -- and `router` is newly live in `q_ra`, so `Step.collectRouter s.now (ip6Of rv.address)` fires!
          have hall_nz : ∀ j < 2, ∀ r, s.nd.routers.val[j]? = some r → r.address ≠ 0#u128 := by
            rcases hvictim with ⟨r', hr', hz⟩ | hall
            · rw [hget_v] at hr'; cases hr'; exact absurd hz hrv_nz
            · exact hall
          let other_idx : Nat := 1 - at2.val
          have hoth_lt : other_idx < 2 := by omega
          have hoth_ne : other_idx ≠ at2.val := by omega
          let r_oth := s.nd.routers.val[other_idx]'(by omega)
          have hoth_get : s.nd.routers.val[other_idx]? = some r_oth := List.getElem?_eq_getElem (by omega)
          have hoth_nz : r_oth.address ≠ 0#u128 := hall_nz other_idx hoth_lt r_oth hoth_get
          have hoth_ne_v : r_oth.address ≠ rv.address :=
            inv.routers_nodup other_idx at2.val hoth_lt hat2_lt hoth_ne r_oth rv hoth_get hget_v hoth_nz hrv_nz
          have hoth_ne_rt : r_oth.address ≠ router := hat0_ne other_idx (by omega) r_oth hoth_get
          have hrv_ne_rt : rv.address ≠ router := hat0_ne at2.val (by omega) rv hget_v
          have hoth_live : s.now.val < r_oth.since.val + r_oth.lifetime_ms.val :=
            hlive r_oth (List.mem_of_getElem? hoth_get) hoth_nz
          have hoth_in_q : q.nd.routers (ip6Of r_oth.address) = some (r_oth.since.val + r_oth.lifetime_ms.val) := by
            rw [inv.routers_eq]
            have hf : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = ip6Of r_oth.address)) = some r_oth := by
              rw [List.find?_eq_some_iff_getElem]
              refine ⟨by simp [hoth_nz], other_idx, by omega, rfl, fun j hj => ?_⟩
              have hj2 : j < 2 := by omega
              have hjne : j ≠ other_idx := by omega
              rw [Bool.not_eq_true', Bool.eq_false_iff]
              intro ht; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ht
              exact inv.routers_nodup j other_idx hj2 hoth_lt hjne _ _ (List.getElem?_eq_getElem (by omega)) hoth_get ht.1 hoth_nz (ip6Of_inj ht.2)
            rw [hf]; rfl
          obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q_ra.nd s.now.val
          let q1 : _root_.Link.Calls.State :=
            { q_ra.at s.now.val with nd := { q_ra.nd with
                routers := fun x => if x = ip6Of rv.address then none else q_ra.nd.routers x
                dest := q_ra.nd.dest.dropRouter (ip6Of rv.address)
                missedDeadline := m } }
          have hq1_eq : q1 = { q_ra with nd := { q_ra.nd with
              routers := fun x => if x = ip6Of rv.address then none else q_ra.nd.routers x
              dest := q_ra.nd.dest.dropRouter (ip6Of rv.address)
              missedDeadline := m } } := by
            cases q with
            | mk arp a4 d nd =>
              cases arp with
              | mk tb ak ow clk =>
                have hclk := inv.clock_eq; dsimp only at hclk; subst hclk
                simp only [q1, q_ra, hsec, ↓reduceIte, _root_.Link.Calls.State.at]
          have hstep : _root_.Link.Calls.Step c q_ra (.collectRouter s.now.val (ip6Of rv.address)) q1 := by
            refine ⟨by rw [hqra_eq]; exact le_of_eq inv.clock_eq,
              ⟨ip6Of r_oth.address, ip6Of router, fun e => hoth_ne_rt (ip6Of_inj e),
                fun e => hoth_ne_v (ip6Of_inj e), fun e => hrv_ne_rt (ip6Of_inj e).symm, ?_, ?_⟩,
              m, hm, rfl⟩
            · rw [hqra_eq]; dsimp only
              have hne : ip6Of r_oth.address ≠ ip6Of router := fun e => hoth_ne_rt (ip6Of_inj e)
              simp [hne, hoth_in_q, hoth_live]
            · rw [hqra_eq]; dsimp only
              simp [show s.now.val < s.now.val + 1000 * seconds.val by omega]
          refine ⟨{ n1 with generation := core.num.U64.wrapping_add n1.generation 1#u64 }, at2,
            [.collectRouter s.now.val (ip6Of rv.address)], q1, m,
            rfl, hat2_lt, by rw [hn1_eq], fun j hj _ r hr => hat0_ne j (by omega) r hr,
            runs_single_step hstep,
            fun e he => by simp at he; subst he; exact ⟨_, rfl⟩,
            fun h => hm.mpr (Or.inl h), hq1_eq, ?_, ?_, ?_, ?_⟩
          · intro a
            rw [hq1_eq, hqra_eq]; dsimp only
            rw [find?_set_key nd.Router6.address s.nd.routers.val at2.val
              { address := router, since := s.now, lifetime_ms := lm, «until» := unt } (by omega)
              (fun i j hi hj hij x y hx hy h1 h2 => inv.routers_nodup i j (by omega) (by omega) hij x y hx hy h1 h2)
              (fun _ j hj _ x hx => hat0_ne j (by omega) x hx) a, hrv_el]
            by_cases ha : a = ip6Of router
            · subst ha
              have hne : ip6Of router ≠ ip6Of rv.address := fun e => hrv_ne_rt (ip6Of_inj e).symm
              simp [hne, hrouter_nz, hlm_val]
            · have hne_r : ip6Of router ≠ a := fun e => ha e.symm
              by_cases hav : a = ip6Of rv.address
              · subst hav; simp [ha, hne_r, hrv_nz]
              · have hne_v : ip6Of rv.address ≠ a := fun e => hav e.symm
                simp [ha, hne_r, hav, hne_v, inv.routers_eq]
          · intro i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
            dsimp only at hd1 hd2
            rw [hn1_dmap, List.getElem?_map] at hd1 hd2
            cases h1 : s.nd.dests.val[i]? with
            | none => rw [h1] at hd1; simp at hd1
            | some x1 =>
              rw [h1] at hd1; simp only [Option.map_some, Option.some.injEq] at hd1
              cases h2 : s.nd.dests.val[j]? with
              | none => rw [h2] at hd2; simp at hd2
              | some x2 =>
                rw [h2] at hd2; simp only [Option.map_some, Option.some.injEq] at hd2
                split_ifs at hd1 with hh1
                · subst hd1; simp [nd.NO_DEST6] at h1nz
                · split_ifs at hd2 with hh2
                  · subst hd2; simp [nd.NO_DEST6] at h2nz
                  · subst hd1; subst hd2; exact inv.dests_nodup i j hi hj hij x1 x2 h1 h2 h1nz h2nz
          · intro d hd hnz
            dsimp only at hd
            rw [hn1_dmap] at hd
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
            split_ifs at hnz ⊢ with hh
            · simp [nd.NO_DEST6] at hnz
            · exact inv.dests_nonmcast x hx hnz
          · intro a
            rw [hq1_eq, hqra_eq]; dsimp only
            rw [hn1_dmap, dests_find?_drop_router s.nd.dests.val rv.address hrv_nz
              (fun i j hi hj hij x y hx hy h1 h2 => inv.dests_nodup i j (by rw [dests_len_8] at hi; exact hi) (by rw [dests_len_8] at hj; exact hj) hij x y hx hy h1 h2) a]
            unfold _root_.Link.Nd.Host.DestinationCache.dropRouter
            rw [inv.dests_eq a]
        · have hrv_z : rv.address = 0#u128 := by by_contra h; exact hrv_nz h
          have hrv_nzb : ¬ ((rv.address != 0#u128) = true) := by simp [hrv_z]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hrv_nzb)]
          simp only [lift, Std.bind_ok]
          refine ⟨{ s.nd with generation := core.num.U64.wrapping_add s.nd.generation 1#u64 }, at2,
            [], q_ra, q_ra.nd.missedDeadline, rfl, hat2_lt, rfl, fun j hj _ r hr => hat0_ne j (by omega) r hr,
            .nil rfl, by simp, id, rfl, ?_, inv.dests_nodup, inv.dests_nonmcast, by rw [hqra_eq]; exact inv.dests_eq⟩
          intro a
          rw [hqra_eq]; dsimp only
          rw [find?_set_key nd.Router6.address s.nd.routers.val at2.val
            { address := router, since := s.now, lifetime_ms := lm, «until» := unt } (by omega)
            (fun i j hi hj hij x y hx hy h1 h2 => inv.routers_nodup i j (by omega) (by omega) hij x y hx hy h1 h2)
            (fun _ j hj _ x hx => hat0_ne j (by omega) x hx) a, hrv_el, hrv_z]
          by_cases ha : a = ip6Of router
          · subst ha; simp [hrouter_nz, hlm_val]
          · have hne : ip6Of router ≠ a := fun e => ha e.symm
            simp [ha, hne, inv.routers_eq]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hnotfound)]
        have hat0_lt2 : at0.val < 2 := by
          have : at0.val ≠ 2 := fun e => hnotfound (UScalar.eq_of_val_eq e)
          omega
        obtain ⟨r0, hr0, hr0_eq⟩ := hat0_lt hat0_lt2
        have hr0_el : s.nd.routers.val[at0.val]'(by omega) = r0 := by
          have h := List.getElem?_eq_getElem (by omega : at0.val < s.nd.routers.val.length)
          rw [hr0] at h; exact Option.some.inj h.symm
        have hother : ∀ j < 2, j ≠ at0.val → ∀ r, s.nd.routers.val[j]? = some r → r.address ≠ router := by
          intro j hj hjne r hr heq
          exact inv.routers_nodup j at0.val hj hat0_lt2 hjne r r0 hr hr0 (heq ▸ hrouter_nz) (hr0_eq ▸ hrouter_nz) (heq.trans hr0_eq.symm)
        refine ⟨s.nd, at0, [], q_ra, q_ra.nd.missedDeadline, rfl, hat0_lt2, rfl, hother,
          .nil rfl, by simp, id, rfl, ?_, inv.dests_nodup, inv.dests_nonmcast, by rw [hqra_eq]; exact inv.dests_eq⟩
        intro a
        rw [hqra_eq]; dsimp only
        rw [find?_set_key nd.Router6.address s.nd.routers.val at0.val
          { address := router, since := s.now, lifetime_ms := lm, «until» := unt } (by omega)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.routers_nodup i j (by omega) (by omega) hij x y hx hy h1 h2)
          (fun _ j hj hjne x hx => hother j (by omega) hjne x hx) a, hr0_el, hr0_eq]
        by_cases ha : a = ip6Of router
        · subst ha; simp [hrouter_nz, hlm_val]
        · have hne : ip6Of router ≠ a := fun e => ha e.symm
          simp [ha, hne, inv.routers_eq]
    obtain ⟨n_pre, at1, es, q1, m, hbr, hat1_lt, hn_pre_eq, hother, hruns, hsil, hm_mono, hq1_eq,
      hrouters_eq', hdests_nodup', hdests_nm', hdests_eq'⟩ := hbranch
    have hpre_r : n_pre.routers = s.nd.routers := by rw [hn_pre_eq]
    obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec n_pre.routers.to_slice at1
        { address := router, since := s.now, lifetime_ms := lm, «until» := unt }
        (by simp [Slice.length, Array.val_to_slice, routers_len_2]; omega))
    let r_arr : Std.Array nd.Router6 2#usize := arrayMutBack n_pre.routers sl1
    have hr_arr_val : r_arr.val = s.nd.routers.val.set at1.val
        { address := router, since := s.now, lifetime_ms := lm, «until» := unt } := by
      have hb : sl1.val = n_pre.routers.val.set at1.val
          { address := router, since := s.now, lifetime_ms := lm, «until» := unt } := by
        rw [hsl1v, slice_set_val, Array.val_to_slice]
      rw [arrayMutBack_val n_pre.routers sl1 (by rw [hb, List.length_set, routers_len_2]; rfl), hb, hpre_r]
    let s1 : ArrayLink := { s with nd := { n_pre with routers := r_arr } }
    have hs' := schedule_spec s1 unt
    let s' : ArrayLink := { s1 with due := if unt < s1.due then unt else s1.due }
    have hs'_due_val : s'.due.val = min s.due.val unt.val := by
      change (if unt < s.due then unt else s.due).val = min s.due.val unt.val
      by_cases h : unt < s.due
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
        have hlt : unt.val < s.due.val := h
        omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        have hge : s.due.val ≤ unt.val := Nat.not_lt.mp h
        omega
    have hs'_nd : s'.nd = { s.nd with routers := r_arr, dests := n_pre.dests, generation := n_pre.generation } := by
      change { n_pre with routers := r_arr } = _; rw [hn_pre_eq]
    have hnodup_r' : ∀ i j, i < 2 → j < 2 → i ≠ j →
        ∀ r1 r2, s'.nd.routers.val[i]? = some r1 → s'.nd.routers.val[j]? = some r2 →
          r1.address ≠ 0#u128 → r2.address ≠ 0#u128 → r1.address ≠ r2.address := by
      intro i j hi hj hij r1 r2 hr1 hr2 h1nz h2nz
      have hrs : s'.nd.routers = r_arr := by rw [hs'_nd]
      rw [hrs, hr_arr_val] at hr1 hr2
      by_cases hi1 : i = at1.val
      · subst hi1; rw [List.getElem?_set_self (by omega)] at hr1; cases hr1
        rw [List.getElem?_set_ne hij] at hr2
        exact Ne.symm (hother j hj (Ne.symm hij) r2 hr2)
      · rw [List.getElem?_set_ne (Ne.symm hi1)] at hr1
        by_cases hj1 : j = at1.val
        · subst hj1; rw [List.getElem?_set_self (by omega)] at hr2; cases hr2
          exact hother i hi hi1 r1 hr1
        · rw [List.getElem?_set_ne (Ne.symm hj1)] at hr2
          exact inv.routers_nodup i j hi hj hij r1 r2 hr1 hr2 h1nz h2nz
    have hrouters_f' : ∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 →
        r.since.val ≤ s.now.val ∧ r.until.val = activeAt (r.since.val + r.lifetime_ms.val) := by
      intro r hr hnz
      have hrs : s'.nd.routers = r_arr := by rw [hs'_nd]
      rw [hrs, hr_arr_val] at hr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      have hj2 : j < s.nd.routers.val.length := by simpa using hj
      by_cases hja : j = at1.val
      · subst hja; rw [List.getElem_set_self]; exact ⟨le_refl _, hunt_val⟩
      · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
        exact inv.routers_fields _ (List.getElem_mem hj2) hnz
    have hdue' : dueBound s' := by
      obtain ⟨h1, h2, h3, h4⟩ := inv.due_bound
      have hs'_due_le : s'.due.val ≤ s.due.val ∧ s'.due.val ≤ unt.val := by omega
      refine ⟨by rw [hs'_nd]; dsimp only; omega,
              fun i hi o ho ht => by rw [hs'_nd] at hi ho; exact Nat.le_trans hs'_due_le.1 (h2 i hi o ho ht),
              fun n hn hnz => by
                rw [hs'_nd] at hn ⊢
                obtain ⟨ha, hb⟩ := h3 n hn hnz
                exact ⟨Nat.le_trans hs'_due_le.1 ha, fun hwn => Nat.le_trans hs'_due_le.1 (hb hwn)⟩,
              fun r hr hnz => ?_⟩
      have hrs : s'.nd.routers = r_arr := by rw [hs'_nd]
      rw [hrs, hr_arr_val] at hr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      have hj2 : j < s.nd.routers.val.length := by simpa using hj
      by_cases hja : j = at1.val
      · subst hja; rw [List.getElem_set_self]; exact hs'_due_le.2
      · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
        exact Nat.le_trans hs'_due_le.1 (h4 _ (List.getElem_mem hj2) hnz)
    refine ⟨s', es, q1, ?_, ?_, hruns, hsil, ⟨m, hm_mono, hq1_eq⟩, ?_⟩
    · refine Eq.trans (congrArg (· >>= _) hbr) ?_
      rw [bind_tc_ok]
      change (do
        let (s1_, as_mut_back) ← Array.Insts.CoreConvertAsMutSlice.as_mut n_pre.routers
        let s2 ← Slice.update s1_ at1 { address := router, since := s.now, lifetime_ms := lm, «until» := unt }
        Link.schedule Mem { s with nd := { n_pre with routers := as_mut_back s2 } } unt) = ok s'
      rw [array_as_mut_eq, Std.bind_ok]
      change (do
        let s2 ← Slice.update n_pre.routers.to_slice at1 { address := router, since := s.now, lifetime_ms := lm, «until» := unt }
        Link.schedule Mem { s with nd := { n_pre with routers := arrayMutBack n_pre.routers s2 } } unt) = ok s'
      rw [hsl1, Std.bind_ok]
      exact hs'
    · change { s with nd := s'.nd, due := s'.due } = _
      rw [hs'_nd]
    · have hinv_m := inv.with_missedDeadline m (by rw [hqra_eq] at hm_mono; exact hm_mono)
      have hsf : s'.medium = s.medium ∧ s'.address = s.address ∧ s'.addresses = s.addresses ∧
          s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧ s'.keep_ms = s.keep_ms ∧
          s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
          s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len ∧
          s'.now = s.now ∧ s'.unheld_since = s.unheld_since ∧ s'.arp_due = s.arp_due :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [hq1_eq, hqra_eq] at hrouters_eq' hdests_eq' ⊢
      exact
        { hinv_m with
          medium := hsf.1.trans inv.medium
          station_hw := by rw [hsf.2.1]; exact inv.station_hw
          station_mac := by rw [hsf.2.1]; exact inv.station_mac
          station_timeout := by rw [hsf.2.2.2.2.2.1]; exact inv.station_timeout
          keep_ms_eq := by rw [hsf.2.2.2.2.2.1]; exact inv.keep_ms_eq
          transmits_eq := by rw [hs'_nd]; exact inv.transmits_eq
          dad_one := by rw [hs'_nd]; exact inv.dad_one
          loopback_s := by rw [hs'_nd]; exact inv.loopback_s
          clock_eq := by rw [hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.clock_eq
          addrs4_len := by rw [hsf.2.2.2.1]; exact inv.addrs4_len
          addrs4_nodup := by rw [hsf.2.2.1, hsf.2.2.2.1]; exact inv.addrs4_nodup
          addrs4_eq := by rw [hsf.2.2.1, hsf.2.2.2.1]; exact inv.addrs4_eq
          nb_nodup := by rw [hsf.2.2.2.2.1]; exact inv.nb_nodup
          nb_resolved_in_table := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_resolved_in_table
          table_in_nb := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_in_nb
          table_pro := by rw [hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_pro
          asked_bound := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.asked_bound
          nb_asked_le := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_asked_le
          unheld_le := by rw [hsf.2.2.2.2.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.unheld_le
          arp_due_bound := by rw [hsf.2.2.2.1, hsf.2.2.2.2.1, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact inv.arp_due_bound
          nb_want_unicast := by rw [hsf.2.2.2.2.1]; exact inv.nb_want_unicast
          owed_start_lt := by rw [hsf.2.2.2.2.2.2.2.1]; exact inv.owed_start_lt
          owed_len_le := by rw [hsf.2.2.2.2.2.2.2.2.1]; exact inv.owed_len_le
          owed_arp_rel := by rw [hsf.2.1, hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.1]; exact inv.owed_arp_rel
          owed_nd_rel := by
            obtain ⟨dr, lv, hp, hd, hl⟩ := hinv_m.owed_nd_rel
            rw [hsf.2.1, hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]
            exact ⟨dr, lv, hp, hd, hl.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h⟩
          owed_up_start_lt := by rw [hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_start_lt
          owed_up_len_le := by rw [hsf.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_len_le
          owed_up_eq := by rw [hsf.2.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_eq
          own_len_le := by rw [hs'_nd]; exact inv.own_len_le
          own_nonzero := by rw [hs'_nd]; exact inv.own_nonzero
          own_nodup := by rw [hs'_nd]; exact inv.own_nodup
          own_eq := by rw [hs'_nd]; exact inv.own_eq
          dups_mem := by rw [hs'_nd]; exact inv.dups_mem
          own_dad_inv := by rw [hs'_nd, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.own_dad_inv
          own_refused_inv := by (try rw [hs'_nd]); (try rw [hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]); exact inv.own_refused_inv
          active_count_lt := by rw [hs'_nd]; exact inv.active_count_lt
          cache_nodup := by rw [hs'_nd]; exact inv.cache_nodup
          cache_nonmcast := by rw [hs'_nd]; exact inv.cache_nonmcast
          cache_eq := by rw [hs'_nd]; exact inv.cache_eq
          cache_fields := by rw [hs'_nd, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.cache_fields
          cache_failed := by rw [hs'_nd]; exact inv.cache_failed
          nd_cooldown := by rw [hs'_nd, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nd_cooldown
          owedNs_perm := by rw [hs'_nd]; exact inv.owedNs_perm
          nsTimes_bound := by rw [hs'_nd]; exact inv.nsTimes_bound
          ns_unheld_le := by rw [hs'_nd, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.ns_unheld_le
          cache_spaced_le_since := by rw [hs'_nd]; exact inv.cache_spaced_le_since
          retransChangedAt_le := by rw [hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.retransChangedAt_le
          routers_nodup := hnodup_r'
          routers_eq := by intro a; rw [hs'_nd]; dsimp only; rw [hr_arr_val]; exact hrouters_eq' a
          routers_fields := by rw [hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hrouters_f'
          dests_nodup := by rw [hs'_nd]; exact hdests_nodup'
          dests_nonmcast := by rw [hs'_nd]; exact hdests_nm'
          dest_next_lt := by rw [hs'_nd]; exact inv.dest_next_lt
          dests_eq := by rw [hs'_nd]; exact hdests_eq'
          vars_eq := by rw [hs'_nd]; exact inv.vars_eq
          mtu_bounds := by rw [hs'_nd]; exact inv.mtu_bounds
          retrans_bounds := by rw [hs'_nd]; exact inv.retrans_bounds
          reachable_bounds := by rw [hs'_nd]; exact inv.reachable_bounds
          enabled_eq := by rw [hs'_nd]; exact inv.enabled_eq
          enabled_inv := by rw [hs'_nd, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.enabled_inv
          rs_len := by rw [hs'_nd, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_len
          rs_last := by rw [hs'_nd, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_last
          rs_solicit_at := by rw [hs'_nd]; exact inv.rs_solicit_at
          due_bound := hdue' }

/-! ### Core ND helpers: `same_reach`, `note_ns_evicted`, `report`, `parameters`, `missedAt` -/

theorem same_reach_spec (a b : nd.Reach) :
    discovery.same_reach a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> rfl

theorem note_ns_evicted_spec (s : ArrayLink) (ns_spaced_from : When) :
    discovery.Link.note_ns_evicted Mem s ns_spaced_from =
      ok { s with nd := { s.nd with ns_unheld := whenMax s.nd.ns_unheld ns_spaced_from } } := by
  unfold discovery.Link.note_ns_evicted
  rw [when_latest_spec, Std.bind_ok]; rfl

/-- Read `nd.Actions` to the RFC action list, matching `LinkNdHostRfc`'s `actions⟦·⟧`. -/
def readActions (a : nd.Actions) : List _root_.Link.Nd.Host.Action :=
  (match a.routers with | .Remove => [.removeRouter] | .Keep => []) ++
  (match a.solicit with | .Multicast => [.multicastNs] | .Unicast => [.unicastNs] | .Nothing => []) ++
  (match a.queued with | .Send => [.sendQueued] | .Unreachable => [.addressUnreachable] | .Keep => [])

/-- Read `discovery.Confirmed` to `Bool`. -/
def readConfirmed : discovery.Confirmed → Bool
  | .No => false
  | .Yes => true

theorem readReach_inj {a b : nd.Reach} (h : readReach a = readReach b) : a = b := by
  cases a <;> cases b <;> simp [readReach] at h ⊢

/-- If `missedAt c q.nd s.now.val m` holds and the `dropped` expired-anycast list of
`inv.owed_nd_rel` is nonempty, then `m = true` (because any entry in `dropped` already makes
`q.nd.missedDeadline = true ∨ q.nd.Overdue c s.now.val`). -/
theorem missedAt_of_dropped_mem {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {m : Bool} (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m)
    {dropped live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm (dropped ++ live))
    (hdrop : ∀ x ∈ dropped, q.nd.missedDeadline = true ∨
      ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
        (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
          (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
        x.received + 1000 < s.now.val))
    {x : _root_.Link.Calls.Solicited} (hx : x ∈ dropped) :
    m = true := by
  unfold _root_.Link.Calls.missedAt at hm
  rw [hm]
  rcases hdrop x hx with hmd | ⟨hanyc, hres, hexp⟩
  · exact Or.inl hmd
  · right
    refine ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ?_, hanyc, hres, hexp⟩)))⟩
    exact hperm.symm.subset (List.mem_append_left live hx)

theorem report_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) :
    ∃ rep, discovery.Link.report Mem s address = ok rep ∧
      rep.map readAddressReport = q.reportOf (bytes16 address) := by
  unfold discovery.Link.report _root_.Link.Calls.State.reportOf
  obtain ⟨at', hat', hat'_le, hat'_lt, hat'_ne⟩ := own_place_spec s.nd address inv.own_len_le
  rw [hat', Std.bind_ok]
  have hown_len : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
    rw [List.length_take, own_len_4]; have := inv.own_len_le; omega
  have htake_get : ∀ j < s.nd.own_len.val, (s.nd.own.val.take s.nd.own_len.val)[j]? = s.nd.own.val[j]? := by
    intro j hj; rw [List.getElem?_take_of_lt hj]
  have hp1_eq : ∀ p : _root_.Link.Nd.Ip6 × Bool, p.1.toList = bytes16 address → p.1 = ip6Of address := by
    intro p htl
    apply Vector.ext; intro i hi
    have h1 := congrArg (fun l => l[i]?) (htl.trans (ip6Of_toList address).symm)
    have hlen1 : p.1.toList.length = 16 := by simp
    have hlen2 : (ip6Of address).toList.length = 16 := by simp
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some.inj h1
  have hany_from : ∀ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned → o.address = address →
      ∃ x ∈ q.nd.own, x.address.toList = bytes16 address ∧ ∃ dep, x.status = .assigned dep := by
    intro o ho hst ha
    rw [inv.own_eq]
    refine ⟨⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩, ?_, ?_, false, rfl⟩
    · exact List.mem_filterMap.mpr ⟨o, ho, by simp [hst]⟩
    · rw [ha]; exact ip6Of_toList address
  have hany_to : ∀ x ∈ q.nd.own, x.address.toList = bytes16 address →
      (∃ dep, x.status = .assigned dep) →
      ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned ∧ o.address = address := by
    intro x hx ha ⟨dep, hdep⟩
    rw [inv.own_eq] at hx
    obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hx
    cases hst : o.state <;> simp [hst] at hfm
    · subst hfm; simp at hdep
    · subst hfm; simp only [ip6Of_toList] at ha
      exact ⟨o, ho, hst, bytes16_inj ha⟩
  by_cases heq : at' = s.nd.own_len
  · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
    have hno : ∀ o ∈ s.nd.own.val.take s.nd.own_len.val, o.address ≠ address := by
      intro o ho
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
      have hj' : j < s.nd.own_len.val := by omega
      have hget : s.nd.own.val[j]? = some ((s.nd.own.val.take s.nd.own_len.val)[j]'hj) := by
        rw [← htake_get j hj', List.getElem?_eq_getElem hj]
      exact fun h => hat'_lt j (by rw [heq]; exact hj') (by rw [hget, Option.map_some, h])
    refine ⟨none, rfl, ?_⟩
    simp only [Option.map_none]
    split_ifs with h
    · exfalso
      obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      cases hsx : x.status with
      | tentative _ => simp [hsx] at hp
      | assigned dep =>
        obtain ⟨o, ho, _, ha⟩ := hany_to x hx hp.1 ⟨dep, hsx⟩
        exact hno o ho ha
    · cases hf : q.dups.find? (fun d => d.1.toList == bytes16 address) with
      | none => rfl
      | some p =>
        exfalso
        have hp := List.find?_some hf; simp only [beq_iff_eq] at hp
        have hmem := List.mem_of_find?_eq_some hf
        have hp1 := hp1_eq p hp
        obtain ⟨o, ho, _, hip⟩ := (inv.dups_mem (ip6Of address)).mp ⟨p.2, by cases p; dsimp only at hp1; subst hp1; exact hmem⟩
        exact hno o ho (ip6Of_inj hip)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false heq), mem_own_ref, Std.bind_ok]
    have hat'_lt' : at'.val < s.nd.own_len.val := by
      have hne : at'.val ≠ s.nd.own_len.val := fun e => heq (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨o, ho_get, ho_addr⟩ := hat'_ne hat'_lt'
    obtain ⟨o0, ho0, ho0v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, own_len_4]; have := inv.own_len_le; omega))
    have ho0_eq : o0 = o := by
      have h := List.getElem?_eq_getElem (by rw [own_len_4]; have := inv.own_len_le; omega : at'.val < s.nd.own.val.length)
      rw [ho_get] at h; simp only [Array.val_to_slice] at ho0v; rw [ho0v]; exact Option.some.inj h.symm
    rw [ho0_eq] at ho0
    rw [ho0, Std.bind_ok]
    have ho_mem : o ∈ s.nd.own.val.take s.nd.own_len.val := by
      rw [← htake_get at'.val hat'_lt'] at ho_get
      exact List.mem_of_getElem? ho_get
    have huniq : ∀ o' ∈ s.nd.own.val.take s.nd.own_len.val, o'.address = address → o' = o := by
      intro o' ho' ha'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho'
      have hj' : j < s.nd.own_len.val := by omega
      have hget_at : (s.nd.own.val.take s.nd.own_len.val)[at'.val]'(by omega) = o := by
        have h := List.getElem?_eq_getElem (by omega : at'.val < (s.nd.own.val.take s.nd.own_len.val).length)
        rw [htake_get at'.val hat'_lt', ho_get] at h; exact Option.some.inj h.symm
      have hmap_nd := inv.own_nodup
      have hjeq : j = at'.val := by
        by_contra hne
        have hinj := List.nodup_iff_injective_getElem.mp hmap_nd
        have heq_fin : (⟨j, by rw [List.length_map, hown_len]; omega⟩ : Fin ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).length) =
            ⟨at'.val, by rw [List.length_map, hown_len]; omega⟩ := hinj (by
          simp only [List.getElem_map]; rw [hget_at, ho_addr]; exact ha')
        exact hne (congrArg Fin.val heq_fin)
      subst hjeq; exact hget_at
    cases hst : o.state with
    | Assigned =>
      refine ⟨some (.Assigned address), rfl, ?_⟩
      split_ifs with h
      · rfl
      · exfalso; apply h
        rw [List.any_eq_true]
        obtain ⟨x, hx, ha, dep, hdep⟩ := hany_from o ho_mem hst ho_addr
        exact ⟨x, hx, by simp [ha, hdep]⟩
    | Tentative =>
      refine ⟨none, rfl, ?_⟩
      simp only [Option.map_none]
      split_ifs with h
      · exfalso
        obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        cases hsx : x.status with
        | tentative _ => simp [hsx] at hp
        | assigned dep =>
          obtain ⟨o', ho', hs', ha'⟩ := hany_to x hx hp.1 ⟨dep, hsx⟩
          have := huniq o' ho' ha'; subst this; simp [hst] at hs'
      · cases hf : q.dups.find? (fun d => d.1.toList == bytes16 address) with
        | none => rfl
        | some p =>
          exfalso
          have hp := List.find?_some hf; simp only [beq_iff_eq] at hp
          have hmem := List.mem_of_find?_eq_some hf
          have hp1 := hp1_eq p hp
          obtain ⟨o', ho', hs', hip⟩ := (inv.dups_mem (ip6Of address)).mp ⟨p.2, by cases p; dsimp only at hp1; subst hp1; exact hmem⟩
          have := huniq o' ho' (ip6Of_inj hip); subst this; simp [hst] at hs'
    | Duplicate =>
      refine ⟨some (.Duplicate address false), rfl, ?_⟩
      split_ifs with h
      · exfalso
        obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        cases hsx : x.status with
        | tentative _ => simp [hsx] at hp
        | assigned dep =>
          obtain ⟨o', ho', hs', ha'⟩ := hany_to x hx hp.1 ⟨dep, hsx⟩
          have := huniq o' ho' ha'; subst this; simp [hst] at hs'
      · cases hf : q.dups.find? (fun d => d.1.toList == bytes16 address) with
        | none =>
          exfalso
          obtain ⟨d, hd⟩ := (inv.dups_mem (ip6Of address)).mpr ⟨o, ho_mem, hst, ho_addr ▸ rfl⟩
          have hnone := List.find?_eq_none.mp hf (ip6Of address, d) hd
          simp [ip6Of_toList] at hnone
        | some p =>
          have hd_f : p.2 = false := inv.dups_false p (List.mem_of_find?_eq_some hf)
          cases p with
          | mk p1 p2 => dsimp only at hd_f ⊢; subst hd_f; rfl

theorem parameters_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ p, discovery.Link.parameters Mem s = ok p ∧
      readParameters p = q.nd.vars.parameters := by
  unfold discovery.Link.parameters
  exact ⟨{ link_mtu := s.nd.link_mtu, cur_hop_limit := s.nd.cur_hop_limit }, rfl,
    by rw [inv.vars_eq]; rfl⟩

/-- Relaxed `NdNaRel` where the target-link clause (clause 5) is skipped for `out.destination = dst`
so `resolve_owed_na` can repair it right after a Neighbor Cache entry resolves. -/
def NdNaRelExcept (dst : U128) (c : _root_.Link.Calls.Config) (q : _root_.Link.Calls.State)
    (mac : Std.Array U8 6#usize) (out : ndwire.NdOut) (sol : _root_.Link.Calls.Solicited) : Prop :=
  let anyc := q.nd.own.any fun o => o.address == sol.target && o.anycast
  let rep := _root_.Link.Nd.Host.naReply false (macOf mac) sol.ip.src sol.ip.dst sol.target anyc false true
  sol.received ≤ q.arp.clock ∧
  (∃ target : U128, ip6Of target = sol.target ∧
    out.header = .NeighborAdvertisement rep.router rep.solicited rep.override target ∧
    out.source = target) ∧
  ip6Of out.destination = rep.destination ∧
  (out.option = if rep.tlla.isSome then .Target else .Nothing) ∧
  (out.destination ≠ dst →
    match out.target_link with
    | .Known =>
        if _root_.Link.Nd.isMulticast rep.destination then
          macOf out.to = _root_.Link.Nd.multicastMac rep.destination
        else
          ∀ en, q.nd.cache rep.destination = some en → en.reach ≠ .incomplete →
            en.linkAddr = some (macOf out.to)
    | .Resolve =>
        _root_.Link.Nd.isMulticast rep.destination = false ∧
        (q.nd.cache rep.destination).all (·.reach == .incomplete) = true) ∧
  (if anyc then ∃ t : U64, out.anycast_at = .At t ∧ t.val = sol.received
   else out.anycast_at = .Never) ∧
  q.nd.assigned sol.target = true ∧
  _root_.Link.Nd.isMulticast sol.target = false ∧
  _root_.Link.Nd.isUnspecified sol.target = false ∧
  _root_.Link.Nd.isLoopback sol.ip.src = false ∧
  _root_.Link.Nd.isMulticast sol.ip.src = false ∧
  _root_.Link.byteAt sol.icmp 0 = _root_.Link.Nd.Kind.neighborSolicitation.type ∧
  _root_.Link.Nd.commonBroken .neighborSolicitation sol.ip sol.icmp = [] ∧
  _root_.Link.Nd.ip6At sol.icmp 8 = sol.target

theorem ndNaRel_to_except (dst : U128) {c q mac out sol} (h : NdNaRel c q mac out sol) :
    NdNaRelExcept dst c q mac out sol :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ => h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem ndNaRelExcept_to_full {dst c q mac out sol}
    (h : NdNaRelExcept dst c q mac out sol) (hne : out.destination ≠ dst) :
    NdNaRel c q mac out sol :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1 hne, h.2.2.2.2.2⟩

theorem resolve_owed_na_loop_repair {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    (dst : U128) (en : nd.Entry)
    (hdst_ne : dst ≠ nd.ALL_NODES)
    (hreach : en.reach ≠ .Incomplete)
    (hcache : q.nd.cache (ip6Of dst) = some (readEntry en))
    (hnm_dst : dst.val / 2 ^ 120 ≠ 0xff) :
    ∀ (m : Nat) (s : ArrayLink) (k : Usize),
      q.arp.clock = s.now.val →
      s.owed_start.val < 8 →
      s.owed_len.val ≤ 8 →
      List.Forall₂ (ArpOwedRel (s.address.val.map _root_.Link.ofWire))
        (owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) q.arp.owed →
      (∃ dropped live1 live2,
        q.nd.owedNa.Perm (dropped ++ (live1 ++ live2)) ∧
        (∀ x ∈ dropped, q.nd.missedDeadline = true ∨
          ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
            (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
              (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
            x.received + 1000 < s.now.val)) ∧
        List.Forall₂ (NdNaRel c q s.address)
          (owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val)) live1 ∧
        List.Forall₂ (NdNaRelExcept dst c q s.address)
          (owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val)) live2) →
      k.val ≤ s.owed_len.val →
      s.owed_len.val - k.val = m →
      ∃ s' : ArrayLink,
        discovery.Link.resolve_owed_na_loop Mem s s.now dst en.link 8#usize k =
          ok (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
            s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
            s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
            s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_start.val < 8 ∧
        (s'.owed_len.val ≤ 8 ∧ s'.owed_len.val ≤ s.owed_len.val) ∧
        List.Forall₂ (ArpOwedRel (s'.address.val.map _root_.Link.ofWire))
          (owedArps (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) q.arp.owed ∧
        (∃ dropped live,
          q.nd.owedNa.Perm (dropped ++ live) ∧
          (∀ x ∈ dropped, q.nd.missedDeadline = true ∨
            ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
              (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
                (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
              x.received + 1000 < s'.now.val)) ∧
          List.Forall₂ (NdNaRel c q s'.address)
            (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live) := by
  intro m
  induction m with
  | zero =>
    intro s k hclk hs hlen harp hnd hk hm
    rw [discovery.Link.resolve_owed_na_loop.eq_1]
    have hnot : ¬ (k < s.owed_len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    obtain ⟨dropped, live1, live2, hperm, hdrop, hl1, hl2⟩ := hnd
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by
      simp [ringElems]
    have hdrop_nil : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val = [] :=
      List.drop_eq_nil_of_le (by omega)
    have htake_all : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val =
        ringElems s.owed.val s.owed_start.val s.owed_len.val 8 :=
      List.take_of_length_le (by omega)
    rw [hdrop_nil] at hl2
    simp only [owedNds, List.filterMap_nil] at hl2
    cases hl2
    rw [htake_all] at hl1
    simp only [List.append_nil] at hperm
    exact ⟨s, rfl, rfl, hs, ⟨hlen, le_refl _⟩, harp, ⟨dropped, live1, hperm, hdrop, hl1⟩⟩
  | succ m ih =>
    intro s k hclk hs hlen harp hnd hk hm
    rw [discovery.Link.resolve_owed_na_loop.eq_1]
    have hlt : k < s.owed_len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have h8v : (8#usize).val = 8 := rfl
    have h1v : (1#usize).val = 1 := rfl
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize hs (by omega) (by decide)
    rw [h8v] at hidxv
    rw [hidx, Std.bind_ok, mem_owed_ref, Std.bind_ok]
    have hidx8 : idx.val < 8 := by rw [hidxv]; exact Nat.mod_lt _ (by decide)
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; exact hidx8))
    rw [hitem, Std.bind_ok]
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by
      simp [ringElems]
    have hitem_eq : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
      simp only [ringElems, List.getElem_map, List.getElem_range]
      rw [← hidxv]; simp only [Array.val_to_slice] at hitemv
      rw [hitemv, LinkStationSend.getD_eq _ _ _ (by rw [owed_len_8]; exact hidx8)]
    have hdrop_cons : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val =
        item :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
      rw [← hitem_eq]; exact List.drop_eq_getElem_cons (by omega)
    have htake_succ : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take (k.val + 1) =
        (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++ [item] := by
      rw [← hitem_eq, List.take_succ_eq_append_getElem (by omega)]
    obtain ⟨dropped, live1, live2, hperm, hdrop, hl1, hl2⟩ := hnd
    cases item with
    | Arp a =>
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
      have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
      have ⟨hk1le, hk1rem⟩ := nat_sub_succ hk1e hk hm
      have hl1' : List.Forall₂ (NdNaRel c q s.address)
          (owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k1.val)) live1 := by
        rw [hk1e, htake_succ, owedNds_append]; simp only [owedNds, List.filterMap_cons, List.filterMap_nil, List.append_nil]; exact hl1
      have hl2' : List.Forall₂ (NdNaRelExcept dst c q s.address)
          (owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k1.val)) live2 := by
        rw [hdrop_cons] at hl2; simp [owedNds, List.filterMap_cons] at hl2; rw [hk1e]; exact hl2
      obtain ⟨s', hs', hs'_eq, hst', hlen', harp', hnd'⟩ :=
        ih s k1 hclk hs hlen harp ⟨dropped, live1, live2, hperm, hdrop, hl1', hl2'⟩ hk1le hk1rem
      exact ⟨s', by simp only [hk1, Std.bind_ok, hs'], hs'_eq, hst', hlen', harp', hnd'⟩
    | Nd out =>
      rw [hdrop_cons] at hl2
      simp only [owedNds, List.filterMap_cons] at hl2
      cases hl2 with
      | cons hrel_out hl2_tail =>
        rename_i sol live2'
        have hsplit_r : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
            (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++
              Owed.Nd out :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
          rw [← hdrop_cons, List.take_append_drop]
        by_cases hdeq : out.destination = dst
        · simp only [hdeq, ↓reduceIte]
          have hexp : ∃ (w : When) (expired : Bool),
              (match out.anycast_at with
               | When.Never => ok (When.Never, false)
               | When.At t => do
                   let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
                   let expired1 ← elapsed s.now t i
                   ok (out.anycast_at, expired1)) = ok (w, expired) ∧
              w = out.anycast_at ∧
              (expired = true ↔ ∃ t : U64, out.anycast_at = .At t ∧ t.val + 1001 ≤ s.now.val) := by
            cases hat : out.anycast_at with
            | Never => exact ⟨When.Never, false, rfl, rfl, by simp⟩
            | At t =>
              obtain ⟨c1, hc1, hc1v⟩ := LinkStationSend.ok_of_spec
                (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64) (by
                  simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; scalar_tac))
              have hc1_val : c1.val = 1001 := by
                have h1000 : nd.MAX_RTR_SOLICITATION_DELAY_MS.val = 1000 := by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]
                have h1 : (1#u64).val = 1 := rfl
                omega
              have hb := elapsed_spec s.now t c1
              refine ⟨When.At t, decide (t.val + c1.val ≤ s.now.val), by simp only [hc1, hb, Std.bind_ok], rfl, ?_⟩
              simp [hc1_val]
          obtain ⟨w, expired, hexp_eq, hw_eq, hexp_iff⟩ := hexp
          have hre_ne : (readEntry en).reach ≠ .incomplete := by
            cases hrc : en.reach <;> simp [readEntry, readReach, hrc] at hreach ⊢
          have hre_link : (readEntry en).linkAddr = some (macOf en.link) := by
            cases hrc : en.reach <;> simp [readEntry, hrc] at hreach ⊢
          have hsrc_eq : ip6Of out.destination = sol.ip.src := by
            have h3 := hrel_out.2.2.1
            dsimp only [_root_.Link.Nd.Host.naReply] at h3
            by_cases hunspec : sol.ip.src = _root_.Link.Nd.unspecified
            · simp only [hunspec, ↓reduceIte] at h3
              exact absurd (ip6Of_inj (h3.trans ip6Of_allNodes.symm)) (hdeq ▸ hdst_ne)
            · simp only [hunspec, ↓reduceIte] at h3; exact h3
          cases hexp_b : expired with
          | true =>
            obtain ⟨t, ht_eq, ht_le⟩ := hexp_iff.mp hexp_b
            obtain ⟨item', s1, hpop, hs1_st, hs1_len, hs1_eq, _, hs1_ring⟩ :=
              pop_owed_spec s k hs hlen (by omega)
            have hanyc : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true ∧ t.val = sol.received := by
              have ha := hrel_out.2.2.2.2.2.1
              split_ifs at ha with h
              · obtain ⟨t', ht', ht'v⟩ := ha; rw [ht_eq] at ht'; cases ht'; exact ⟨h, ht'v⟩
              · rw [ht_eq] at ha; cases ha
            have hperm1 : q.nd.owedNa.Perm ((sol :: dropped) ++ (live1 ++ live2')) := by
              have hmove : (dropped ++ (live1 ++ sol :: live2')).Perm ((sol :: dropped) ++ (live1 ++ live2')) := by
                have h1 : dropped ++ (live1 ++ sol :: live2') = (dropped ++ live1) ++ sol :: live2' := by simp [List.append_assoc]
                have h2 : (sol :: dropped) ++ (live1 ++ live2') = sol :: ((dropped ++ live1) ++ live2') := by simp [List.append_assoc]
                rw [h1, h2]; exact List.perm_middle
              exact hperm.trans hmove
            have harps1 : owedArps (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
                owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
              rw [hs1_ring]; conv_rhs => rw [hsplit_r]
              rw [owedArps_append, owedArps_append]; simp [owedArps, List.filterMap_cons]
            have htk_len : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val).length = k.val := by
              rw [List.length_take, hrl]; omega
            have htk1 : (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8).take k.val =
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val := by
              rw [hs1_ring, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
            have hdr1 : (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8).drop k.val =
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
              rw [hs1_ring, List.drop_append_of_le_length (by omega)]; simp [htk_len]
            have hs1_now : s1.now = s.now := by rw [hs1_eq]
            have hs1_addr : s1.address = s.address := by rw [hs1_eq]
            have ⟨hkle1, hrem1⟩ := nat_sub_sub_one hs1_len hk hm
            obtain ⟨s', hs', hs'_eq, hst', hlen', harp', hnd'⟩ :=
              ih s1 k (by rw [hs1_now]; exact hclk) hs1_st (by omega)
                (by rw [hs1_addr, harps1]; exact harp)
                ⟨sol :: dropped, live1, live2', hperm1, fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · refine Or.inr ⟨hanyc.1, Or.inr ?_, by rw [hs1_now]; omega⟩
                    rw [← hsrc_eq, hdeq, hcache]; simp [hre_ne]
                  · simpa [hs1_now] using hdrop x hx',
                  by rw [hs1_addr, htk1]; exact hl1,
                  by rw [hs1_addr, hdr1]; exact hl2_tail⟩
                hkle1 hrem1
            refine ⟨s', ?_, by rw [hs'_eq, hs1_eq], hst', ⟨hlen'.1, by omega⟩, harp', hnd'⟩
            refine Eq.trans (congrArg (· >>= _) hexp_eq) ?_
            rw [bind_tc_ok]
            change (if expired = true then do let (_, self1) ← Link.pop_owed Mem s k; discovery.Link.resolve_owed_na_loop Mem self1 s.now dst en.link 8#usize k else _) = _
            rw [hexp_b, ite_eq_left_of_eq_true _ _ (eq_true rfl), hpop, bind_tc_ok]
            change discovery.Link.resolve_owed_na_loop Mem s1 s.now dst en.link 8#usize k = _
            rw [← hs1_now]; exact hs'
          | false =>
            let out' : ndwire.NdOut := { out with «to» := en.link, anycast_at := w, target_link := .Known }
            obtain ⟨s2, hs2, hs2v⟩ := LinkStationSend.ok_of_spec
              (Slice.update_spec s.owed.to_slice idx (Owed.Nd out') (by simp [Slice.length, Array.val_to_slice, owed_len_8]; omega))
            obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
              (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
            have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
            let s1 : ArrayLink := { s with owed := arrayMutBack s.owed s2 }
            have hs1_len_eq : s1.owed_len = s.owed_len := rfl
            have hs1_val : s1.owed.val = s.owed.val.set ((s.owed_start.val + k.val) % 8) (Owed.Nd out') := by
              have hpl : s2.val = s.owed.val.set idx.val (Owed.Nd out') := by
                rw [hs2v, slice_set_val, Array.val_to_slice]
              change (arrayMutBack s.owed s2).val = _
              rw [arrayMutBack_val s.owed s2 (by rw [hpl, List.length_set, owed_len_8]; rfl), hpl, hidxv]
            have htk_len : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val).length = k.val := by
              rw [List.length_take, hrl]; omega
            have hs1_ring : ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8 =
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++
                  Owed.Nd out' :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
              change ringElems s1.owed.val s.owed_start.val s.owed_len.val 8 = _
              rw [hs1_val, ringElems_set_at _ _ _ _ _ _ (owed_len_8 s) hs hlen (by omega)]
              conv_lhs => rw [hsplit_r]
              rw [List.set_append, ite_eq_right (by omega : ¬ k.val < ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val).length),
                  htk_len, Nat.sub_self, List.set_cons_zero]
            have harps1 : owedArps (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
                owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
              rw [hs1_ring]; conv_rhs => rw [hsplit_r]
              rw [owedArps_append, owedArps_append]; simp [owedArps, List.filterMap_cons]
            have hrel' : NdNaRel c q s.address out' sol := by
              obtain ⟨h1, h2, h3, h4, _, h6⟩ := hrel_out
              refine ⟨h1, h2, h3, h4, ?_, by simpa [out', hw_eq] using h6⟩
              dsimp only [out']
              have hdst_rep : ip6Of dst = (_root_.Link.Nd.Host.naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target
                  (q.nd.own.any fun o => o.address == sol.target && o.anycast) false true).destination := by
                rw [← hdeq]; exact h3
              have hmc_f := isMulticast_ip6Of_false dst hnm_dst
              rw [hdst_rep] at hmc_f
              rw [hmc_f]; simp only [Bool.false_eq_true, ↓reduceIte]
              intro en' hen' _
              rw [← hdst_rep, hcache] at hen'; cases hen'; exact hre_link
            have htk1 : (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8).take k1.val =
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++ [Owed.Nd out'] := by
              rw [hs1_ring, hk1e]
              have h1 : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++
                  Owed.Nd out' :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) =
                  ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++ [Owed.Nd out']) ++
                    (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by simp
              rw [h1, List.take_append_of_le_length (by simp [htk_len]), List.take_of_length_le (by simp [htk_len])]
            have hdr1 : (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8).drop k1.val =
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
              rw [hs1_ring, hk1e]
              have h1 : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++
                  Owed.Nd out' :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) =
                  ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++ [Owed.Nd out']) ++
                    (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by simp
              rw [h1, List.drop_append_of_le_length (by simp [htk_len])]
              simp [htk_len]
            have ⟨hk1le, hk1rem⟩ := nat_sub_succ hk1e hk hm
            rw [← hs1_len_eq] at hk1le hk1rem
            have hperm1 : q.nd.owedNa.Perm (dropped ++ ((live1 ++ [sol]) ++ live2')) := by
              simpa [List.append_assoc] using hperm
            obtain ⟨s', hs', hs'_eq, hst', hlen', harp', hnd'⟩ :=
              ih s1 k1 hclk hs hlen (by rw [harps1]; exact harp)
                ⟨dropped, live1 ++ [sol], live2', hperm1, hdrop,
                  by rw [htk1, owedNds_append]; exact list_forall2_append hl1 (List.Forall₂.cons hrel' List.Forall₂.nil),
                  by rw [hdr1]; exact hl2_tail⟩
                hk1le hk1rem
            refine ⟨s', ?_, by rw [hs'_eq], hst', ⟨hlen'.1, by rw [← hs1_len_eq]; exact hlen'.2⟩, harp', hnd'⟩
            refine Eq.trans (congrArg (· >>= _) hexp_eq) ?_
            rw [bind_tc_ok]
            have hout_eq : { out with destination := dst, «to» := en.link, anycast_at := w, target_link := .Known } = out' := by
              simp [out', hdeq]
            change (if expired = true then _ else do
              let (s1_, as_mut_back) ← Array.Insts.CoreConvertAsMutSlice.as_mut s.owed
              let s2_ ← Slice.update s1_ idx (Owed.Nd { out with destination := dst, «to» := en.link, anycast_at := w, target_link := .Known })
              let k1_ ← k + 1#usize
              discovery.Link.resolve_owed_na_loop Mem { s with owed := as_mut_back s2_ } s.now dst en.link 8#usize k1_) = _
            rw [hexp_b, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), array_as_mut_eq, bind_tc_ok, hout_eq]
            change (do
              let s2_ ← Slice.update s.owed.to_slice idx (Owed.Nd out')
              let k1_ ← k + 1#usize
              discovery.Link.resolve_owed_na_loop Mem { s with owed := arrayMutBack s.owed s2_ } s.now dst en.link 8#usize k1_) = _
            rw [hs2, bind_tc_ok, hk1, bind_tc_ok]; exact hs'
        · simp only [hdeq, ↓reduceIte]
          obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
          have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
          have ⟨hk1le, hk1rem⟩ := nat_sub_succ hk1e hk hm
          have hrel_full := ndNaRelExcept_to_full hrel_out hdeq
          have hperm1 : q.nd.owedNa.Perm (dropped ++ ((live1 ++ [sol]) ++ live2')) := by
            simpa [List.append_assoc] using hperm
          obtain ⟨s', hs', hs'_eq, hst', hlen', harp', hnd'⟩ :=
            ih s k1 hclk hs hlen harp
              ⟨dropped, live1 ++ [sol], live2', hperm1, hdrop,
                by rw [hk1e, htake_succ, owedNds_append]; exact list_forall2_append hl1 (List.Forall₂.cons hrel_full List.Forall₂.nil),
                by rw [hk1e]; exact hl2_tail⟩
              hk1le hk1rem
          exact ⟨s', by simp only [hk1, Std.bind_ok, hs'], hs'_eq, hst', hlen', harp', hnd'⟩

theorem resolve_owed_na_repair_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (dst : U128) (en : nd.Entry)
    (hclk : q.arp.clock = s.now.val)
    (hs : s.owed_start.val < 8)
    (hlen : s.owed_len.val ≤ 8)
    (harp : List.Forall₂ (ArpOwedRel (s.address.val.map _root_.Link.ofWire))
      (owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) q.arp.owed)
    (hnd : ∃ dropped live,
      q.nd.owedNa.Perm (dropped ++ live) ∧
      (∀ x ∈ dropped, q.nd.missedDeadline = true ∨
        ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s.now.val)) ∧
      List.Forall₂ (NdNaRelExcept dst c q s.address)
        (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live)
    (hcache : en.reach ≠ .Incomplete → dst ≠ nd.ALL_NODES → q.nd.cache (ip6Of dst) = some (readEntry en))
    (hnm_dst : dst.val / 2 ^ 120 ≠ 0xff)
    (hinc_full : en.reach = .Incomplete ∨ s.owed_len = 0#usize ∨ dst = nd.ALL_NODES →
      ∃ dropped live,
        q.nd.owedNa.Perm (dropped ++ live) ∧
        (∀ x ∈ dropped, q.nd.missedDeadline = true ∨
          ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
            (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
              (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
            x.received + 1000 < s.now.val)) ∧
        List.Forall₂ (NdNaRel c q s.address)
          (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live) :
    ∃ s', discovery.Link.resolve_owed_na Mem s s.now dst en = ok s' ∧
      s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
      s'.owed_start.val < 8 ∧
      (s'.owed_len.val ≤ 8 ∧ s'.owed_len.val ≤ s.owed_len.val) ∧
      List.Forall₂ (ArpOwedRel (s'.address.val.map _root_.Link.ofWire))
        (owedArps (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) q.arp.owed ∧
      (∃ dropped live,
        q.nd.owedNa.Perm (dropped ++ live) ∧
        (∀ x ∈ dropped, q.nd.missedDeadline = true ∨
          ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
            (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
              (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
            x.received + 1000 < s'.now.val)) ∧
        List.Forall₂ (NdNaRel c q s'.address)
          (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live) := by
  unfold discovery.Link.resolve_owed_na
  by_cases hinc : en.reach = .Incomplete
  · exact ⟨s, by simp [hinc], rfl, hs, ⟨hlen, le_refl _⟩, harp, hinc_full (Or.inl hinc)⟩
  · have hmatch : (match en.reach with
        | nd.Reach.Incomplete => ok true | nd.Reach.Reachable => ok false | nd.Reach.Stale => ok false
        | nd.Reach.Delay => ok false | nd.Reach.Probe => ok false) = ok false := by
      cases h : en.reach <;> simp [h] at hinc ⊢
    by_cases hskip : s.owed_len = 0#usize ∨ dst = nd.ALL_NODES
    · refine ⟨s, ?_, rfl, hs, ⟨hlen, le_refl _⟩, harp, hinc_full (Or.inr hskip)⟩
      refine Eq.trans (congrArg (· >>= _) hmatch) ?_
      rcases hskip with h0 | hall
      · simp [h0]
      · simp [hall]
    · have hne1 : s.owed_len ≠ 0#usize := fun h => hskip (Or.inl h)
      have hne2 : dst ≠ nd.ALL_NODES := fun h => hskip (Or.inr h)
      obtain ⟨dropped, live, hperm, hdrop, hl⟩ := hnd
      obtain ⟨s', hs', hs'_eq, hst', hlen', harp', hnd'⟩ :=
        resolve_owed_na_loop_repair dst en hne2 hinc (hcache hinc hne2) hnm_dst
          s.owed_len.val s 0#usize hclk hs hlen harp
          ⟨dropped, [], live, hperm, hdrop, by simp [owedNds], by simpa using hl⟩
          (Nat.zero_le _) (by simp)
      refine ⟨s', ?_, hs'_eq, hst', hlen', harp', hnd'⟩
      refine Eq.trans (congrArg (· >>= _) hmatch) ?_
      have hlen8 : s.owed.to_slice.len = 8#usize := by
        apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
      simp [hne1, hne2, mem_owed_ref, array_as_ref_eq, hlen8, hs']

/-! ### `apply6`, `confirm6`, `sending6`, `wrapping6` -/

theorem countP_set {α : Type} (p : α → Bool) (l : List α) (i : Nat) (x : α) (hi : i < l.length) :
    (l.set i x).countP p + (if p l[i] then 1 else 0) = l.countP p + (if p x then 1 else 0) := by
  have hsplit : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi]
  have hset : l.set i x = l.take i ++ x :: l.drop (i + 1) := by
    have htl : (l.take i).length = i := by rw [List.length_take]; omega
    conv_lhs => rw [hsplit, List.set_append, ite_eq_right (by omega : ¬ i < (l.take i).length), htl, Nat.sub_self, List.set_cons_zero]
  conv_lhs => rw [hset]
  conv_rhs => rw [hsplit]
  simp only [List.countP_append, List.countP_cons]
  omega

theorem activeCount_set (l : List nd.Neighbour6) (i : Nat) (x : nd.Neighbour6) (hi : i < l.length) :
    let isAct (n : nd.Neighbour6) : Bool :=
      n.address != 0#u128 && !n.failed && match n.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false
    activeCount (l.set i x) + (if isAct l[i] then 1 else 0) = activeCount l + (if isAct x then 1 else 0) := by
  intro isAct
  have heq : ∀ y : nd.Neighbour6,
      (y.address != 0#u128 && !y.failed && match y.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false) = isAct y := fun _ => rfl
  have h1 : activeCount (l.set i x) = (l.set i x).countP isAct := by
    unfold activeCount; congr 1
  have h2 : activeCount l = l.countP isAct := by
    unfold activeCount; congr 1
  rw [h1, h2]
  exact countP_set isAct l i x hi

theorem filterMap_set_perm {α β : Type} (f : α → Option β) (l : List α) (i : Nat) (x : α) (hi : i < l.length) :
    (l.set i x).filterMap f = (l.take i).filterMap f ++ (f x).toList ++ (l.drop (i + 1)).filterMap f ∧
    l.filterMap f = (l.take i).filterMap f ++ (f l[i]).toList ++ (l.drop (i + 1)).filterMap f := by
  have hsplit : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi]
  have hset : l.set i x = l.take i ++ x :: l.drop (i + 1) := by
    have htl : (l.take i).length = i := by rw [List.length_take]; omega
    conv_lhs => rw [hsplit, List.set_append, ite_eq_right (by omega : ¬ i < (l.take i).length), htl, Nat.sub_self, List.set_cons_zero]
  constructor
  · rw [hset, List.filterMap_append, List.filterMap_cons]; cases f x <;> simp [List.append_assoc]
  · conv_lhs => rw [hsplit]
    rw [List.filterMap_append, List.filterMap_cons]; cases f l[i] <;> simp [List.append_assoc]

theorem list_forall2_filter {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (hpq : ∀ a b, R a b → p a = q b) :
    List.Forall₂ R (xs.filter p) (ys.filter q) := by
  induction h with
  | nil => exact .nil
  | cons hab htl ih =>
    simp only [List.filter_cons]
    rw [hpq _ _ hab]
    cases q _ with
    | true => exact .cons hab ih
    | false => exact ih

theorem whenMax_ge_left (a b : When) :
    ∀ u1 : U64, a = .At u1 → ∃ u2 : U64, whenMax a b = .At u2 ∧ u1.val ≤ u2.val := by
  intro u1 ha; subst ha
  cases b with
  | Never => exact ⟨u1, rfl, le_refl _⟩
  | At ub =>
    dsimp only [whenMax]
    split_ifs with h
    · exact ⟨u1, rfl, le_refl _⟩
    · exact ⟨ub, rfl, by omega⟩

theorem whenMax_ge_right (a b : When) :
    ∀ u1 : U64, b = .At u1 → ∃ u2 : U64, whenMax a b = .At u2 ∧ u1.val ≤ u2.val := by
  intro u1 hb; subst hb
  cases a with
  | Never => exact ⟨u1, rfl, le_refl _⟩
  | At ua =>
    dsimp only [whenMax]
    split_ifs with h
    · exact ⟨ua, rfl, by omega⟩
    · exact ⟨u1, rfl, le_refl _⟩

theorem whenMax_le_bound (a b : When) (B : Nat)
    (ha : ∀ u : U64, a = .At u → u.val ≤ B) (hb : ∀ u : U64, b = .At u → u.val ≤ B) :
    ∀ u : U64, whenMax a b = .At u → u.val ≤ B := by
  intro u h
  cases a with
  | Never => exact hb u h
  | At ua =>
    cases b with
    | Never => exact ha u h
    | At ub =>
      dsimp only [whenMax] at h
      split_ifs at h with hge
      · cases h; exact ha u rfl
      · cases h; exact hb u rfl

theorem cache_find?_set_other (l : List nd.Neighbour6) (i : Nat) (x : nd.Neighbour6) (hi : i < l.length)
    (hnodup : ∀ j k, j < l.length → k < l.length → j ≠ k →
      ∀ n1 n2, l[j]? = some n1 → l[k]? = some n2 → n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address)
    (hfresh : x.address ≠ 0#u128 → ∀ j < l.length, j ≠ i → ∀ n, l[j]? = some n → n.address ≠ x.address)
    (a : _root_.Link.Nd.Ip6) :
    ((l.set i x).find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind
        (fun n => if n.failed then none else some (readEntry n.entry)) =
      if x.address ≠ 0#u128 ∧ a = ip6Of x.address then (if x.failed then none else some (readEntry x.entry))
      else if l[i].address ≠ 0#u128 ∧ a = ip6Of l[i].address then none
      else (l.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind
        (fun n => if n.failed then none else some (readEntry n.entry)) := by
  rw [find?_set_key nd.Neighbour6.address l i x hi hnodup hfresh a]
  by_cases h1 : x.address ≠ 0#u128 ∧ a = ip6Of x.address
  · have h1' : x.address ≠ 0#u128 ∧ ip6Of x.address = a := ⟨h1.1, h1.2.symm⟩
    rw [ite_eq_left h1', ite_eq_left h1]; rfl
  · have h1' : ¬(x.address ≠ 0#u128 ∧ ip6Of x.address = a) := fun h => h1 ⟨h.1, h.2.symm⟩
    by_cases h2 : l[i].address ≠ 0#u128 ∧ a = ip6Of l[i].address
    · have h2' : l[i].address ≠ 0#u128 ∧ ip6Of l[i].address = a := ⟨h2.1, h2.2.symm⟩
      rw [ite_eq_right h1', ite_eq_right h1, ite_eq_left h2', ite_eq_left h2]; rfl
    · have h2' : ¬(l[i].address ≠ 0#u128 ∧ ip6Of l[i].address = a) := fun h => h2 ⟨h.1, h.2.symm⟩
      rw [ite_eq_right h1', ite_eq_right h1, ite_eq_right h2', ite_eq_right h2]

theorem readActions_contains_remove (a : nd.Actions) :
    (readActions a).contains .removeRouter = decide (a.routers = .Remove) := by
  rcases a with ⟨r, s, q⟩; cases r <;> cases s <;> cases q <;> decide

theorem readActions_contains_unreach (a : nd.Actions) :
    (readActions a).contains .addressUnreachable = decide (a.queued = .Unreachable) := by
  rcases a with ⟨r, s, q⟩; cases r <;> cases s <;> cases q <;> decide

theorem readActions_filter_solicit (a : nd.Actions) :
    ((readActions a).filter fun x => x == .multicastNs || x == .unicastNs) =
      (readSolicit a.solicit).toList := by
  rcases a with ⟨r, s, q⟩; cases r <;> cases s <;> cases q <;> rfl

theorem state_at_self (q : _root_.Link.Calls.State) (t : Nat) (h : q.arp.clock = t) : q.at t = q := by
  rcases q with ⟨⟨clk, tbl, owe, ask⟩, a4, du, nd⟩
  dsimp only [_root_.Link.Calls.State.at] at h ⊢; subst h; rfl

private abbrev apply6QBase (s : ArrayLink) (q : _root_.Link.Calls.State) (address : U128)
    (after1 : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m : Bool) (observed : Bool := false) : _root_.Link.Calls.State :=
  let n1 := (q.nd.setEntry s.now.val (ip6Of address) (after1.map readEntry)
      (readConfirmed confirmed && (after1.map readEntry).any (·.reach == .reachable))).act
      (ip6Of address) (readActions actions) (if actions.queued = .Unreachable then some 16 else none)
  let hop := ip6Of address
  { q with nd := { n1 with
      since := fun x => if x = ip6Of address ∧ actions.solicit ≠ .Nothing then s.now.val else n1.since x
      missedDeadline := m
      failedUntil := if observed then (fun a => if a = hop then none else n1.failedUntil a) else n1.failedUntil } }

private theorem apply6QBase_failedUntil (s : ArrayLink) (q : _root_.Link.Calls.State)
    (address : U128) (after : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m observed : Bool) (a : U128) :
    (apply6QBase s q address after actions confirmed m observed).nd.failedUntil (ip6Of a) =
      if observed = true ∧ a = address then none else q.nd.failedUntil (ip6Of a) := by
  change (if observed = true then (fun hop => if hop = ip6Of address then none else q.nd.failedUntil hop)
    else q.nd.failedUntil) (ip6Of a) = _
  cases obs : observed
  · simp only [obs, Bool.false_eq_true, false_and, ↓reduceIte]
  · by_cases same : a = address
    · subst a
      simp only [obs, true_and, ↓reduceIte]
    · have hip : ip6Of a ≠ ip6Of address := fun h => same (ip6Of_inj h)
      simp only [obs, true_and, same, hip, ↓reduceIte]

private abbrev apply6FailureQBase (s : ArrayLink) (q : _root_.Link.Calls.State)
    (address : U128) (m : Bool) : _root_.Link.Calls.State :=
  let actions : nd.Actions := { routers := .Keep, solicit := .Nothing, queued := .Unreachable }
  let q' := apply6QBase s q address none actions discovery.Confirmed.No m
  let hop := ip6Of address
  let until' := min (2 ^ 64 - 2) (s.now.val + 3000)
  { q' with nd := { q'.nd with
      failedUntil := fun a => if a = hop then some until' else q.nd.failedUntil a } }

private theorem apply6FailureQBase_failedUntil (s : ArrayLink) (q : _root_.Link.Calls.State)
    (address : U128) (m : Bool) (a : U128) :
    (apply6FailureQBase s q address m).nd.failedUntil (ip6Of a) =
      if a = address then some (min (2 ^ 64 - 2) (s.now.val + 3000)) else q.nd.failedUntil (ip6Of a) := by
  by_cases same : a = address
  · subst a
    simp only [apply6FailureQBase, ↓reduceIte]
  · have hip : ip6Of a ≠ ip6Of address := fun h => same (ip6Of_inj h)
    simp only [apply6FailureQBase, same, hip, ↓reduceIte]

private structure Apply6Step12 (c : _root_.Link.Calls.Config) (s : ArrayLink)
    (q : _root_.Link.Calls.State) (address : U128) (after1 : Option nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) (m : Bool) where
  s1 : ArrayLink
  s2 : ArrayLink
  hs1_eq : s1 = { s with nd := { s.nd with routers := s1.nd.routers, dests := s1.nd.dests, generation := s1.nd.generation } }
  hs2_eq : s2 = { s1 with
    owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
    owed_up := s2.owed_up, owed_up_len := s2.owed_up_len }
  hs12_step : ∀ (K : ArrayLink → Result ArrayLink),
      (do
        let b ← match actions.routers with | .Keep => ok false | .Remove => ok true
        let self1 ← if b then discovery.Link.remove_router Mem s address else ok s
        let b1 ← match actions.queued with | .Keep => ok false | .Send => ok false | .Unreachable => ok true
        if b1 then discovery.Link.fail_resolution6 Mem self1 s.now address else K self1) = K s2
  hr_nodup1 : ∀ i j, i < 2 → j < 2 → i ≠ j → ∀ r1 r2, s1.nd.routers.val[i]? = some r1 → s1.nd.routers.val[j]? = some r2 →
    r1.address ≠ 0#u128 → r2.address ≠ 0#u128 → r1.address ≠ r2.address
  hr_eq1 : ∀ a, (if (readActions actions).contains .removeRouter then
      fun x => if x = ip6Of address then none else q.nd.routers x else q.nd.routers) a =
    (s1.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map
      (fun r => r.since.val + r.lifetime_ms.val)
  hr_f1 : ∀ r ∈ s1.nd.routers.val, r.address ≠ 0#u128 →
    r.since.val ≤ s.now.val ∧ r.until.val = activeAt (r.since.val + r.lifetime_ms.val)
  hr_due1 : ∀ r ∈ s1.nd.routers.val, r.address ≠ 0#u128 → s.due.val ≤ r.until.val
  hd_nodup1 : ∀ i j, i < 8 → j < 8 → i ≠ j → ∀ d1 d2, s1.nd.dests.val[i]? = some d1 → s1.nd.dests.val[j]? = some d2 →
    d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination
  hd_nm1 : ∀ d ∈ s1.nd.dests.val, d.destination ≠ 0#u128 →
    d.destination.val / 2 ^ 120 ≠ 0xff ∧ d.hop ≠ 0#u128 ∧ d.hop.val / 2 ^ 120 ≠ 0xff
  hd_eq1 : ∀ a, (if (readActions actions).contains .removeRouter then
      q.nd.dest.dropRouter (ip6Of address) else q.nd.dest) a =
    (s1.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map
      (fun d => ip6Of d.hop)
  hs2_ost : s2.owed_start.val < 8
  hs2_olen : s2.owed_len.val ≤ 8 ∧ s2.owed_len.val ≤ s.owed_len.val
  hs2_arp : List.Forall₂ (ArpOwedRel (s.address.val.map _root_.Link.ofWire))
    (owedArps (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8)) q.arp.owed
  hs2_ust : s2.owed_up_start.val < 16
  hs2_ulen : s2.owed_up_len.val ≤ 16
  hs2_upeq : (apply6QBase s q address after1 actions confirmed m).nd.owedUp =
    (ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 16).map readOwedUp
  hs2_nd : ∃ dropped live,
    (apply6QBase s q address after1 actions confirmed m).nd.owedNa.Perm (dropped ++ live) ∧
    (∀ x ∈ dropped, m = true) ∧
    List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8)) live
  hs2_keep : s2.medium = s.medium ∧ s2.address = s.address ∧ s2.addresses = s.addresses ∧
    s2.addresses_len = s.addresses_len ∧ s2.neighbours = s.neighbours ∧ s2.keep_ms = s.keep_ms ∧
    s2.now = s.now ∧ s2.due = s.due ∧ s2.unheld_since = s.unheld_since ∧ s2.arp_due = s.arp_due ∧
    s2.owed_up_start = s.owed_up_start ∧
    s2.nd = { s.nd with routers := s2.nd.routers, dests := s2.nd.dests, generation := s2.nd.generation }
  hs2_no_unr :
    (actions.queued ≠ .Unreachable →
      s2.owed = s.owed ∧ s2.owed_start = s.owed_start ∧ s2.owed_len = s.owed_len) ∧
    (actions.routers = .Keep → actions.queued ≠ .Unreachable → s1 = s ∧ s2 = s)
  hs2_nd_fields : s2.nd.own = s.nd.own ∧ s2.nd.own_len = s.nd.own_len ∧ s2.nd.cache = s.nd.cache ∧
    s2.nd.base_reachable_ms = s.nd.base_reachable_ms ∧ s2.nd.reachable_ms = s.nd.reachable_ms ∧
    s2.nd.retrans_ms = s.nd.retrans_ms ∧ s2.nd.cur_hop_limit = s.nd.cur_hop_limit ∧
    s2.nd.link_mtu = s.nd.link_mtu ∧ s2.nd.dad_transmits = s.nd.dad_transmits ∧
    s2.nd.loopback = s.nd.loopback ∧ s2.nd.solicitations = s.nd.solicitations ∧
    s2.nd.solicit_at = s.nd.solicit_at ∧ s2.nd.seed = s.nd.seed ∧ s2.nd.enabled = s.nd.enabled ∧
    s2.nd.enabled_at = s.nd.enabled_at ∧ s2.nd.rs_delay = s.nd.rs_delay ∧ s2.nd.last_rs = s.nd.last_rs ∧
    s2.nd.ns_unheld = s.nd.ns_unheld ∧ s2.nd.dest_next = s.nd.dest_next ∧
    s2.nd.routers = s1.nd.routers ∧ s2.nd.dests = s1.nd.dests
  at0 : Usize
  hat0 : nd.Nd.place Mem s2.nd address = ok at0
  hat0_le : at0.val ≤ 8
  hat0_lt : at0.val < 8 → ∃ nb, s.nd.cache.val[at0.val]? = some nb ∧ nb.address = address
  hat0_ne : ∀ j < at0.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address
  hqb_keep :
    let q_base := apply6QBase s q address after1 actions confirmed m
    q_base.arp = q.arp ∧ q_base.addrs4 = q.addrs4 ∧ q_base.dups = q.dups ∧
    q_base.nd.own = q.nd.own ∧ q_base.nd.started = q.nd.started ∧ q_base.nd.dadTimes = q.nd.dadTimes ∧
    q_base.nd.vars = q.nd.vars ∧ q_base.nd.nsTimes = q.nd.nsTimes ∧ q_base.nd.rs = q.nd.rs ∧
    q_base.nd.ras = q.nd.ras ∧ q_base.nd.enabled = q.nd.enabled ∧ q_base.nd.ipv6Disabled = false ∧
    q_base.nd.retransChangedAt = q.nd.retransChangedAt ∧
    q_base.nd.dadFinished = q.nd.dadFinished ∧ q_base.nd.missedDeadline = m
  hqb_routers : ∀ a, (apply6QBase s q address after1 actions confirmed m).nd.routers a =
    (s2.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map
      (fun r => r.since.val + r.lifetime_ms.val)
  hqb_dests : ∀ a, (apply6QBase s q address after1 actions confirmed m).nd.dest a =
    (s2.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map
      (fun d => ip6Of d.hop)

private theorem apply6_step12 {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (after1 : Option nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m)
    (haddr_nz : address ≠ 0#u128) (haddr_nm : address.val / 2 ^ 120 ≠ 0xff)
    (hnu : actions.queued ≠ .Unreachable) :
    Nonempty (Apply6Step12 c s q address after1 actions confirmed m) := by
  let q_base := apply6QBase s q address after1 actions confirmed m
  -- Step 1: `actions.routers`
  have hstep1 : ∃ s1 : ArrayLink,
      (do let b ← match actions.routers with | .Keep => ok false | .Remove => ok true
          if b then discovery.Link.remove_router Mem s address else ok s) = ok s1 ∧
      s1 = { s with nd := { s.nd with routers := s1.nd.routers, dests := s1.nd.dests, generation := s1.nd.generation } } ∧
      (∀ i j, i < 2 → j < 2 → i ≠ j → ∀ r1 r2, s1.nd.routers.val[i]? = some r1 → s1.nd.routers.val[j]? = some r2 →
        r1.address ≠ 0#u128 → r2.address ≠ 0#u128 → r1.address ≠ r2.address) ∧
      (∀ a, (if (readActions actions).contains .removeRouter then
          fun x => if x = ip6Of address then none else q.nd.routers x else q.nd.routers) a =
        (s1.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map
          (fun r => r.since.val + r.lifetime_ms.val)) ∧
      (∀ r ∈ s1.nd.routers.val, r.address ≠ 0#u128 →
        r.since.val ≤ s.now.val ∧ r.until.val = activeAt (r.since.val + r.lifetime_ms.val)) ∧
      (∀ r ∈ s1.nd.routers.val, r.address ≠ 0#u128 → s.due.val ≤ r.until.val) ∧
      (∀ i j, i < 8 → j < 8 → i ≠ j → ∀ d1 d2, s1.nd.dests.val[i]? = some d1 → s1.nd.dests.val[j]? = some d2 →
        d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination) ∧
      (∀ d ∈ s1.nd.dests.val, d.destination ≠ 0#u128 →
        d.destination.val / 2 ^ 120 ≠ 0xff ∧ d.hop ≠ 0#u128 ∧ d.hop.val / 2 ^ 120 ≠ 0xff) ∧
      (∀ a, (if (readActions actions).contains .removeRouter then
          q.nd.dest.dropRouter (ip6Of address) else q.nd.dest) a =
        (s1.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map
          (fun d => ip6Of d.hop)) ∧
      (actions.routers = .Keep → s1 = s) := by
    rw [readActions_contains_remove]
    cases hr : actions.routers with
    | Keep =>
      exact ⟨s, by simp, rfl, inv.routers_nodup, fun a => by simpa using inv.routers_eq a,
        inv.routers_fields, inv.due_bound.2.2.2, inv.dests_nodup, inv.dests_nonmcast,
        fun a => by simpa using inv.dests_eq a, fun _ => rfl⟩
    | Remove =>
      obtain ⟨s1, hs1, hs1_eq, hrm_r, hrm_d⟩ := remove_router_spec s address
      have hr_gets : ∀ j < 2, s1.nd.routers.val[j]? =
          (s.nd.routers.val[j]?).map (fun r => if r.address = address then nd.NO_ROUTER6 else r) := by
        intro j hj; simpa [haddr_nz] using hrm_r j hj
      have hd_gets : ∀ j < 8, s1.nd.dests.val[j]? =
          (s.nd.dests.val[j]?).map (fun d => if d.hop = address then nd.NO_DEST6 else d) := by
        intro j hj; simpa [haddr_nz] using hrm_d j hj
      have hd_map : s1.nd.dests.val = s.nd.dests.val.map (fun d => if d.hop = address then nd.NO_DEST6 else d) := by
        apply List.ext_getElem?; intro j
        by_cases hj : j < 8
        · rw [hd_gets j hj, List.getElem?_map]
        · rw [List.getElem?_eq_none (by rw [dests_len_8]; omega), List.getElem?_eq_none (by simp [dests_len_8]; omega)]
      have hr_map : s1.nd.routers.val = s.nd.routers.val.map (fun r => if r.address = address then nd.NO_ROUTER6 else r) := by
        apply List.ext_getElem?; intro j
        by_cases hj : j < 2
        · rw [hr_gets j hj, List.getElem?_map]
        · rw [List.getElem?_eq_none (by rw [routers_len_2]; omega), List.getElem?_eq_none (by simp [routers_len_2]; omega)]
      refine ⟨s1, by simp [hs1], hs1_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => by cases h⟩
      · intro i j hi hj hij r1 r2 hr1 hr2 h1nz h2nz
        rw [hr_gets i hi] at hr1; rw [hr_gets j hj] at hr2
        cases h1 : s.nd.routers.val[i]? with
        | none => rw [h1] at hr1; simp at hr1
        | some x1 =>
          rw [h1] at hr1; simp only [Option.map_some, Option.some.injEq] at hr1
          cases h2 : s.nd.routers.val[j]? with
          | none => rw [h2] at hr2; simp at hr2
          | some x2 =>
            rw [h2] at hr2; simp only [Option.map_some, Option.some.injEq] at hr2
            split_ifs at hr1 with hx1
            · subst hr1; simp [nd.NO_ROUTER6] at h1nz
            · split_ifs at hr2 with hx2
              · subst hr2; simp [nd.NO_ROUTER6] at h2nz
              · subst hr1; subst hr2; exact inv.routers_nodup i j hi hj hij x1 x2 h1 h2 h1nz h2nz
      · intro a
        simp only [decide_true, ↓reduceIte]
        rw [routers_find?_remove s.nd.routers.val address s1.nd.routers.val (routers_len_2 s.nd) (routers_len_2 s1.nd) hr_gets a, inv.routers_eq a]
      · intro r hr hnz
        rw [hr_map] at hr; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        split_ifs at hnz ⊢ with hxa
        · simp [nd.NO_ROUTER6] at hnz
        · exact inv.routers_fields x hx hnz
      · intro r hr hnz
        rw [hr_map] at hr; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        split_ifs at hnz ⊢ with hxa
        · simp [nd.NO_ROUTER6] at hnz
        · exact inv.due_bound.2.2.2 x hx hnz
      · intro i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
        rw [hd_gets i hi] at hd1; rw [hd_gets j hj] at hd2
        cases h1 : s.nd.dests.val[i]? with
        | none => rw [h1] at hd1; simp at hd1
        | some x1 =>
          rw [h1] at hd1; simp only [Option.map_some, Option.some.injEq] at hd1
          cases h2 : s.nd.dests.val[j]? with
          | none => rw [h2] at hd2; simp at hd2
          | some x2 =>
            rw [h2] at hd2; simp only [Option.map_some, Option.some.injEq] at hd2
            split_ifs at hd1 with hx1
            · subst hd1; simp [nd.NO_DEST6] at h1nz
            · split_ifs at hd2 with hx2
              · subst hd2; simp [nd.NO_DEST6] at h2nz
              · subst hd1; subst hd2; exact inv.dests_nodup i j hi hj hij x1 x2 h1 h2 h1nz h2nz
      · intro d hd hnz
        rw [hd_map] at hd; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
        split_ifs at hnz ⊢ with hxa
        · simp [nd.NO_DEST6] at hnz
        · exact inv.dests_nonmcast x hx hnz
      · intro a
        simp only [decide_true, ↓reduceIte]
        rw [hd_map, dests_find?_drop_router s.nd.dests.val address haddr_nz
          (fun i j hi hj hij x y hx hy h1 h2 => inv.dests_nodup i j (by rw [dests_len_8] at hi; exact hi) (by rw [dests_len_8] at hj; exact hj) hij x y hx hy h1 h2) a]
        unfold _root_.Link.Nd.Host.DestinationCache.dropRouter
        rw [inv.dests_eq a]
  obtain ⟨s1, hs1_exec, hs1_eq, hr_nodup1, hr_eq1, hr_f1, hr_due1, hd_nodup1, hd_nm1, hd_eq1, hs1_keep_r⟩ := hstep1
  -- Step 2: `actions.queued` is not `Unreachable`, so the rest runs on `s1`
  have hstep2 : ∃ s2 : ArrayLink, s2 = s1 ∧
      s2 = { s1 with
        owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
        owed_up := s2.owed_up, owed_up_len := s2.owed_up_len } ∧
      s2.owed_start.val < 8 ∧ (s2.owed_len.val ≤ 8 ∧ s2.owed_len.val ≤ s.owed_len.val) ∧
      List.Forall₂ (ArpOwedRel (s.address.val.map _root_.Link.ofWire))
        (owedArps (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8)) q.arp.owed ∧
      s2.owed_up_start.val < 16 ∧ s2.owed_up_len.val ≤ 16 ∧
      q_base.nd.owedUp = (ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 16).map readOwedUp ∧
      (∃ dropped live,
        q_base.nd.owedNa.Perm (dropped ++ live) ∧
        (∀ x ∈ dropped, m = true) ∧
        List.Forall₂ (NdNaRel c q s.address)
          (owedNds (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8)) live) ∧
      ((actions.queued ≠ .Unreachable →
        s2.owed = s.owed ∧ s2.owed_start = s.owed_start ∧ s2.owed_len = s.owed_len) ∧
       (actions.routers = .Keep → actions.queued ≠ .Unreachable → s1 = s ∧ s2 = s)) := by
    have hs1_owed : s1.owed = s.owed ∧ s1.owed_start = s.owed_start ∧ s1.owed_len = s.owed_len ∧
        s1.owed_up = s.owed_up ∧ s1.owed_up_start = s.owed_up_start ∧ s1.owed_up_len = s.owed_up_len := by
      rw [hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨dropped0, live0, hperm0, hdrop0, hlive0⟩ := inv.owed_nd_rel
    have hdrop0_m : ∀ x ∈ dropped0, m = true :=
      fun x hx => missedAt_of_dropped_mem inv hm hperm0 hdrop0 hx
    cases hq_act : actions.queued with
    | Keep | Send =>
      have hnu : (readActions actions).contains .addressUnreachable = false := by
        rw [readActions_contains_unreach, hq_act]; rfl
      have hup_eq : q_base.nd.owedUp = q.nd.owedUp := by
        simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hnu, Bool.false_eq_true, ↓reduceIte, _root_.Link.Calls.pushOwedUp_nil]
      have hna_eq : q_base.nd.owedNa = q.nd.owedNa := by
        simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hnu, Bool.false_eq_true, ↓reduceIte]
      refine ⟨s1, rfl, rfl, by rw [hs1_owed.2.1]; exact inv.owed_start_lt,
        ⟨by rw [hs1_owed.2.2.1]; exact inv.owed_len_le, by rw [hs1_owed.2.2.1]⟩,
        by rw [hs1_owed.1, hs1_owed.2.1, hs1_owed.2.2.1]; exact inv.owed_arp_rel,
        by rw [hs1_owed.2.2.2.2.1]; exact inv.owed_up_start_lt,
        by rw [hs1_owed.2.2.2.2.2]; exact inv.owed_up_len_le,
        by rw [hup_eq, hs1_owed.2.2.2.1, hs1_owed.2.2.2.2.1, hs1_owed.2.2.2.2.2]; exact inv.owed_up_eq,
        ⟨dropped0, live0, by rw [hna_eq]; exact hperm0, hdrop0_m,
          by rw [hs1_owed.1, hs1_owed.2.1, hs1_owed.2.2.1]; exact hlive0⟩,
        ⟨fun _ => ⟨hs1_owed.1, hs1_owed.2.1, hs1_owed.2.2.1⟩,
         fun hr _ => ⟨hs1_keep_r hr, hs1_keep_r hr⟩⟩⟩
    | Unreachable => exact absurd hq_act hnu
  obtain ⟨s2, hs2_exec, hs2_eq, hs2_ost, hs2_olen, hs2_arp, hs2_ust, hs2_ulen, hs2_upeq, hs2_nd, hs2_no_unr⟩ := hstep2
  have hs2_keep : s2.medium = s.medium ∧ s2.address = s.address ∧ s2.addresses = s.addresses ∧
      s2.addresses_len = s.addresses_len ∧ s2.neighbours = s.neighbours ∧ s2.keep_ms = s.keep_ms ∧
      s2.now = s.now ∧ s2.due = s.due ∧ s2.unheld_since = s.unheld_since ∧ s2.arp_due = s.arp_due ∧
      s2.owed_up_start = s.owed_up_start ∧
      s2.nd = { s.nd with routers := s2.nd.routers, dests := s2.nd.dests, generation := s2.nd.generation } := by
    rw [hs2_eq, hs1_eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hs2_nd_fields : s2.nd.own = s.nd.own ∧ s2.nd.own_len = s.nd.own_len ∧ s2.nd.cache = s.nd.cache ∧
      s2.nd.base_reachable_ms = s.nd.base_reachable_ms ∧ s2.nd.reachable_ms = s.nd.reachable_ms ∧
      s2.nd.retrans_ms = s.nd.retrans_ms ∧ s2.nd.cur_hop_limit = s.nd.cur_hop_limit ∧
      s2.nd.link_mtu = s.nd.link_mtu ∧ s2.nd.dad_transmits = s.nd.dad_transmits ∧
      s2.nd.loopback = s.nd.loopback ∧ s2.nd.solicitations = s.nd.solicitations ∧
      s2.nd.solicit_at = s.nd.solicit_at ∧ s2.nd.seed = s.nd.seed ∧ s2.nd.enabled = s.nd.enabled ∧
      s2.nd.enabled_at = s.nd.enabled_at ∧ s2.nd.rs_delay = s.nd.rs_delay ∧ s2.nd.last_rs = s.nd.last_rs ∧
      s2.nd.ns_unheld = s.nd.ns_unheld ∧ s2.nd.dest_next = s.nd.dest_next ∧
      s2.nd.routers = s1.nd.routers ∧ s2.nd.dests = s1.nd.dests := by
    rw [hs2_eq]; rw [hs1_eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hs12_step : ∀ (K : ArrayLink → Result ArrayLink),
      (do
        let b ← match actions.routers with | .Keep => ok false | .Remove => ok true
        let self1 ← if b then discovery.Link.remove_router Mem s address else ok s
        let b1 ← match actions.queued with | .Keep => ok false | .Send => ok false | .Unreachable => ok true
        if b1 then discovery.Link.fail_resolution6 Mem self1 s.now address else K self1) = K s2 := by
    intro K
    have h1 := hs1_exec
    rw [hs2_exec]
    cases hr : actions.routers <;> simp only [hr, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    · rw [ok.injEq] at h1; subst h1
      cases hq' : actions.queued <;> simp only [hq', Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact absurd hq' hnu
    · rw [h1, Std.bind_ok]
      cases hq' : actions.queued <;> simp only [hq', Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact absurd hq' hnu
  -- Now run `nd.Nd.place s2.nd address`
  obtain ⟨at0, hat0, hat0_le, _, hat0_lt_raw, hat0_ne_raw⟩ := place_spec s2.nd address
  have hat0_lt : at0.val < 8 → ∃ nb, s.nd.cache.val[at0.val]? = some nb ∧ nb.address = address := fun h => by
    rw [← hs2_nd_fields.2.2.1]; exact (hat0_lt_raw h).2
  have hat0_ne : ∀ j < at0.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address := fun j hj nb hnb =>
    hat0_ne_raw haddr_nz j hj nb (by rw [hs2_nd_fields.2.2.1]; exact hnb)
  -- Helper: `q_base` shares all non-cache/router/dest/owed fields with `q`
  have hqb_keep : q_base.arp = q.arp ∧ q_base.addrs4 = q.addrs4 ∧ q_base.dups = q.dups ∧
      q_base.nd.own = q.nd.own ∧ q_base.nd.started = q.nd.started ∧ q_base.nd.dadTimes = q.nd.dadTimes ∧
      q_base.nd.vars = q.nd.vars ∧ q_base.nd.nsTimes = q.nd.nsTimes ∧ q_base.nd.rs = q.nd.rs ∧
      q_base.nd.ras = q.nd.ras ∧ q_base.nd.enabled = q.nd.enabled ∧ q_base.nd.ipv6Disabled = false ∧
      q_base.nd.retransChangedAt = q.nd.retransChangedAt ∧
      q_base.nd.dadFinished = q.nd.dadFinished ∧ q_base.nd.missedDeadline = m := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv.ipv6_enabled, rfl, rfl, rfl⟩
  have hqb_routers : ∀ a, q_base.nd.routers a =
      (s2.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map
        (fun r => r.since.val + r.lifetime_ms.val) := by
    intro a; rw [hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hr_eq1 a
  have hqb_dests : ∀ a, q_base.nd.dest a =
      (s2.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map
        (fun d => ip6Of d.hop) := by
    intro a; rw [hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hd_eq1 a
  exact ⟨⟨s1, s2, hs1_eq, hs2_eq, hs12_step, hr_nodup1, hr_eq1, hr_f1, hr_due1, hd_nodup1, hd_nm1, hd_eq1,
    hs2_ost, hs2_olen, hs2_arp, hs2_ust, hs2_ulen, hs2_upeq, hs2_nd, hs2_keep, hs2_no_unr, hs2_nd_fields,
    at0, hat0, hat0_le, hat0_lt, hat0_ne, hqb_keep, hqb_routers, hqb_dests⟩⟩

/-- Auxiliary structural postconditions of `discovery.Link.apply6`. -/
private theorem routers_mem_of_find?_eq {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {rs : List nd.Router6} (hr_len : rs.length = 2)
    (hr_nodup : ∀ i j, i < 2 → j < 2 → i ≠ j → ∀ r1 r2, rs[i]? = some r1 → rs[j]? = some r2 →
      r1.address ≠ 0#u128 → r2.address ≠ 0#u128 → r1.address ≠ r2.address)
    (address : U128) (actions : nd.Actions)
    (hr_eq : ∀ a, (if (readActions actions).contains .removeRouter then
        fun x => if x = ip6Of address then none else q.nd.routers x else q.nd.routers) a =
      (rs.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map
        (fun r => r.since.val + r.lifetime_ms.val))
    (r : nd.Router6) (hr : r ∈ rs) (hrz : r.address ≠ 0#u128) :
    ∃ r0 ∈ s.nd.routers.val, r0.address ≠ 0#u128 ∧ r0.since.val + r0.lifetime_ms.val = r.since.val + r.lifetime_ms.val := by
  have hfd1 : rs.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of r.address)) = some r := by
    cases rs with
    | nil => simp at hr_len
    | cons a tl =>
      cases tl with
      | nil => simp at hr_len
      | cons b tl2 =>
        cases tl2 with
        | cons _ _ => simp at hr_len
        | nil =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · simp [List.find?_cons, hrz]
          · by_cases ha0 : a.address = 0#u128
            · simp [List.find?_cons, ha0, hrz]
            · have hne := hr_nodup 0 1 (by decide) (by decide) (by decide) a r rfl rfl ha0 hrz
              have hne_ip : ip6Of a.address ≠ ip6Of r.address := fun e => hne (ip6Of_inj e)
              simp [List.find?_cons, hne_ip, hrz]
  have hq1 := hr_eq (ip6Of r.address)
  rw [hfd1, Option.map_some] at hq1
  have hq_s : q.nd.routers (ip6Of r.address) = some (r.since.val + r.lifetime_ms.val) := by
    by_cases hc1 : (readActions actions).contains .removeRouter = true
    · simp only [hc1, ↓reduceIte] at hq1
      by_cases hc2 : ip6Of r.address = ip6Of address
      · simp [hc2] at hq1
      · simpa [hc2] using hq1
    · have hc1' : (readActions actions).contains .removeRouter = false := Bool.eq_false_iff.mpr hc1
      simp only [hc1', Bool.false_eq_true, ↓reduceIte] at hq1; exact hq1
  rw [inv.routers_eq] at hq_s
  cases hfd0 : s.nd.routers.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of r.address)) with
  | none => rw [hfd0] at hq_s; cases hq_s
  | some r0 =>
    rw [hfd0, Option.map_some, Option.some.injEq] at hq_s
    have hp0 := List.find?_some hfd0
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp0
    exact ⟨r0, List.mem_of_find?_eq_some hfd0, hp0.1, hq_s⟩

def Apply6Post (s : ArrayLink) (address : U128) (after1 : Option nd.Entry) (actions : nd.Actions)
    (s' : ArrayLink) : Prop :=
  s'.due.val ≤ s.due.val ∧
  (actions.queued ≠ .Unreachable →
    (∀ en, after1 = some en → en.reach = .Incomplete) →
    s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len) ∧
  (∀ nb' ∈ s'.nd.cache.val, nb'.address ≠ 0#u128 → nb'.address ≠ address → nb' ∈ s.nd.cache.val) ∧
  (∀ nb' ∈ s'.nd.cache.val, nb'.address = address →
    ∃ en, after1 = some en ∧ nb'.entry = en ∧
      ((∃ nb ∈ s.nd.cache.val, nb.address = address ∧ nb.entry.reach = en.reach ∧
          nb'.since = nb.since ∧ nb'.sent = nb.sent ∧ nb'.want_ns = nb.want_ns) ∨
        nb'.since = s.now) ∧
      ((∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧ o.state = .Assigned) →
        actions.solicit ≠ .Nothing → nb'.want_ns = actions.solicit)) ∧
  (∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 →
    ∃ r0 ∈ s.nd.routers.val, r0.address ≠ 0#u128 ∧ r0.since.val + r0.lifetime_ms.val = r.since.val + r.lifetime_ms.val) ∧
  (∀ en, after1 = some en → ∃ nb' ∈ s'.nd.cache.val, nb'.address = address) ∧
  s'.owed_len.val ≤ s.owed_len.val ∧
  (actions.routers = .Keep → actions.queued ≠ .Unreachable →
    s'.nd.routers = s.nd.routers ∧ s'.nd.dests = s.nd.dests ∧
    s'.nd.generation = s.nd.generation ∧
    s'.owed_up = s.owed_up ∧ s'.owed_up_len = s.owed_up_len) ∧
  (∀ en, after1 = some en → ∃ k, k < 8 ∧ ∃ nb', s'.nd.cache.val = s.nd.cache.val.set k nb' ∧
    nb'.address = address ∧ nb'.entry = en ∧
    ∀ j < 8, j ≠ k → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address)

private theorem apply6_none_branch {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m)
    (haddr_nz : address ≠ 0#u128)
    (hsol_reach : (actions.solicit = .Multicast → ∃ en : nd.Entry, (none : Option nd.Entry) = some en ∧ en.reach = .Incomplete) ∧
      (actions.solicit = .Unicast → ∃ en : nd.Entry, (none : Option nd.Entry) = some en ∧ en.reach = .Probe))
    (h12 : Apply6Step12 c s q address none actions confirmed m)
    (observed : Bool)
    (hquiet : observed = false → ∀ row ∈ s.nd.cache.val, row.address = address →
      row.failed = true → row.deadline.val ≤ s.now.val) :
    let q_base := apply6QBase s q address none actions confirmed m observed
    ∃ s' es q',
      discovery.Link.apply6 Mem s s.now address none actions confirmed = ok s' ∧
      s' = { s with
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
        due := s'.due } ∧
      Apply6Post s address none actions s' ∧
      Machines.Rfc.Runs (fun x => x = q_base) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e ∧
        ((∃ a, e = .collect s.now.val a) ∨
         ((∃ act, e = .nsUnsendable s.now.val (ip6Of address) act) ∧
           ¬ ∃ a, q.nd.assigned a = true))) ∧
      StateInv c s' q' := by
    intro q_base
    unfold discovery.Link.apply6
    obtain ⟨s1, s2, hs1_eq, hs2_eq, hs12_step, hr_nodup1, hr_eq1, hr_f1, hr_due1, hd_nodup1, hd_nm1, hd_eq1,
      hs2_ost, hs2_olen, hs2_arp, hs2_ust, hs2_ulen, hs2_upeq, hs2_nd, hs2_keep, hs2_no_unr, hs2_nd_fields,
      at0, hat0, hat0_le, hat0_lt, hat0_ne, hqb_keep, hqb_routers, hqb_dests⟩ := h12
    have hsol_none : actions.solicit = .Nothing := by
      cases hs_act : actions.solicit with
      | Nothing => rfl
      | Multicast => obtain ⟨en, hen, _⟩ := hsol_reach.1 hs_act; cases hen
      | Unicast => obtain ⟨en, hen, _⟩ := hsol_reach.2 hs_act; cases hen
    have hact_sol_nil : ((readActions actions).filter fun x => x == .multicastNs || x == .unicastNs) = [] := by
      rw [readActions_filter_solicit, hsol_none]; rfl
    by_cases hlt : at0 < 8#usize
    · have hat0_8 : at0.val < 8 := hlt
      obtain ⟨evic, hevic_get, hevic_addr⟩ := hat0_lt hat0_8
      obtain ⟨evic0, hevic0, hevic0v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s2.nd.cache.to_slice at0 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hat0_8))
      have hevic0_eq : evic0 = evic := by
        have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hat0_8 : at0.val < s.nd.cache.val.length)
        rw [hevic_get] at h; simp only [Array.val_to_slice, hs2_nd_fields.2.2.1] at hevic0v
        rw [hevic0v]; exact Option.some.inj h.symm
      rw [hevic0_eq] at hevic0
      let s3 : ArrayLink := { s2 with nd := { s2.nd with ns_unheld := whenMax s2.nd.ns_unheld evic.ns_spaced_from } }
      have hnote : discovery.Link.note_ns_evicted Mem s2 evic.ns_spaced_from = ok s3 := note_ns_evicted_spec s2 evic.ns_spaced_from
      obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec s3.nd.cache.to_slice at0 nd.NO_NEIGHBOUR6 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hat0_8))
      let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s3.nd.cache sl2
      let s' : ArrayLink := { s3 with nd := { s3.nd with cache := c_arr } }
      have hc_val : c_arr.val = s.nd.cache.val.set at0.val nd.NO_NEIGHBOUR6 := by
        have hb : sl2.val = s.nd.cache.val.set at0.val nd.NO_NEIGHBOUR6 := by
          rw [hsl2v, slice_set_val, Array.val_to_slice]; change _ = _; rw [hs2_nd_fields.2.2.1]
        rw [arrayMutBack_val s3.nd.cache sl2 (by rw [hb, List.length_set, cache_len_8]; rfl), hb]
      have hs'_nd : s'.nd = { s.nd with
          cache := c_arr, routers := s2.nd.routers, dests := s2.nd.dests,
          generation := s2.nd.generation, ns_unheld := whenMax s.nd.ns_unheld evic.ns_spaced_from } := by
        dsimp only [s', s3]
        rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2]
      have hs'_exec : (do
          let b ← match actions.routers with | .Keep => ok false | .Remove => ok true
          let self1 ← if b then discovery.Link.remove_router Mem s address else ok s
          let b1 ← match actions.queued with | .Keep => ok false | .Send => ok false | .Unreachable => ok true
          if b1 then discovery.Link.fail_resolution6 Mem self1 s.now address else do
            let «at» ← nd.Nd.place Mem self1.nd address
            let i ← nd.Nd.cache_len Mem self1.nd
            if «at» < i then
              let s_ ← Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref self1.nd.cache
              let evicted ← Slice.index_usize s_ «at»
              let self3 ← discovery.Link.note_ns_evicted Mem self1 evicted.ns_spaced_from
              let (s1_, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut self3.nd.cache
              let s2_ ← Slice.update s1_ «at» nd.NO_NEIGHBOUR6
              ok { self3 with nd := { self3.nd with cache := as_mut_back s2_ } }
            else ok self1) = ok s' := by
        rw [hs12_step, hat0, Std.bind_ok, cache_len_eq, Std.bind_ok,
            ite_eq_left_of_eq_true _ _ (eq_true hlt), mem_cache_ref, Std.bind_ok, hevic0, Std.bind_ok,
            hnote, Std.bind_ok, mem_cache_mut, array_as_mut_eq, Std.bind_ok]
        change (do let s2_ ← Slice.update s3.nd.cache.to_slice at0 nd.NO_NEIGHBOUR6; ok { s3 with nd := { s3.nd with cache := arrayMutBack s3.nd.cache s2_ } }) = ok s'
        rw [hsl2, Std.bind_ok]
      -- Verify `StateInv c s' q_base`
      have hevic_el : s.nd.cache.val[at0.val]'(by rw [cache_len_8]; exact hat0_8) = evic := by
        have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hat0_8 : at0.val < s.nd.cache.val.length)
        rw [hevic_get] at h; exact Option.some.inj h.symm
      have hevic_mem : evic ∈ s.nd.cache.val := List.mem_of_getElem? hevic_get
      have hcache_nodup' : ∀ i j, i < 8 → j < 8 → i ≠ j → ∀ n1 n2,
          s'.nd.cache.val[i]? = some n1 → s'.nd.cache.val[j]? = some n2 →
          n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address := by
        intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val] at hn1 hn2
        by_cases hi0 : i = at0.val
        · subst hi0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hat0_8)] at hn1; cases hn1; simp [nd.NO_NEIGHBOUR6] at h1nz
        · rw [List.getElem?_set_ne (Ne.symm hi0)] at hn1
          by_cases hj0 : j = at0.val
          · subst hj0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hat0_8)] at hn2; cases hn2; simp [nd.NO_NEIGHBOUR6] at h2nz
          · rw [List.getElem?_set_ne (Ne.symm hj0)] at hn2
            exact inv.cache_nodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
      have hcache_eq' : ∀ a, q_base.nd.cache a =
          (s'.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
        intro a
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val, cache_find?_set_other s.nd.cache.val at0.val nd.NO_NEIGHBOUR6 (by rw [cache_len_8]; exact hat0_8)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
          (fun h => by simp [nd.NO_NEIGHBOUR6] at h) a, hevic_el, hevic_addr]
        have hno0 : nd.NO_NEIGHBOUR6.address = 0#u128 := by simp [nd.NO_NEIGHBOUR6]
        rw [hno0]
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, haddr_nz, true_and]
        by_cases ha : a = ip6Of address
        · subst ha
          simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
            Option.map_none, not_false_eq_true, and_self, ↓reduceIte]
        · simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
            Option.map_none, ha, ↓reduceIte]
          exact inv.cache_eq a
      have howed_nd' : ∃ dropped live, q_base.nd.owedNa.Perm (dropped ++ live) ∧
          (∀ x ∈ dropped, q_base.nd.missedDeadline = true ∨
            ((q_base.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
              (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
                (q_base.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
              x.received + 1000 < s'.now.val)) ∧
          List.Forall₂ (NdNaRel c q_base s'.address) (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live := by
        obtain ⟨dr, lv, hp, hd, hl⟩ := hs2_nd
        refine ⟨dr, lv, hp, fun x hx => Or.inl (by rw [hqb_keep.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hd x hx), ?_⟩
        have hs'_ow : s'.owed = s2.owed ∧ s'.owed_start = s2.owed_start ∧ s'.owed_len = s2.owed_len ∧ s'.address = s.address :=
          ⟨rfl, rfl, rfl, hs2_keep.2.1⟩
        rw [hs'_ow.1, hs'_ow.2.1, hs'_ow.2.2.1, hs'_ow.2.2.2]
        refine hl.imp fun out sol hrel => ?_
        dsimp only [NdNaRel] at hrel ⊢
        rw [hqb_keep.1, hqb_keep.2.2.2.1]
        have hassign : q_base.nd.assigned sol.target = q.nd.assigned sol.target := by
          unfold _root_.Link.Calls.NdState.assigned; rw [hqb_keep.2.2.2.1]
        rw [hassign]
        obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrel
        refine ⟨r1, r2, r3, r4, ?_, r6⟩
        cases htl : out.target_link with
        | Known =>
          rw [htl] at r5
          by_cases hmc : _root_.Link.Nd.isMulticast (_root_.Link.Nd.Host.naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target (q.nd.own.any fun o => o.address == sol.target && o.anycast) false true).destination = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hmc)] at r5 ⊢; exact r5
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hmc)] at r5 ⊢
            intro en' hen' hne'
            dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hen'
            split_ifs at hen' with heq_d
            · cases hen'
            · exact r5 en' hen' hne'
        | Resolve =>
          rw [htl] at r5
          refine ⟨r5.1, ?_⟩
          dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
          split_ifs with heq_d
          · rfl
          · exact r5.2
      have hact_lt' : activeCount s'.nd.cache.val < 8 := by
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val]
        have h := activeCount_set s.nd.cache.val at0.val nd.NO_NEIGHBOUR6 (by rw [cache_len_8]; exact hat0_8)
        dsimp only at h
        have hno_act : (nd.NO_NEIGHBOUR6.address != 0#u128 && !nd.NO_NEIGHBOUR6.failed && match nd.NO_NEIGHBOUR6.entry.reach with
            | .Incomplete | .Delay | .Probe => true | _ => false) = false := by simp [nd.NO_NEIGHBOUR6]
        simp only [hno_act, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
        have hinv_a := inv.active_count_lt
        split_ifs at h <;> omega
      have hns_perm' : q_base.nd.owedNs.Perm (s'.nd.cache.val.filterMap fun n =>
          if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val]
        let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
          fun n => if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)
        have hfm := filterMap_set_perm f s.nd.cache.val at0.val nd.NO_NEIGHBOUR6 (by rw [cache_len_8]; exact hat0_8)
        have hfno : f nd.NO_NEIGHBOUR6 = none := by simp [f, nd.NO_NEIGHBOUR6]
        have hqb_ns : q_base.nd.owedNs = q.nd.owedNs.filter (fun p => if p.1 = ip6Of address then false else true) := by
          simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hact_sol_nil]
        rw [hqb_ns, hfm.1, hfno, Option.toList_none, List.append_nil]
        have hfilt_perm := List.Perm.filter (fun p : _root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action => if p.1 = ip6Of address then false else true) inv.owedNs_perm
        refine hfilt_perm.trans ?_
        rw [hfm.2, List.filter_append, List.filter_append]
        have hmid : ((f (s.nd.cache.val[at0.val]'(by rw [cache_len_8]; exact hat0_8))).toList).filter (fun p => if p.1 = ip6Of address then false else true) = [] := by
          rw [hevic_el]; dsimp only [f]; rw [hevic_addr]
          cases hwn : evic.want_ns <;> simp [readSolicit, haddr_nz]
        have hkeep_list : ∀ l : List nd.Neighbour6, (∀ nb ∈ l, nb.address ≠ address) →
            (l.filterMap f).filter (fun p => if p.1 = ip6Of address then false else true) = l.filterMap f := by
          intro l hl
          rw [List.filter_eq_self]; intro p hp
          obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hp
          have hne_a := hl nb hnb
          dsimp only [f] at hfp
          by_cases hz : (nb.address == 0#u128) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hfp; cases hfp
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hfp
            cases hwn : nb.want_ns <;> simp only [readSolicit, hwn, Option.map_none, Option.map_some] at hfp
            · cases hfp
            · cases hfp; have hne_ip : ip6Of nb.address ≠ ip6Of address := fun e => hne_a (ip6Of_inj e); simp [hne_ip]
            · cases hfp; have hne_ip : ip6Of nb.address ≠ ip6Of address := fun e => hne_a (ip6Of_inj e); simp [hne_ip]
        have hkeep_take : ((s.nd.cache.val.take at0.val).filterMap f).filter (fun p => if p.1 = ip6Of address then false else true) =
            (s.nd.cache.val.take at0.val).filterMap f := by
          refine hkeep_list _ fun nb hnb => ?_
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          have hj_lt : j < at0.val := by rw [List.length_take] at hj; omega
          exact hat0_ne j hj_lt _ (by rw [← List.getElem?_take_of_lt hj_lt, List.getElem?_eq_getElem hj])
        have hkeep_drop : ((s.nd.cache.val.drop (at0.val + 1)).filterMap f).filter (fun p => if p.1 = ip6Of address then false else true) =
            (s.nd.cache.val.drop (at0.val + 1)).filterMap f := by
          refine hkeep_list _ fun nb hnb => ?_
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          have hj8 : at0.val + 1 + j < 8 := by rw [List.length_drop, cache_len_8] at hj; omega
          have hget : s.nd.cache.val[at0.val + 1 + j]? = some ((s.nd.cache.val.drop (at0.val + 1))[j]'hj) := by
            rw [← List.getElem?_drop, List.getElem?_eq_getElem hj]
          by_cases hnz : ((s.nd.cache.val.drop (at0.val + 1))[j]'hj).address = 0#u128
          · rw [hnz]; exact Ne.symm haddr_nz
          · rw [← hevic_addr]
            exact inv.cache_nodup (at0.val + 1 + j) at0.val hj8 hat0_8 (by omega) _ _ hget hevic_get hnz (hevic_addr ▸ haddr_nz)
        rw [hmid, hkeep_take, hkeep_drop, List.append_nil]
      refine ⟨s', [], q_base, hs'_exec, ?_, ?_, .nil rfl, by simp, ?_⟩
      · dsimp only [s', s3]; rw [hs2_eq, hs1_eq]
      · refine ⟨by dsimp only [s', s3]; rw [hs2_keep.2.2.2.2.2.2.2.1],
          fun hnu _ => by dsimp only [s', s3]; exact hs2_no_unr.1 hnu, ?_, ?_, ?_, (fun _ h => by cases h),
          by dsimp only [s', s3]; exact hs2_olen.2,
          (fun hr hq => by
            obtain ⟨_, hs2_id⟩ := hs2_no_unr.2 hr hq
            dsimp only [s', s3]; rw [hs2_id]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩),
          fun _ h => by cases h⟩
        · intro nb' hnb' hnz _
          have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
          rw [hcs, hc_val] at hnb'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
          by_cases hja : j = at0.val
          · subst hja; rw [List.getElem_set_self] at hnz; simp [nd.NO_NEIGHBOUR6] at hnz
          · rw [List.getElem_set_ne (Ne.symm hja)]; exact List.getElem_mem (by simpa using hj)
        · intro nb' hnb' hna
          have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
          rw [hcs, hc_val] at hnb'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
          have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
          by_cases hja : j = at0.val
          · subst hja; rw [List.getElem_set_self] at hna; exact absurd (by simpa [nd.NO_NEIGHBOUR6] using hna) haddr_nz.symm
          · rw [List.getElem_set_ne (Ne.symm hja)] at hna
            have hget : s.nd.cache.val[j]? = some (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) :=
              List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)
            exact absurd (hna.trans hevic_addr.symm)
              (inv.cache_nodup j at0.val hj8 hat0_8 hja _ _ hget hevic_get (hna ▸ haddr_nz) (hevic_addr ▸ haddr_nz))
        · intro r hr hrz
          rw [hs'_nd, hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
          exact routers_mem_of_find?_eq inv (routers_len_2 s1.nd) hr_nodup1 address actions hr_eq1 r hr hrz
      · have hinv_m := inv.with_missedDeadline m (by intro h; unfold _root_.Link.Calls.missedAt at hm; exact hm.mpr (Or.inl h))
        exact
          { hinv_m with
            medium := hs2_keep.1.trans inv.medium
            station_hw := by rw [hs2_keep.2.1]; exact inv.station_hw
            station_mac := by rw [hs2_keep.2.1]; exact inv.station_mac
            station_timeout := by rw [hs2_keep.2.2.2.2.2.1]; exact inv.station_timeout
            station_broadcasts := by dsimp only [s', s3]; rw [hs2_eq, hs1_eq]; exact inv.station_broadcasts
            nb_arp_unresolved_wanted := by dsimp only [s', s3]; rw [hs2_eq, hs1_eq]; exact inv.nb_arp_unresolved_wanted
            nb_arp_attempts := by dsimp only [s', s3]; rw [hs2_eq, hs1_eq]; exact inv.nb_arp_attempts
            nb_arp_waiting := by dsimp only [s', s3]; rw [hs2_eq, hs1_eq]; exact inv.nb_arp_waiting
            nb_arp_cooldown := by dsimp only [s', s3]; rw [hs2_eq, hs1_eq]; exact inv.nb_arp_cooldown
            keep_ms_eq := by rw [hs2_keep.2.2.2.2.2.1]; exact inv.keep_ms_eq
            transmits_eq := by rw [hs'_nd]; exact inv.transmits_eq
            dad_one := by rw [hs'_nd]; exact inv.dad_one
            loopback_s := by rw [hs'_nd]; exact inv.loopback_s
            clock_eq := by rw [hqb_keep.1, hs2_keep.2.2.2.2.2.2.1]; exact inv.clock_eq
            addrs4_len := by rw [hs2_keep.2.2.2.1]; exact inv.addrs4_len
            addrs4_nodup := by rw [hs2_keep.2.2.1, hs2_keep.2.2.2.1]; exact inv.addrs4_nodup
            addrs4_eq := by rw [hqb_keep.2.1, hs2_keep.2.2.1, hs2_keep.2.2.2.1]; exact inv.addrs4_eq
            nb_nodup := by rw [hs2_keep.2.2.2.2.1]; exact inv.nb_nodup
            nb_resolved_in_table := by rw [hqb_keep.1, hs2_keep.2.2.2.2.1, hs2_keep.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.1]; exact inv.nb_resolved_in_table
            table_in_nb := by rw [hqb_keep.1, hs2_keep.2.2.2.2.1, hs2_keep.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.2.2.1]; exact inv.table_in_nb
            table_pro := by rw [hqb_keep.1, hs2_keep.2.2.2.2.2.2.1]; exact inv.table_pro
            table_nodup := by rw [hqb_keep.1]; exact inv.table_nodup
            asked_bound := by rw [hqb_keep.1, hs2_keep.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.1]; exact inv.asked_bound
            asked_spacing := by rw [hqb_keep.1]; exact inv.asked_spacing
            nb_asked_le := by rw [hs2_keep.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.1]; exact inv.nb_asked_le
            unheld_le := by rw [hs2_keep.2.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.2.2.1]; exact inv.unheld_le
            arp_due_bound := by rw [hs2_keep.2.2.2.1, hs2_keep.2.2.2.2.1, hs2_keep.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.arp_due_bound
            nb_want_unicast := by rw [hs2_keep.2.2.2.2.1]; exact inv.nb_want_unicast
            owed_start_lt := hs2_ost
            owed_len_le := hs2_olen.1
            owed_arp_rel := by rw [hqb_keep.1, hs2_keep.2.1]; exact hs2_arp
            owed_nd_rel := howed_nd'
            owed_up_start_lt := hs2_ust
            owed_up_len_le := hs2_ulen
            owed_up_eq := hs2_upeq
            ipv6_enabled := hqb_keep.2.2.2.2.2.2.2.2.2.2.2.1
            own_len_le := by rw [hs'_nd]; exact inv.own_len_le
            own_nonzero := by rw [hs'_nd]; exact inv.own_nonzero
            own_nodup := by rw [hs'_nd]; exact inv.own_nodup
            own_eq := by rw [hqb_keep.2.2.2.1, hs'_nd]; exact inv.own_eq
            dups_mem := by rw [hqb_keep.2.2.1, hs'_nd]; exact inv.dups_mem
            dups_false := by rw [hqb_keep.2.2.1]; exact inv.dups_false
            own_dad_inv := by rw [hqb_keep.2.2.2.2.1, hqb_keep.2.2.2.2.2.1, hs'_nd, hs2_keep.2.2.2.2.2.2.1]; exact inv.own_dad_inv
            own_refused_inv := by (try rw [hqb_keep.2.2.2.2.1]); (try rw [hqb_keep.2.2.2.2.2.1]); (try rw [hs'_nd]); (try rw [hs2_keep.2.2.2.2.2.2.1]); exact inv.own_refused_inv
            active_count_lt := hact_lt'
            cache_nodup := hcache_nodup'
            cache_failed := by
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              rw [hcs, hc_val]
              exact cacheFailed_set _ _ _ inv.cache_failed (fun h => (h (by simp [nd.NO_NEIGHBOUR6])).elim)
            nd_cooldown := by
              have cache : s'.nd.cache = c_arr := by rw [hs'_nd]
              have clock : s'.now = s.now := by dsimp only [s', s3]; rw [hs2_eq, hs1_eq]
              rw [cache, hc_val, clock]
              have empty : nd.NO_NEIGHBOUR6.failed = false := by simp [nd.NO_NEIGHBOUR6]
              cases hobs : observed
              · refine inv.nd_cooldown.writeWithoutFailure hevic_get ?_ (by simp [empty]) ?_
                · intro _ failed
                  exact hquiet hobs _ (List.mem_of_getElem? hevic_get) hevic_addr failed
                · funext a
                  simp [q_base, apply6QBase, hobs, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
              · refine NdCooldownInv.update (key := address) (expiry := none) inv.nd_cooldown
                  hevic_get ?_ ?_ (by simp [empty]) ?_ (by simp [empty])
                · intro i row hrow addressEq
                  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hrow
                  by_contra distinct
                  exact inv.cache_nodup i at0.val (by simpa [cache_len_8] using hi) hat0_8 distinct
                    row _ hrow hevic_get (addressEq ▸ haddr_nz) (hevic_addr ▸ haddr_nz)
                    (addressEq.trans hevic_addr.symm)
                · intro _ distinct
                  exact (distinct hevic_addr).elim
                · intro a
                  simpa [q_base, hobs] using apply6QBase_failedUntil s q address none actions confirmed m observed a
            cache_nonmcast := by
              intro n hn hnz
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              rw [hcs, hc_val] at hn
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
              by_cases hja : j = at0.val
              · subst hja; rw [List.getElem_set_self] at hnz; simp [nd.NO_NEIGHBOUR6] at hnz
              · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
                exact inv.cache_nonmcast _ (List.getElem_mem (by simpa using hj)) hnz
            cache_eq := hcache_eq'
            cache_fields := by
              intro n hn hnz
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              rw [hcs, hc_val] at hn
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
              have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
              by_cases hja : j = at0.val
              · subst hja; rw [List.getElem_set_self] at hnz; simp [nd.NO_NEIGHBOUR6] at hnz
              · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
                have hget : s.nd.cache.val[j]? = some (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) :=
                  List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)
                have hne_a : (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ address := by
                  rw [← hevic_addr]
                  exact inv.cache_nodup j at0.val hj8 hat0_8 hja _ _ hget hevic_get hnz (hevic_addr ▸ haddr_nz)
                have hne_ip : ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ ip6Of address :=
                  fun e => hne_a (ip6Of_inj e)
                have hcf := inv.cache_fields _ (List.getElem_mem (by rw [cache_len_8]; exact hj8)) hnz
                have hdl_eq : cacheDeadline s'.nd (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) =
                    cacheDeadline s.nd (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) := by
                  unfold cacheDeadline; rw [hs'_nd]
                have hsince_q : q_base.nd.since (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) =
                    q.nd.since (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) := by
                  simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
                have hsent_q : q_base.nd.sent (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) =
                    q.nd.sent (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) := by
                  simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
                rw [hsince_q, hsent_q, hdl_eq, hs2_keep.2.2.2.2.2.2.1]; exact hcf
            owedNs_perm := hns_perm'
            nsTimes_bound := by
              intro a t ht
              rw [hqb_keep.2.2.2.2.2.2.2.1] at ht
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              have hnu : s'.nd.ns_unheld = whenMax s.nd.ns_unheld evic.ns_spaced_from := by rw [hs'_nd]
              rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                by_cases hja : j = at0.val
                · subst hja; rw [hevic_el] at hnl hnba
                  obtain ⟨u', hu', hle'⟩ := whenMax_ge_right s.nd.ns_unheld evic.ns_spaced_from l hnl
                  refine Or.inr ⟨fun nb' hnb' => ?_, u', hnu.trans hu', by omega⟩
                  rw [hcs, hc_val] at hnb'
                  rw [← hnba]
                  exact uncached_of_replaced (cache_len_8 _) hevic_get (hevic_addr ▸ haddr_nz) inv.cache_nodup
                    (fun h => by simp [nd.NO_NEIGHBOUR6] at h) nb' hnb'
                · left
                  refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba, l, hnl, htl⟩
                  rw [hcs, hc_val]
                  have hmem_s : (s.nd.cache.val.set at0.val nd.NO_NEIGHBOUR6)[j]'(by rw [List.length_set]; exact hj) = s.nd.cache.val[j]'hj :=
                    List.getElem_set_ne (Ne.symm hja) _
                  rw [← hmem_s]; exact List.getElem_mem _
              · obtain ⟨u', hu', hle'⟩ := whenMax_ge_left s.nd.ns_unheld evic.ns_spaced_from u hu
                refine Or.inr ⟨fun nb' hnb' => ?_, u', hnu.trans hu', by omega⟩
                rw [hcs, hc_val] at hnb'
                exact uncached_set hnc (fun h => by simp [nd.NO_NEIGHBOUR6] at h) nb' hnb'
            ns_unheld_le := by
              intro u hu
              have hnu : s'.nd.ns_unheld = whenMax s.nd.ns_unheld evic.ns_spaced_from := by rw [hs'_nd]
              rw [hnu] at hu; rw [hs2_keep.2.2.2.2.2.2.1]
              exact whenMax_le_bound s.nd.ns_unheld evic.ns_spaced_from s.now.val inv.ns_unheld_le
                (inv.cache_fields evic hevic_mem (hevic_addr ▸ haddr_nz)).2.2.2.2.2.2.2.2.2 u hu
            cache_spaced_le_since := by
              intro n hn hnz l hl
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              rw [hcs, hc_val] at hn
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
              by_cases hja : j = at0.val
              · subst hja; rw [List.getElem_set_self] at hnz; simp [nd.NO_NEIGHBOUR6] at hnz
              · rw [List.getElem_set_ne (Ne.symm hja)] at hnz hl ⊢
                exact inv.cache_spaced_le_since _ (List.getElem_mem (by simpa using hj)) hnz l hl
            retransChangedAt_le := by rw [hqb_keep.2.2.2.2.2.2.2.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.1]; exact inv.retransChangedAt_le
            routers_nodup := by rw [hs'_nd, hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hr_nodup1
            routers_eq := by intro a; rw [hs'_nd]; exact hqb_routers a
            routers_fields := by rw [hs'_nd, hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.1]; exact hr_f1
            dests_nodup := by rw [hs'_nd, hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hd_nodup1
            dests_nonmcast := by rw [hs'_nd, hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hd_nm1
            dest_next_lt := by rw [hs'_nd]; exact inv.dest_next_lt
            dests_eq := by intro a; rw [hs'_nd]; exact hqb_dests a
            vars_eq := by rw [hqb_keep.2.2.2.2.2.2.1, hs'_nd]; exact inv.vars_eq
            mtu_bounds := by rw [hs'_nd]; exact inv.mtu_bounds
            retrans_bounds := by rw [hs'_nd]; exact inv.retrans_bounds
            reachable_bounds := by rw [hs'_nd]; exact inv.reachable_bounds
            enabled_eq := by rw [hqb_keep.2.2.2.2.2.2.2.2.2.2.1, hs'_nd]; exact inv.enabled_eq
            enabled_inv := by rw [hs'_nd, hs2_keep.2.2.2.2.2.2.1]; exact inv.enabled_inv
            rs_len := by rw [hqb_keep.2.2.2.2.2.2.2.2.1, hqb_keep.2.2.2.2.2.2.2.2.2.1, hs'_nd, hs2_keep.2.2.2.2.2.2.1]; exact inv.rs_len
            rs_last := by rw [hqb_keep.2.2.2.2.2.2.2.2.1, hs'_nd, hs2_keep.2.2.2.2.2.2.1]; exact inv.rs_last
            rs_solicit_at := by rw [hqb_keep.2.2.2.2.2.2.2.2.1, hqb_keep.2.2.2.2.2.2.2.2.2.1, hs'_nd]; exact inv.rs_solicit_at
            due_bound := by
              obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
              refine ⟨by rw [hs'_nd, hs2_keep.2.2.2.2.2.2.2.1]; exact d1,
                by rw [hs'_nd, hs2_keep.2.2.2.2.2.2.2.1]; exact d2, ?_,
                by rw [hs'_nd, hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.2.1]; exact hr_due1⟩
              intro n hn hnz
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              have hrt : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_nd]
              rw [hcs, hc_val] at hn
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
              by_cases hja : j = at0.val
              · subst hja; rw [List.getElem_set_self] at hnz; simp [nd.NO_NEIGHBOUR6] at hnz
              · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
                obtain ⟨ha, hb⟩ := d3 _ (List.getElem_mem (by simpa using hj)) hnz
                refine ⟨by rw [hs2_keep.2.2.2.2.2.2.2.1]; exact ha, fun hwn => ?_⟩
                rw [hs2_keep.2.2.2.2.2.2.2.1, hrt]
                exact hb hwn }
    · -- `at0 = 8`: `address` not in cache, `after1 = none`, return `s2` unchanged!
      have hat0_8 : at0.val = 8 := by have : ¬ (at0.val < 8) := fun h => hlt h; omega
      have hnone_q : q.nd.cache (ip6Of address) = none := by
        refine cache_none_of_absent inv address fun nb hnb => ?_
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
        exact hat0_ne j (by omega) _ (List.getElem?_eq_getElem hj)
      have hqb_cache : q_base.nd.cache = q.nd.cache := by
        funext a; dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
        split_ifs with ha
        · subst ha; exact hnone_q.symm
        · rfl
      have hqb_since : q_base.nd.since = q.nd.since := by
        have hsol_n : actions.solicit = .Nothing := by
          cases h : actions.solicit with
          | Nothing => rfl
          | Multicast => obtain ⟨_, ha, _⟩ := hsol_reach.1 h; cases ha
          | Unicast => obtain ⟨_, ha, _⟩ := hsol_reach.2 h; cases ha
        funext a; simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hnone_q, hsol_n]
      have hqb_sent : q_base.nd.sent = q.nd.sent := by
        funext a; simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hnone_q]
      have hqb_ns : q_base.nd.owedNs = q.nd.owedNs := by
        simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hact_sol_nil, List.map_nil, List.append_nil]
        rw [List.filter_eq_self]
        intro p hp
        have hmem := inv.owedNs_perm.subset hp
        obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hmem
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
        have hne := hat0_ne j (by omega) _ (List.getElem?_eq_getElem hj)
        by_cases hz : ((s.nd.cache.val[j]'hj).address == 0#u128) = true
        · simp [hz] at hfp
        · simp only [hz, ↓reduceIte] at hfp
          cases hwn : (s.nd.cache.val[j]'hj).want_ns <;> simp [readSolicit, hwn] at hfp
          all_goals (subst hfp; have hne_ip : ip6Of (s.nd.cache.val[j]'hj).address ≠ ip6Of address := fun e => hne (ip6Of_inj e); simp [hne_ip])
      have hs2_exec' : discovery.Link.apply6 Mem s s.now address none actions confirmed = ok s2 := by
        unfold discovery.Link.apply6
        refine (hs12_step _).trans ?_
        dsimp only
        rw [hat0, Std.bind_ok, cache_len_eq, Std.bind_ok,
            ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      refine ⟨s2, [], q_base, hs2_exec', by rw [hs2_eq, hs1_eq], ?_, .nil rfl, by simp, ?_⟩
      · refine ⟨by rw [hs2_keep.2.2.2.2.2.2.2.1], fun hnu _ => hs2_no_unr.1 hnu,
          fun nb' hnb' _ _ => by rw [hs2_nd_fields.2.2.1] at hnb'; exact hnb', ?_, ?_, (fun _ h => by cases h),
          hs2_olen.2,
          (fun hr hq => by
            obtain ⟨hs1_id, hs2_id⟩ := hs2_no_unr.2 hr hq
            rw [hs2_id]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩),
          fun _ h => by cases h⟩
        · intro nb' hnb' hna
          rw [hs2_nd_fields.2.2.1] at hnb'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
          have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
          exact absurd hna (hat0_ne j (by omega) _ (List.getElem?_eq_getElem hj))
        · intro r hr hrz
          rw [hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hr
          exact routers_mem_of_find?_eq inv (routers_len_2 s1.nd) hr_nodup1 address actions hr_eq1 r hr hrz
      have hinv_m := inv.with_missedDeadline m (by intro h; unfold _root_.Link.Calls.missedAt at hm; exact hm.mpr (Or.inl h))
      obtain ⟨dr, lv, hp, hd, hl⟩ := hs2_nd
      exact
        { hinv_m with
          medium := hs2_keep.1.trans inv.medium
          station_hw := by rw [hs2_keep.2.1]; exact inv.station_hw
          station_mac := by rw [hs2_keep.2.1]; exact inv.station_mac
          station_timeout := by rw [hs2_keep.2.2.2.2.2.1]; exact inv.station_timeout
          station_broadcasts := by rw [hs2_eq, hs1_eq]; exact inv.station_broadcasts
          nb_arp_unresolved_wanted := by rw [hs2_eq, hs1_eq]; exact inv.nb_arp_unresolved_wanted
          nb_arp_attempts := by rw [hs2_eq, hs1_eq]; exact inv.nb_arp_attempts
          nb_arp_waiting := by rw [hs2_eq, hs1_eq]; exact inv.nb_arp_waiting
          nb_arp_cooldown := by rw [hs2_eq, hs1_eq]; exact inv.nb_arp_cooldown
          keep_ms_eq := by rw [hs2_keep.2.2.2.2.2.1]; exact inv.keep_ms_eq
          transmits_eq := by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.transmits_eq
          dad_one := by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.dad_one
          loopback_s := by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.loopback_s
          clock_eq := by rw [hqb_keep.1, hs2_keep.2.2.2.2.2.2.1]; exact inv.clock_eq
          addrs4_len := by rw [hs2_keep.2.2.2.1]; exact inv.addrs4_len
          addrs4_nodup := by rw [hs2_keep.2.2.1, hs2_keep.2.2.2.1]; exact inv.addrs4_nodup
          addrs4_eq := by rw [hqb_keep.2.1, hs2_keep.2.2.1, hs2_keep.2.2.2.1]; exact inv.addrs4_eq
          nb_nodup := by rw [hs2_keep.2.2.2.2.1]; exact inv.nb_nodup
          nb_resolved_in_table := by rw [hqb_keep.1, hs2_keep.2.2.2.2.1, hs2_keep.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.1]; exact inv.nb_resolved_in_table
          table_in_nb := by rw [hqb_keep.1, hs2_keep.2.2.2.2.1, hs2_keep.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.2.2.1]; exact inv.table_in_nb
          table_pro := by rw [hqb_keep.1, hs2_keep.2.2.2.2.2.2.1]; exact inv.table_pro
          table_nodup := by rw [hqb_keep.1]; exact inv.table_nodup
          asked_bound := by rw [hqb_keep.1, hs2_keep.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.1]; exact inv.asked_bound
          asked_spacing := by rw [hqb_keep.1]; exact inv.asked_spacing
          nb_asked_le := by rw [hs2_keep.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.1]; exact inv.nb_asked_le
          unheld_le := by rw [hs2_keep.2.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.2.2.1]; exact inv.unheld_le
          arp_due_bound := by rw [hs2_keep.2.2.2.1, hs2_keep.2.2.2.2.1, hs2_keep.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.arp_due_bound
          nb_want_unicast := by rw [hs2_keep.2.2.2.2.1]; exact inv.nb_want_unicast
          owed_start_lt := hs2_ost
          owed_len_le := hs2_olen.1
          owed_arp_rel := by rw [hqb_keep.1, hs2_keep.2.1]; exact hs2_arp
          owed_nd_rel := ⟨dr, lv, hp, fun x hx => Or.inl (by rw [hqb_keep.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hd x hx), by
            rw [hs2_keep.2.1]
            have hqb_arp : q_base.arp = q.arp := hqb_keep.1
            have hqb_own : q_base.nd.own = q.nd.own := hqb_keep.2.2.2.1
            exact hl.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, hqb_arp, hqb_own, hqb_cache] using h⟩
          owed_up_start_lt := hs2_ust
          owed_up_len_le := hs2_ulen
          owed_up_eq := hs2_upeq
          ipv6_enabled := hqb_keep.2.2.2.2.2.2.2.2.2.2.2.1
          own_len_le := by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.own_len_le
          own_nonzero := by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.own_nonzero
          own_nodup := by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.own_nodup
          own_eq := by rw [hqb_keep.2.2.2.1, hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.own_eq
          dups_mem := by rw [hqb_keep.2.2.1, hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.dups_mem
          dups_false := by rw [hqb_keep.2.2.1]; exact inv.dups_false
          own_dad_inv := by rw [hqb_keep.2.2.2.2.1, hqb_keep.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.2.2.2.2.2, hs2_keep.2.2.2.2.2.2.1]; exact inv.own_dad_inv
          own_refused_inv := by (try rw [hqb_keep.2.2.2.2.1]); (try rw [hqb_keep.2.2.2.2.2.1]); (try rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2]); (try rw [hs2_keep.2.2.2.2.2.2.1]); exact inv.own_refused_inv
          active_count_lt := by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.active_count_lt
          cache_nodup := by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.cache_nodup
          cache_nonmcast := by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.cache_nonmcast
          cache_eq := by intro a; rw [hqb_cache, hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.cache_eq a
          cache_fields := by
            intro n hn hnz
            rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2] at hn ⊢; rw [hqb_since, hqb_sent, hs2_keep.2.2.2.2.2.2.1]
            have hdl : cacheDeadline { s.nd with routers := s2.nd.routers, dests := s2.nd.dests, generation := s2.nd.generation } n = cacheDeadline s.nd n := by
              unfold cacheDeadline; rfl
            rw [hdl]; exact inv.cache_fields n hn hnz
          cache_failed := by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.cache_failed
          nd_cooldown := by
            rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2, hs2_keep.2.2.2.2.2.2.1]
            cases hobs : observed
            · intro addr valid deadline live
              change q_base.nd.failedUntil (ip6Of addr) = some deadline ↔ _
              rw [show q_base.nd.failedUntil (ip6Of addr) = q.nd.failedUntil (ip6Of addr) by
                simpa [q_base, hobs] using
                  apply6QBase_failedUntil s q address none actions confirmed m observed addr]
              exact inv.nd_cooldown addr valid deadline live
            · refine NdCooldownInv.clearWithoutFailure (key := address) inv.nd_cooldown ?_ ?_
              · intro row member _ same
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem member
                exact (hat0_ne i (by rw [cache_len_8] at hi; omega) _ (List.getElem?_eq_getElem hi) same).elim
              · intro a
                simpa [q_base, hobs] using apply6QBase_failedUntil s q address none actions confirmed m observed a
          owedNs_perm := by rw [hqb_ns, hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.owedNs_perm
          nsTimes_bound := by rw [hqb_keep.2.2.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.nsTimes_bound
          ns_unheld_le := by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2, hs2_keep.2.2.2.2.2.2.1]; exact inv.ns_unheld_le
          cache_spaced_le_since := by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.cache_spaced_le_since
          retransChangedAt_le := by rw [hqb_keep.2.2.2.2.2.2.2.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.1]; exact inv.retransChangedAt_le
          routers_nodup := by rw [hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hr_nodup1
          routers_eq := hqb_routers
          routers_fields := by rw [hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.1]; exact hr_f1
          dests_nodup := by rw [hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hd_nodup1
          dests_nonmcast := by rw [hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact hd_nm1
          dest_next_lt := by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.dest_next_lt
          dests_eq := hqb_dests
          vars_eq := by rw [hqb_keep.2.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.vars_eq
          mtu_bounds := by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.mtu_bounds
          retrans_bounds := by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.retrans_bounds
          reachable_bounds := by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.reachable_bounds
          enabled_eq := by rw [hqb_keep.2.2.2.2.2.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.enabled_eq
          enabled_inv := by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2, hs2_keep.2.2.2.2.2.2.1]; exact inv.enabled_inv
          rs_len := by rw [hqb_keep.2.2.2.2.2.2.2.2.1, hqb_keep.2.2.2.2.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.2.2.2.2.2, hs2_keep.2.2.2.2.2.2.1]; exact inv.rs_len
          rs_last := by rw [hqb_keep.2.2.2.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.2.2.2.2.2, hs2_keep.2.2.2.2.2.2.1]; exact inv.rs_last
          rs_solicit_at := by rw [hqb_keep.2.2.2.2.2.2.2.2.1, hqb_keep.2.2.2.2.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.2.2.2.2.2]; exact inv.rs_solicit_at
          due_bound := by
            obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
            exact ⟨by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2, hs2_keep.2.2.2.2.2.2.2.1]; exact d1,
              by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2, hs2_keep.2.2.2.2.2.2.2.1]; exact d2,
              by rw [hs2_keep.2.2.2.2.2.2.2.2.2.2.2, hs2_keep.2.2.2.2.2.2.2.1]; exact d3,
              by rw [hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.2.1]; exact hr_due1⟩ }
private structure Apply6Pre (c : _root_.Link.Calls.Config) (s : ArrayLink)
    (q : _root_.Link.Calls.State) (address : U128) (en : nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) (m observed : Bool)
    (h12 : Apply6Step12 c s q address (some en) actions confirmed m) where
  at1 : Usize
  s3 : ArrayLink
  place : nd.Neighbour6
  es_col : List _root_.Link.Calls.Ev
  q_col : _root_.Link.Calls.State
  hpre_eq : (do
      let i ← nd.Nd.cache_len Mem h12.s2.nd
      if h12.at0 = i then
        let at1_ ← nd.Nd.victim Mem h12.s2.nd
        if at1_ = i then ok h12.s2
        else
          let s_ ← Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref h12.s2.nd.cache
          let before ← Slice.index_usize s_ at1_
          let self3 ← if decide (h12.at0 = i) && (before.address != 0#u128) then discovery.Link.note_ns_evicted Mem h12.s2 before.ns_spaced_from else ok h12.s2
          let b2 ← discovery.same_reach before.entry.reach en.reach
          let ns_spaced_from ← if h12.at0 = i then ok self3.nd.ns_unheld else ok before.ns_spaced_from
          let (want_ns, b3) ← match actions.solicit with | .Nothing => ok (nd.Solicit.Nothing, true) | .Multicast => ok (nd.Solicit.Multicast, false) | .Unicast => ok (nd.Solicit.Unicast, false)
          let want_ns1 ← if b3 then if (decide (h12.at0 = i) || before.failed) || decide (¬ b2) then ok nd.Solicit.Nothing else ok before.want_ns else ok want_ns
          let b4 ← match confirmed with | .No => ok false | .Yes => ok true
          let (r, b5) ← match en.reach with | .Incomplete => ok (nd.Reach.Incomplete, false) | .Reachable => ok (nd.Reach.Reachable, true) | .Stale => ok (nd.Reach.Stale, false) | .Delay => ok (nd.Reach.Delay, false) | .Probe => ok (nd.Reach.Probe, false)
          let b6 ← match want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
          let (i1, i2, i3) ← if (((decide (h12.at0 = i) || before.failed) || decide (¬ b2)) || (b4 && b5)) || (decide (¬ ((decide (h12.at0 = i) || before.failed) || decide (¬ b2))) && decide (¬ b6)) then do
              let i4 ← if (decide (h12.at0 = i) || before.failed) || decide (¬ b2) then ok 0#u8 else ok before.sent
              let i5 ← match r with
                | .Incomplete => ok core.num.U64.MAX
                | .Reachable => do let i6 ← lift (core.num.U64.saturating_add s.now self3.nd.reachable_ms); discovery.active_at i6
                | .Stale => ok core.num.U64.MAX
                | .Delay => do let i6 ← lift (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS); discovery.active_at i6
                | .Probe => ok core.num.U64.MAX
              ok (s.now, i5, i4)
            else ok (before.since, before.deadline, before.sent)
          discovery.Link.finish_apply6 Mem self3 s.now at1_ { address, entry := en, since := i1, deadline := i2, sent := i3, failed := false, want_ns := want_ns1, ns_spaced_from }
      else
        let s_ ← Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref h12.s2.nd.cache
        let before ← Slice.index_usize s_ h12.at0
        let self3 ← if decide (h12.at0 = i) && (before.address != 0#u128) then discovery.Link.note_ns_evicted Mem h12.s2 before.ns_spaced_from else ok h12.s2
        let b2 ← discovery.same_reach before.entry.reach en.reach
        let ns_spaced_from ← if h12.at0 = i then ok self3.nd.ns_unheld else ok before.ns_spaced_from
        let (want_ns, b3) ← match actions.solicit with | .Nothing => ok (nd.Solicit.Nothing, true) | .Multicast => ok (nd.Solicit.Multicast, false) | .Unicast => ok (nd.Solicit.Unicast, false)
        let want_ns1 ← if b3 then if (decide (h12.at0 = i) || before.failed) || decide (¬ b2) then ok nd.Solicit.Nothing else ok before.want_ns else ok want_ns
        let b4 ← match confirmed with | .No => ok false | .Yes => ok true
        let (r, b5) ← match en.reach with | .Incomplete => ok (nd.Reach.Incomplete, false) | .Reachable => ok (nd.Reach.Reachable, true) | .Stale => ok (nd.Reach.Stale, false) | .Delay => ok (nd.Reach.Delay, false) | .Probe => ok (nd.Reach.Probe, false)
        let b6 ← match want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
        let (i1, i2, i3) ← if (((decide (h12.at0 = i) || before.failed) || decide (¬ b2)) || (b4 && b5)) || (decide (¬ ((decide (h12.at0 = i) || before.failed) || decide (¬ b2))) && decide (¬ b6)) then do
            let i4 ← if (decide (h12.at0 = i) || before.failed) || decide (¬ b2) then ok 0#u8 else ok before.sent
            let i5 ← match r with
              | .Incomplete => ok core.num.U64.MAX
              | .Reachable => do let i6 ← lift (core.num.U64.saturating_add s.now self3.nd.reachable_ms); discovery.active_at i6
              | .Stale => ok core.num.U64.MAX
              | .Delay => do let i6 ← lift (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS); discovery.active_at i6
              | .Probe => ok core.num.U64.MAX
            ok (s.now, i5, i4)
          else ok (before.since, before.deadline, before.sent)
        discovery.Link.finish_apply6 Mem self3 s.now h12.at0 { address, entry := en, since := i1, deadline := i2, sent := i3, failed := false, want_ns := want_ns1, ns_spaced_from }) =
    discovery.Link.finish_apply6 Mem s3 s.now at1 place
  hat1_lt8 : at1.val < 8
  hs3_eq : s3 = { h12.s2 with nd := { h12.s2.nd with ns_unheld := s3.nd.ns_unheld } }
  hpl_addr : place.address = address
  hpl_entry : place.entry = en
  hruns_col : Machines.Rfc.Runs (fun x => x = apply6QBase s q address (some en) actions confirmed m observed) (_root_.Link.Calls.Step c) es_col q_col
  hsil_col : ∀ e ∈ es_col, ∃ a, e = .collect s.now.val a
  hqcol_f :
    let q_base := apply6QBase s q address (some en) actions confirmed m observed
    q_col.arp = q.arp ∧ q_col.addrs4 = q.addrs4 ∧ q_col.dups = q.dups ∧
    q_col.nd.own = q.nd.own ∧ q_col.nd.started = q.nd.started ∧ q_col.nd.dadTimes = q.nd.dadTimes ∧
    q_col.nd.routers = q_base.nd.routers ∧ q_col.nd.dest = q_base.nd.dest ∧ q_col.nd.vars = q.nd.vars ∧
    q_col.nd.owedNa = q_base.nd.owedNa ∧ q_col.nd.owedUp = q_base.nd.owedUp ∧
    q_col.nd.nsTimes = q.nd.nsTimes ∧ q_col.nd.rs = q.nd.rs ∧ q_col.nd.ras = q.nd.ras ∧
    q_col.nd.enabled = q.nd.enabled ∧ q_col.nd.ipv6Disabled = false ∧
    q_col.nd.retransChangedAt = q.nd.retransChangedAt ∧
    q_col.nd.dadFinished = q.nd.dadFinished ∧ (m = true → q_col.nd.missedDeadline = true)
  hact_lt' : activeCount (s.nd.cache.val.set at1.val place) < 8
  hother_ne : ∀ j < 8, j ≠ at1.val → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address
  hcache_eq' : ∀ a, q_col.nd.cache a =
    ((s.nd.cache.val.set at1.val place).find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry))
  hfields' : ∀ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 →
    (n.failed = false → n.since.val = q_col.nd.since (ip6Of n.address)) ∧
    n.since.val ≤ s.now.val ∧
    (n.failed = false → n.sent.val = q_col.nd.sent (ip6Of n.address)) ∧
    n.sent.val ≤ 3 ∧
    (n.want_ns = .Unicast → n.entry.reach ≠ .Incomplete) ∧
    (n.want_ns = .Multicast → n.entry.reach = .Incomplete) ∧
    (n.want_ns ≠ .Nothing → n.sent.val < 3 ∧ (n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)) ∧
    ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe) → n.address ≠ 1#u128) ∧
    (n.failed = false → n.deadline.val = cacheDeadline s.nd n) ∧
    (∀ t : U64, n.ns_spaced_from = .At t → t.val ≤ s.now.val)
  hns_perm' : q_col.nd.owedNs.Perm ((s.nd.cache.val.set at1.val place).filterMap fun n =>
    if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·))
  hns_t : ∀ a t, t ∈ q.nd.nsTimes a →
    (∃ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 ∧ ip6Of n.address = a ∧ ∃ l : U64, n.ns_spaced_from = .At l ∧ t ≤ l.val) ∨
    ((∀ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 → ip6Of n.address ≠ a) ∧
      ∃ u : U64, s3.nd.ns_unheld = .At u ∧ t ≤ u.val)
  hnu_b : ∀ u : U64, s3.nd.ns_unheld = .At u → u.val ≤ s.now.val
  hpl_spaced : ∀ l : U64, place.ns_spaced_from = .At l → l.val ≤ place.since.val
  hpl_since : (∃ nb ∈ s.nd.cache.val, nb.address = address ∧ nb.entry.reach = en.reach ∧
      place.since = nb.since ∧ place.sent = nb.sent ∧ place.want_ns = nb.want_ns) ∨
    place.since = s.now
  hpl_want : actions.solicit ≠ .Nothing → place.want_ns = actions.solicit
  hpl_live : place.failed = false
  hprevious : ∃ row, s.nd.cache.val[at1.val]? = some row ∧
    (row.address ≠ 0#u128 → row.address ≠ address → row.failed = false)

private theorem apply6_dl_comp (s : ArrayLink) (en : nd.Entry) :
    ∃ dl_new : U64,
      (match en.reach with
       | .Incomplete => ok core.num.U64.MAX
       | .Reachable => do let i6 ← lift (core.num.U64.saturating_add s.now s.nd.reachable_ms); discovery.active_at i6
       | .Stale => ok core.num.U64.MAX
       | .Delay => do let i6 ← lift (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS); discovery.active_at i6
       | .Probe => ok core.num.U64.MAX) = ok dl_new ∧
      dl_new.val = match en.reach with
        | .Reachable => activeAt (s.now.val + s.nd.reachable_ms.val)
        | .Delay => activeAt (s.now.val + 5000)
        | _ => U64.max := by
  cases hrc : en.reach with
  | Incomplete | Stale | Probe => exact ⟨core.num.U64.MAX, rfl, u64_max_val⟩
  | Reachable =>
    obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.reachable_ms)
    refine ⟨dl, by simp [lift, hdl], ?_⟩
    rw [hdlv, u64_saturating_add_val]; unfold activeAt; simp only [u64_max_nat]; omega
  | Delay =>
    obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS)
    refine ⟨dl, by simp [lift, hdl], ?_⟩
    rw [hdlv, u64_saturating_add_val]; unfold activeAt
    have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [nd.DELAY_FIRST_PROBE_TIME_MS]
    simp only [u64_max_nat]; omega

private theorem apply6_some_fresh_pre {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (en : nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) (m observed : Bool)
    (haddr_nz : address ≠ 0#u128)
    (haddr_active : ∀ en', some en = some en' →
      (en'.reach = .Incomplete ∨ en'.reach = .Delay ∨ en'.reach = .Probe) → address ≠ 1#u128)
    (hsol_reach : (actions.solicit = .Multicast → ∃ en', some en = some en' ∧ en'.reach = .Incomplete) ∧
      (actions.solicit = .Unicast → ∃ en', some en = some en' ∧ en'.reach = .Probe))
    (hinc_sol : ∀ en', some en = some en' → (en'.reach = .Incomplete ∨ en'.reach = .Probe) →
      (∀ nb ∈ s.nd.cache.val, nb.address = address → nb.failed = true ∨ nb.entry.reach ≠ en'.reach) →
      actions.solicit ≠ .Nothing)
    (hactive_bound : ∀ en', some en = some en' →
      (en'.reach = .Incomplete ∨ en'.reach = .Delay ∨ en'.reach = .Probe) →
      (∀ nb ∈ s.nd.cache.val, nb.address = address →
        nb.failed = true ∨ nb.entry.reach = .Reachable ∨ nb.entry.reach = .Stale) →
      activeCount s.nd.cache.val + 1 < 8)
    (h12 : Apply6Step12 c s q address (some en) actions confirmed m)
    (hfresh : h12.at0 = 8#usize)
    (hvictim8 : ∀ v, nd.Nd.victim Mem s.nd = ok v → v.val < 8) :
    Nonempty (Apply6Pre c s q address en actions confirmed m observed h12) := by
        let q_base := apply6QBase s q address (some en) actions confirmed m observed
        let s2 := h12.s2
        let at0 := h12.at0
        have hs2_nd_fields := h12.hs2_nd_fields
        have hat0_ne : ∀ j < at0.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address := h12.hat0_ne
        have hqb_keep := h12.hqb_keep
        obtain ⟨dl_new, hdl_new_eq, hdl_new_val⟩ := apply6_dl_comp s en
        have hat0_8 : at0.val = 8 := by rw [show at0 = h12.at0 from rfl, hfresh]; rfl
        have hnot_in : ∀ j < 8, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address :=
          fun j hj nb hnb => hat0_ne j (by omega) nb hnb
        have hnot_mem : ∀ nb ∈ s.nd.cache.val, nb.address ≠ address := by
          intro nb hnb; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          exact hnot_in j (by rw [cache_len_8] at hj; exact hj) _ (List.getElem?_eq_getElem hj)
        have hq_none : q.nd.cache (ip6Of address) = none := cache_none_of_absent inv address hnot_mem
        obtain ⟨at1, hat1, hat1_le, hat1_lt_spec, hat1_full⟩ := victim_spec s2.nd
        have hat1_lt8 : at1.val < 8 := by
          have hveq : nd.Nd.victim Mem s2.nd = nd.Nd.victim Mem s.nd := by
            unfold nd.Nd.victim nd.Nd.first_empty nd.Nd.first_stale nd.Nd.earliest_inactive nd.Nd.cache_len
            rw [hs2_nd_fields.2.2.1]
          rw [hveq] at hat1; exact hvictim8 at1 hat1
        have hat1_ne8 : at1 ≠ 8#usize := fun e => by
          have : at1.val = 8 := by rw [e]; rfl
          omega
        obtain ⟨before, hbef_get, hbef_kind⟩ := hat1_lt_spec hat1_lt8
        rw [hs2_nd_fields.2.2.1] at hbef_get
        have hbef_el : s.nd.cache.val[at1.val]'(by rw [cache_len_8]; exact hat1_lt8) = before := by
          have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hat1_lt8 : at1.val < s.nd.cache.val.length)
          rw [hbef_get] at h; exact Option.some.inj h.symm
        obtain ⟨before0, hbef0, hbef0v⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s2.nd.cache.to_slice at1 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hat1_lt8))
        have hbef0_eq : before0 = before := by
          have hc2 : s2.nd.cache = s.nd.cache := hs2_nd_fields.2.2.1
          simp only [Array.val_to_slice, hc2] at hbef0v; rw [hbef0v, hbef_el]
        rw [hbef0_eq] at hbef0
        -- Sub-branch on `before.address ≠ 0` (eviction -> `Step.collect` + `note_ns_evicted`)
        have hcol : ∃ (s3 : ArrayLink) (es_col : List _root_.Link.Calls.Ev) (q_col : _root_.Link.Calls.State),
            (if decide (at0 = 8#usize) && (before.address != 0#u128) then discovery.Link.note_ns_evicted Mem s2 before.ns_spaced_from else ok s2) = ok s3 ∧
            s3 = { s2 with nd := { s2.nd with ns_unheld := s3.nd.ns_unheld } } ∧
            Machines.Rfc.Runs (fun x => x = q_base) (_root_.Link.Calls.Step c) es_col q_col ∧
            (∀ e ∈ es_col, ∃ a, e = .collect s.now.val a) ∧
            (q_col.arp = q.arp ∧ q_col.addrs4 = q.addrs4 ∧ q_col.dups = q.dups ∧
              q_col.nd.own = q.nd.own ∧ q_col.nd.started = q.nd.started ∧ q_col.nd.dadTimes = q.nd.dadTimes ∧
              q_col.nd.routers = q_base.nd.routers ∧ q_col.nd.dest = q_base.nd.dest ∧ q_col.nd.vars = q.nd.vars ∧
              q_col.nd.owedNa = q_base.nd.owedNa ∧ q_col.nd.owedUp = q_base.nd.owedUp ∧
              q_col.nd.nsTimes = q.nd.nsTimes ∧ q_col.nd.rs = q.nd.rs ∧ q_col.nd.ras = q.nd.ras ∧
              q_col.nd.enabled = q.nd.enabled ∧ q_col.nd.ipv6Disabled = false ∧
              q_col.nd.retransChangedAt = q.nd.retransChangedAt ∧
              q_col.nd.dadFinished = q.nd.dadFinished ∧ (m = true → q_col.nd.missedDeadline = true)) ∧
            (∀ a, q_col.nd.cache a =
              if before.address ≠ 0#u128 ∧ a = ip6Of before.address then none else q_base.nd.cache a) ∧
            (∀ a, a ≠ ip6Of before.address ∨ before.address = 0#u128 →
              q_col.nd.since a = q_base.nd.since a ∧ q_col.nd.sent a = q_base.nd.sent a) ∧
            q_col.nd.owedNs = q_base.nd.owedNs ∧
            (∀ a t, t ∈ q.nd.nsTimes a →
              (∃ n ∈ s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6, n.address ≠ 0#u128 ∧ ip6Of n.address = a ∧
                ∃ l : U64, n.ns_spaced_from = .At l ∧ t ≤ l.val) ∨
              ((∀ n ∈ s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6, n.address ≠ 0#u128 → ip6Of n.address ≠ a) ∧
                ∃ u : U64, s3.nd.ns_unheld = .At u ∧ t ≤ u.val)) ∧
            (∀ u : U64, s3.nd.ns_unheld = .At u → u.val ≤ s.now.val) := by
          by_cases hbnz : before.address ≠ 0#u128
          · have hbef_ne_addr : before.address ≠ address := hnot_in at1.val hat1_lt8 before hbef_get
            have hbef_ne_ip : ip6Of before.address ≠ ip6Of address := fun e => hbef_ne_addr (ip6Of_inj e)
            have hbef_reach : before.entry.reach = .Stale ∨ before.entry.reach = .Reachable := by
              rcases hbef_kind with h0 | ⟨hr, _⟩
              · exact absurd h0 hbnz
              · exact hr
            have hbef_live : before.failed = false := by
              cases hf : before.failed
              · rfl
              · have := (inv.cache_failed before (List.mem_of_getElem? hbef_get) hbnz hf).1
                rcases hbef_reach with h | h <;> rw [h] at this <;> cases this
            have hbef_q : q_base.nd.cache (ip6Of before.address) = some (readEntry before.entry) := by
              dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hbef_ne_ip), inv.cache_eq]
              have hfind : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of before.address)) = some before := by
                obtain ⟨p, hp, hple, hpz, hplt, hpne⟩ := place_spec s.nd before.address
                have hiff := cache_find_iff_place s.nd before.address p hple hpz hplt hpne
                have hp_eq : p.val = at1.val := by
                  by_contra hne
                  by_cases hlt : p.val < 8
                  · obtain ⟨_, nb, hnb_get, hnb_addr⟩ := hplt hlt
                    exact inv.cache_nodup p.val at1.val hlt hat1_lt8 hne nb before hnb_get hbef_get (hnb_addr ▸ hbnz) hbnz hnb_addr
                  · exact hpne hbnz at1.val (by omega) before hbef_get rfl
                rw [hiff, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), hp_eq, hbef_get]
              rw [hfind]; simp [hbef_live]
            obtain ⟨m_col, hm_col⟩ := _root_.Link.Calls.exists_missedAt c q_base.nd s.now.val
            have hm_mono : m = true → m_col = true := by
              intro h; unfold _root_.Link.Calls.missedAt at hm_col; exact hm_col.mpr (Or.inl h)
            let q_col : _root_.Link.Calls.State :=
              { q_base.at s.now.val with nd := { q_base.nd.setEntry s.now.val (ip6Of before.address) none false with missedDeadline := m_col } }
            have hstep_col : _root_.Link.Calls.Step c q_base (.collect s.now.val (ip6Of before.address)) q_col := by
              refine ⟨by rw [hqb_keep.1, inv.clock_eq], readEntry before.entry, m_col, hbef_q, ?_, hm_col, rfl⟩
              rcases hbef_reach with hs_r | hr_r
              · left; simp [readEntry, readReach, hs_r]
              · right; simp [readEntry, readReach, hr_r]
            have hcol_at : q_base.at s.now.val = q_base := state_at_self q_base s.now.val inv.clock_eq
            have hqb_ns_col : q_col.nd.owedNs = q_base.nd.owedNs := by
              dsimp only [q_col, _root_.Link.Calls.NdState.setEntry]
              rw [List.filter_eq_self]
              intro p hp
              have hnot_b : p.1 ≠ ip6Of before.address := by
                dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hp
                rcases List.mem_append.mp hp with hp1 | hp2
                · have hmem := inv.owedNs_perm.subset (List.mem_of_mem_filter hp1)
                  obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hmem
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                  have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                  by_cases hz : ((s.nd.cache.val[j]'hj).address == 0#u128) = true
                  · simp [hz] at hfp
                  · simp only [hz, ↓reduceIte] at hfp
                    have hnbz : (s.nd.cache.val[j]'hj).address ≠ 0#u128 := by simpa using hz
                    by_cases hja : j = at1.val
                    · subst hja; rw [hbef_el] at hfp
                      have hwn : before.want_ns = .Nothing := by
                        by_contra hne_w
                        have hcf := (inv.cache_fields before (List.mem_of_getElem? hbef_get) hbnz).2.2.2.2.2.2.1 hne_w
                        rcases hbef_reach with hs_r | hr_r
                        · simp [hs_r] at hcf
                        · simp [hr_r] at hcf
                      simp [hwn, readSolicit] at hfp
                    · have hne_b := inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ _ (List.getElem?_eq_getElem hj) hbef_get hnbz hbnz
                      cases hwn : (s.nd.cache.val[j]'hj).want_ns <;> simp [readSolicit, hwn] at hfp
                      all_goals (subst hfp; exact fun e => hne_b (ip6Of_inj e))
                · obtain ⟨act, _, rfl⟩ := List.mem_map.mp hp2
                  exact Ne.symm hbef_ne_ip
              simp [hnot_b]
            let s3 : ArrayLink := { s2 with nd := { s2.nd with ns_unheld := whenMax s2.nd.ns_unheld before.ns_spaced_from } }
            have hnote : discovery.Link.note_ns_evicted Mem s2 before.ns_spaced_from = ok s3 := note_ns_evicted_spec s2 before.ns_spaced_from
            have hfresh' : at0 = 8#usize := hfresh
            have hcond : (decide (at0 = 8#usize) && (before.address != 0#u128)) = true := by simp [hfresh', hbnz]
            refine ⟨s3, [.collect s.now.val (ip6Of before.address)], q_col,
              by rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]; exact hnote, rfl,
              runs_single_step hstep_col, fun e he => by simp at he; subst he; exact ⟨_, rfl⟩,
              ⟨by dsimp only [q_col]; rw [hcol_at], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                inv.ipv6_enabled, rfl, rfl, hm_mono⟩,
              fun a => by dsimp only [q_col, _root_.Link.Calls.NdState.setEntry]; simp [hbnz],
              fun a ha => by
                have hne : a ≠ ip6Of before.address := ha.resolve_right hbnz
                simp [q_col, _root_.Link.Calls.NdState.setEntry, hne],
              hqb_ns_col, ?_, ?_⟩
            · intro a t ht
              have hnu : s3.nd.ns_unheld = whenMax s.nd.ns_unheld before.ns_spaced_from := by
                change whenMax s2.nd.ns_unheld before.ns_spaced_from = _; rw [hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
              rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hja : j = at1.val
                · subst hja; rw [hbef_el] at hnl hnba
                  obtain ⟨u', hu', hle'⟩ := whenMax_ge_right s.nd.ns_unheld before.ns_spaced_from l hnl
                  refine Or.inr ⟨?_, u', hnu.trans hu', by omega⟩
                  rw [← hnba]
                  exact uncached_of_replaced (cache_len_8 _) hbef_get hbnz inv.cache_nodup
                    (fun h => by simp [nd.NO_NEIGHBOUR6] at h)
                · left
                  refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba, l, hnl, htl⟩
                  have hms : (s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6)[j]'(by rw [List.length_set]; exact hj) = s.nd.cache.val[j]'hj :=
                    List.getElem_set_ne (Ne.symm hja) _
                  exact hms ▸ List.getElem_mem (by rw [List.length_set]; exact hj)
              · obtain ⟨u', hu', hle'⟩ := whenMax_ge_left s.nd.ns_unheld before.ns_spaced_from u hu
                exact Or.inr ⟨uncached_set hnc (fun h => by simp [nd.NO_NEIGHBOUR6] at h), u', hnu.trans hu', by omega⟩
            · intro u hu
              have hnu : s3.nd.ns_unheld = whenMax s.nd.ns_unheld before.ns_spaced_from := by
                change whenMax s2.nd.ns_unheld before.ns_spaced_from = _; rw [hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
              rw [hnu] at hu
              exact whenMax_le_bound _ _ s.now.val inv.ns_unheld_le
                (inv.cache_fields before (List.mem_of_getElem? hbef_get) hbnz).2.2.2.2.2.2.2.2.2 u hu
          · have hbz : before.address = 0#u128 := by by_contra h; exact hbnz h
            have hcond : ¬ ((decide (at0 = 8#usize) && (before.address != 0#u128)) = true) := by simp [hbz]
            refine ⟨s2, [], q_base, by rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)], rfl,
              .nil rfl, by simp,
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                inv.ipv6_enabled, rfl, rfl, id⟩,
              fun a => by simp [hbz], fun _ _ => ⟨rfl, rfl⟩, rfl, ?_, ?_⟩
            · intro a t ht
              rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hja : j = at1.val
                · subst hja; rw [hbef_el, hbz] at hnbz; exact absurd rfl hnbz
                · left
                  refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba, l, hnl, htl⟩
                  have hms : (s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6)[j]'(by rw [List.length_set]; exact hj) = s.nd.cache.val[j]'hj :=
                    List.getElem_set_ne (Ne.symm hja) _
                  exact hms ▸ List.getElem_mem (by rw [List.length_set]; exact hj)
              · exact Or.inr ⟨uncached_set hnc (fun h => by simp [nd.NO_NEIGHBOUR6] at h), u,
                  by rw [hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hu, htu⟩
            · intro u hu; rw [hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hu
              exact inv.ns_unheld_le u hu
        obtain ⟨s3, es_col, q_col, hs3_exec, hs3_eq, hruns_col, hsil_col, hqcol_f, hqcol_cache, hqcol_ss, hqcol_ns, hns_t0, hnu_b⟩ := hcol
        -- A new entry's solicitations are spaced from `ns_unheld` after any eviction.
        let place : nd.Neighbour6 :=
          { address, entry := en, since := s.now, deadline := dl_new, sent := 0#u8, failed := false,
            want_ns := actions.solicit, ns_spaced_from := s3.nd.ns_unheld }
        have hns_t : ∀ a t, t ∈ q.nd.nsTimes a →
            (∃ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 ∧ ip6Of n.address = a ∧
              ∃ l : U64, n.ns_spaced_from = .At l ∧ t ≤ l.val) ∨
            ((∀ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 → ip6Of n.address ≠ a) ∧
              ∃ u : U64, s3.nd.ns_unheld = .At u ∧ t ≤ u.val) := by
          intro a t ht
          rcases hns_t0 a t ht with ⟨n, hn, hnz, hna, hl⟩ | ⟨hnc, u, hu, htu⟩
          · left
            rcases mem_set_swap (y := place) hn with rfl | hn'
            · simp [nd.NO_NEIGHBOUR6] at hnz
            · exact ⟨n, hn', hnz, hna, hl⟩
          · by_cases ha : a = ip6Of address
            · subst ha; left
              have hmem := List.getElem_mem (l := s.nd.cache.val.set at1.val place) (n := at1.val)
                (by rw [List.length_set, cache_len_8]; exact hat1_lt8)
              rw [List.getElem_set_self] at hmem
              exact ⟨place, hmem, haddr_nz, rfl, u, hu, htu⟩
            · refine Or.inr ⟨fun n hn hnz => ?_, u, hu, htu⟩
              rcases mem_set_swap (y := nd.NO_NEIGHBOUR6) hn with rfl | hn'
              · exact fun e => ha e.symm
              · exact hnc n hn' hnz
        have hs3_reach : s3.nd.reachable_ms = s.nd.reachable_ms := by
          rw [hs3_eq]; exact hs2_nd_fields.2.2.2.2.1
        have hact_lt' : activeCount (s.nd.cache.val.set at1.val place) < 8 := by
          have h := activeCount_set s.nd.cache.val at1.val place (by rw [cache_len_8]; exact hat1_lt8)
          dsimp only at h
          have hbef_nact : (before.address != 0#u128 && !before.failed && match before.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false) = false := by
            rcases hbef_kind with h0 | ⟨hs_r | hr_r, _⟩
            · simp [h0]
            · simp [hs_r]
            · simp [hr_r]
          rw [hbef_el] at h; simp only [hbef_nact, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
          cases hrc : en.reach with
          | Reachable | Stale =>
            simp only [place, hrc, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
            rw [h]; exact inv.active_count_lt
          | Incomplete | Delay | Probe =>
            have hab := hactive_bound en rfl (by simp [hrc]) (fun nb hnb hna => absurd hna (hnot_mem nb hnb))
            dsimp only [place] at h ⊢
            simp only [hrc, Bool.and_true, Bool.not_false, bne_iff_ne, haddr_nz, not_false_eq_true, decide_true, ↓reduceIte] at h
            rw [ite_eq_left haddr_nz] at h
            omega
        have hcache_eq' : ∀ a, q_col.nd.cache a =
            ((s.nd.cache.val.set at1.val place).find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
          intro a
          rw [hqcol_cache a, cache_find?_set_other s.nd.cache.val at1.val place (by rw [cache_len_8]; exact hat1_lt8)
            (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
            (fun _ j hj _ nb hnb => hnot_in j (by rw [cache_len_8] at hj; exact hj) nb hnb) a, hbef_el]
          dsimp only [place]
          dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
          by_cases ha : a = ip6Of address
          · subst ha
            have hne_b : ¬ (before.address ≠ 0#u128 ∧ ip6Of address = ip6Of before.address) := by
              rintro ⟨_, heq⟩; exact hnot_in at1.val hat1_lt8 before hbef_get (ip6Of_inj heq.symm)
            simp only [Option.map_some, haddr_nz, hne_b, ne_eq, not_false_eq_true, and_self, Bool.false_eq_true, ↓reduceIte]
          · simp only [haddr_nz, ha, and_false, ↓reduceIte]
            split_ifs with hb
            · rfl
            · rw [inv.cache_eq a]
        have hfields' : ∀ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 →
            (n.failed = false → n.since.val = q_col.nd.since (ip6Of n.address)) ∧ n.since.val ≤ s.now.val ∧
            (n.failed = false → n.sent.val = q_col.nd.sent (ip6Of n.address)) ∧ n.sent.val ≤ 3 ∧
            (n.want_ns = .Unicast → n.entry.reach ≠ .Incomplete) ∧
            (n.want_ns = .Multicast → n.entry.reach = .Incomplete) ∧
            (n.want_ns ≠ .Nothing → n.sent.val < 3 ∧ (n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)) ∧
            ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe) → n.address ≠ 1#u128) ∧
            (n.failed = false → n.deadline.val = cacheDeadline s.nd n) ∧
            (∀ t : U64, n.ns_spaced_from = .At t → t.val ≤ s.now.val) := by
          intro n hn hnz
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
          have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
          by_cases hja : j = at1.val
          · subst hja; rw [List.getElem_set_self]
            have hne_b : ip6Of address ≠ ip6Of before.address ∨ before.address = 0#u128 :=
              Or.inl fun e => hnot_in at1.val hat1_lt8 before hbef_get (ip6Of_inj e.symm)
            have hss := hqcol_ss (ip6Of address) hne_b
            have hmoved : decide ((q.nd.cache (ip6Of address)).map (·.reach) ≠ (Option.map readEntry (some en)).map (·.reach)) = true := by
              rw [hq_none]; simp
            have hsince_p : q_col.nd.since (ip6Of address) = s.now.val := by
              rw [hss.1]; simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hmoved, Bool.true_or, and_self, ↓reduceIte, ite_self]
            have hsent_p : q_col.nd.sent (ip6Of address) = 0 := by
              rw [hss.2]; simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hmoved, and_self, ↓reduceIte]
            refine ⟨fun _ => by simp [place, hsince_p], by simp [place], fun _ => by simp [place, hsent_p], by simp [place],
              fun hw => by obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hw; cases heq; simp [place, hrc],
              fun hw => by obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hw; cases heq; simp [place, hrc],
              fun hw => ⟨by simp [place], by
                cases hws : actions.solicit with
                | Nothing => exact absurd hws hw
                | Multicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hws; cases heq; exact Or.inl hrc
                | Unicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hws; cases heq; exact Or.inr hrc⟩,
              fun hact => haddr_active en rfl hact, fun _ => ?_, fun t ht => hnu_b t ht⟩
            dsimp only [place, cacheDeadline]
            rw [hdl_new_val]
            cases hrc : en.reach with
            | Reachable | Delay | Stale => rfl
            | Incomplete | Probe =>
              have hne_sol := hinc_sol en rfl (by simp [hrc]) (fun nb hnb hna => absurd hna (hnot_mem nb hnb))
              cases hws : actions.solicit with
              | Nothing => exact absurd hws hne_sol
              | Multicast | Unicast => rfl
          · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
            have hget_j : s.nd.cache.val[j]? = some (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) :=
              List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)
            have hne_a : (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ address :=
              hnot_in j hj8 _ hget_j
            have hne_ip : ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ ip6Of address :=
              fun e => hne_a (ip6Of_inj e)
            have hne_b : ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ ip6Of before.address ∨ before.address = 0#u128 := by
              by_cases hbnz : before.address = 0#u128
              · exact Or.inr hbnz
              · left; intro e
                exact inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ _ hget_j hbef_get hnz hbnz (ip6Of_inj e)
            have hss := hqcol_ss _ hne_b
            have hsince_j : q_col.nd.since (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) =
                q.nd.since (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) := by
              rw [hss.1]; simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
            have hsent_j : q_col.nd.sent (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) =
                q.nd.sent (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) := by
              rw [hss.2]; simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
            rw [hsince_j, hsent_j]
            exact inv.cache_fields _ (List.getElem_mem (by rw [cache_len_8]; exact hj8)) hnz
        have hns_perm' : q_col.nd.owedNs.Perm ((s.nd.cache.val.set at1.val place).filterMap fun n =>
            if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
          let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
            fun n => if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)
          have hfm := filterMap_set_perm f s.nd.cache.val at1.val place (by rw [cache_len_8]; exact hat1_lt8)
          have hfbef : f (s.nd.cache.val[at1.val]'(by rw [cache_len_8]; exact hat1_lt8)) = none := by
            rw [hbef_el]; dsimp only [f]
            by_cases hbnz : before.address = 0#u128
            · simp [hbnz]
            · have hwn : before.want_ns = .Nothing := by
                rcases hbef_kind with h0 | ⟨_, hwn⟩
                · exact absurd h0 hbnz
                · exact hwn
              simp [hbnz, hwn, readSolicit]
          have hfpl : (f place).toList = ((readActions actions).filter fun x => x == .multicastNs || x == .unicastNs).map (ip6Of address, ·) := by
            rw [readActions_filter_solicit]; dsimp only [f, place]; simp [haddr_nz]
            cases actions.solicit <;> rfl
          have hfilt_id : q.nd.owedNs.filter (fun p => if p.1 = ip6Of address then
              (p.2 == .multicastNs && (Option.map readEntry (some en)).any (·.reach == .incomplete)) ||
              (p.2 == .unicastNs && (Option.map readEntry (some en)).any (·.reach == .probe)) else true) = q.nd.owedNs := by
            rw [List.filter_eq_self]; intro p hp
            have hmem := inv.owedNs_perm.subset hp
            obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hmem
            have hne := hnot_mem nb hnb
            by_cases hz : (nb.address == 0#u128) = true
            · simp [hz] at hfp
            · simp only [hz, ↓reduceIte] at hfp
              cases hwn : nb.want_ns <;> simp [readSolicit, hwn] at hfp
              all_goals (subst hfp; have hne_ip : ip6Of nb.address ≠ ip6Of address := fun e => hne (ip6Of_inj e); simp [hne_ip])
          rw [hqcol_ns]; dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
          rw [hfilt_id, hfm.1, ← hfpl]
          have h1 := inv.owedNs_perm.append_right (f place).toList
          rw [hfm.2, hfbef, Option.toList_none, List.append_nil] at h1
          refine h1.trans ?_
          have h2 : (((s.nd.cache.val.take at1.val).filterMap f ++ (s.nd.cache.val.drop (at1.val + 1)).filterMap f) ++ (f place).toList).Perm
              ((s.nd.cache.val.take at1.val).filterMap f ++ (f place).toList ++ (s.nd.cache.val.drop (at1.val + 1)).filterMap f) := by
            simp only [List.append_assoc]
            exact List.Perm.append_left _ List.perm_append_comm
          exact h2
        have hprevious : before.address ≠ 0#u128 → before.address ≠ address → before.failed = false := by
          intro valid _
          cases hf : before.failed
          · rfl
          · have reach := (inv.cache_failed before (List.mem_of_getElem? hbef_get) valid hf).1
            rcases hbef_kind with zero | ⟨active, _⟩
            · exact (valid zero).elim
            · rcases active with stale | reachable
              · rw [stale] at reach; cases reach
              · rw [reachable] at reach; cases reach
        refine ⟨⟨at1, s3, place, es_col, q_col, ?_, hat1_lt8, hs3_eq, rfl, rfl, hruns_col, hsil_col, hqcol_f,
          hact_lt', fun j hj _ nb hnb => hnot_in j hj nb hnb, hcache_eq', hfields', hns_perm',
          hns_t, hnu_b, (fun l hl => hnu_b l hl), Or.inr rfl, fun _ => rfl, rfl,
          ⟨before, hbef_get, hprevious⟩⟩⟩
        change _ = _
        have hfresh' : at0 = 8#usize := hfresh
        rw [cache_len_eq, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hfresh'), hat1, Std.bind_ok,
            ite_eq_right_of_eq_false _ _ (eq_false hat1_ne8), mem_cache_ref, Std.bind_ok, hbef0, Std.bind_ok,
            hs3_exec, Std.bind_ok, same_reach_spec, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hfresh'), Std.bind_ok]
        have hdl_step : (match en.reach with
            | .Incomplete => ok core.num.U64.MAX
            | .Reachable => do let i6 ← lift (core.num.U64.saturating_add s.now s3.nd.reachable_ms); discovery.active_at i6
            | .Stale => ok core.num.U64.MAX
            | .Delay => do let i6 ← lift (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS); discovery.active_at i6
            | .Probe => ok core.num.U64.MAX) = ok dl_new := by
          rw [hs3_reach]; cases hrc : en.reach <;> simp [hrc] at hdl_new_eq ⊢
          · exact hdl_new_eq
          · obtain ⟨dl, hdl, _⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.reachable_ms)
            simp [lift, hdl] at hdl_new_eq ⊢; exact hdl_new_eq
          · exact hdl_new_eq
          · obtain ⟨dl, hdl, _⟩ := active_at_val (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS)
            simp [lift, hdl] at hdl_new_eq ⊢; exact hdl_new_eq
          · exact hdl_new_eq
        have hd_fr : decide (h12.at0 = 8#usize) = true := decide_eq_true hfresh
        dsimp only [place]
        rcases en with ⟨erc, elk, ertr⟩
        dsimp only at hdl_step ⊢
        cases actions.solicit <;> cases confirmed <;> cases erc <;>
          (simp only [hd_fr, bind_tc_ok, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.true_or, Bool.or_true, Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and] at hdl_step ⊢;
           try (rw [hdl_step, Std.bind_ok]; simp only [bind_tc_ok, Std.bind_ok, uncurry_apply_pair]);
           try (first | (rw [ok.injEq] at hdl_step; rw [hdl_step]) | rw [← hdl_step]))

private theorem apply6_some_update_ns_perm {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (address : U128) (en : nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed) (m : Bool)
    (at0 : Usize) (before place : nd.Neighbour6)
    (haddr_nz : address ≠ 0#u128) (hat0_lt8 : at0.val < 8)
    (hbef_get : s.nd.cache.val[at0.val]? = some before)
    (hbef_addr : before.address = address)
    (hbef_el : s.nd.cache.val[at0.val]'(by rw [cache_len_8]; exact hat0_lt8) = before)
    (hat0_ne : ∀ j < at0.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address)
    (hother_ne : ∀ j < 8, j ≠ at0.val → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address)
    (hresolicit_wn : (!decide (before.entry.reach = en.reach)) = false → actions.solicit ≠ .Nothing → before.want_ns = .Nothing)
    (hpl_a : place.address = address)
    (hpl_w : place.want_ns = match actions.solicit with
      | .Nothing => if !decide (before.entry.reach = en.reach) then .Nothing else before.want_ns
      | s_ => s_) :
    (apply6QBase s q address (some en) actions confirmed m).nd.owedNs.Perm
      ((s.nd.cache.val.set at0.val place).filterMap fun n =>
        if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
  let q_base := apply6QBase s q address (some en) actions confirmed m
  let moved : Bool := !decide (before.entry.reach = en.reach)
  let want_ns1 : nd.Solicit := match actions.solicit with
    | .Nothing => if moved then .Nothing else before.want_ns
    | s_ => s_
  have hbef_cf := inv.cache_fields before (List.mem_of_getElem? hbef_get) (hbef_addr ▸ haddr_nz)
  let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
    fun n => if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)
  have hfm := filterMap_set_perm f s.nd.cache.val at0.val place (by rw [cache_len_8]; exact hat0_lt8)
  let p_ns : _root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action → Bool := fun p =>
    if p.1 = ip6Of address then
      (p.2 == .multicastNs && (Option.map readEntry (some en)).any (·.reach == .incomplete)) ||
      (p.2 == .unicastNs && (Option.map readEntry (some en)).any (·.reach == .probe))
    else true
  have hqb_ns : q_base.nd.owedNs = q.nd.owedNs.filter p_ns ++ (readSolicit actions.solicit).toList.map (ip6Of address, ·) := by
    dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    rw [readActions_filter_solicit]
  change q_base.nd.owedNs.Perm _
  rw [hqb_ns, hfm.1]
  have h1 := (List.Perm.filter p_ns inv.owedNs_perm).append_right ((readSolicit actions.solicit).toList.map (ip6Of address, ·))
  rw [hfm.2, List.filter_append, List.filter_append] at h1
  have hkeep_list : ∀ l : List nd.Neighbour6, (∀ nb ∈ l, nb.address ≠ address) →
      (l.filterMap f).filter p_ns = l.filterMap f := by
    intro l hl
    rw [List.filter_eq_self]; intro p hp
    obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hp
    have hne_a := hl nb hnb
    dsimp only [f] at hfp
    by_cases hz : (nb.address == 0#u128) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hfp; cases hfp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hfp
      cases hwn : nb.want_ns <;> simp only [readSolicit, hwn, Option.map_none, Option.map_some] at hfp
      · cases hfp
      · cases hfp; have hne_ip : ip6Of nb.address ≠ ip6Of address := fun e => hne_a (ip6Of_inj e); simp only [p_ns, hne_ip, ↓reduceIte]
      · cases hfp; have hne_ip : ip6Of nb.address ≠ ip6Of address := fun e => hne_a (ip6Of_inj e); simp only [p_ns, hne_ip, ↓reduceIte]
  have hkeep_take : ((s.nd.cache.val.take at0.val).filterMap f).filter p_ns = (s.nd.cache.val.take at0.val).filterMap f := by
    refine hkeep_list _ fun nb hnb => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj_lt : j < at0.val := by rw [List.length_take] at hj; omega
    exact hat0_ne j hj_lt _ (by rw [← List.getElem?_take_of_lt hj_lt, List.getElem?_eq_getElem hj])
  have hkeep_drop : ((s.nd.cache.val.drop (at0.val + 1)).filterMap f).filter p_ns = (s.nd.cache.val.drop (at0.val + 1)).filterMap f := by
    refine hkeep_list _ fun nb hnb => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj8 : at0.val + 1 + j < 8 := by rw [List.length_drop, cache_len_8] at hj; omega
    exact hother_ne (at0.val + 1 + j) hj8 (by omega) _ (by rw [← List.getElem?_drop, List.getElem?_eq_getElem hj])
  rw [hkeep_take, hkeep_drop] at h1
  have hmid_eq : (f (s.nd.cache.val[at0.val]'(by rw [cache_len_8]; exact hat0_lt8))).toList.filter p_ns ++ (readSolicit actions.solicit).toList.map (ip6Of address, ·) = (f place).toList := by
    rw [hbef_el]
    dsimp only [f]; rw [hbef_addr, hpl_a, hpl_w]; simp only [haddr_nz, beq_iff_eq, ↓reduceIte]
    cases hm_b : moved with
    | true =>
      have hne_r : before.entry.reach ≠ en.reach := by simp [moved] at hm_b; exact hm_b
      have hfb_nil : ((readSolicit before.want_ns).map (ip6Of address, ·)).toList.filter p_ns = [] := by
        cases hwn : before.want_ns with
        | Nothing => rfl
        | Multicast =>
          have hinc := hbef_cf.2.2.2.2.2.1 hwn
          have hne_inc : en.reach ≠ .Incomplete := fun e => hne_r (hinc.trans e.symm)
          cases hrc : en.reach <;> simp [hrc] at hne_inc ⊢ <;> simp [readSolicit, p_ns, readEntry, readReach, hrc]
        | Unicast =>
          have hpr : before.entry.reach = .Probe := by
            have h := (hbef_cf.2.2.2.2.2.2.1 (by simp [hwn])).2
            have hni := hbef_cf.2.2.2.2.1 hwn
            exact h.resolve_left hni
          have hne_pr : en.reach ≠ .Probe := fun e => hne_r (hpr.trans e.symm)
          cases hrc : en.reach <;> simp [hrc] at hne_pr ⊢ <;> simp [readSolicit, p_ns, readEntry, readReach, hrc]
      rw [hfb_nil, List.nil_append]
      dsimp only [moved] at hm_b; simp only [hm_b, ↓reduceIte]
      cases actions.solicit <;> rfl
    | false =>
      have hsame : before.entry.reach = en.reach := by simp [moved] at hm_b; exact hm_b
      cases hsn : actions.solicit with
      | Nothing =>
        dsimp only [moved] at hm_b
        simp only [hsn, hm_b, Bool.false_eq_true, ↓reduceIte, readSolicit, Option.toList_none, List.map_nil, List.append_nil]
        cases hwn : before.want_ns with
        | Nothing => rfl
        | Multicast =>
          have hinc : en.reach = .Incomplete := hsame.symm.trans (hbef_cf.2.2.2.2.2.1 hwn)
          dsimp only [p_ns]; simp [readSolicit, readEntry, readReach, hinc]
        | Unicast =>
          have hpr : en.reach = .Probe := by
            have h := (hbef_cf.2.2.2.2.2.2.1 (by simp [hwn])).2
            exact hsame.symm.trans (h.resolve_left (hbef_cf.2.2.2.2.1 hwn))
          dsimp only [p_ns]; simp [readSolicit, readEntry, readReach, hpr]
      | Multicast | Unicast =>
        have hwn0 : before.want_ns = .Nothing := hresolicit_wn hm_b (by simp [hsn])
        simp [hwn0, hsn, readSolicit]
  refine h1.trans ?_
  rw [← hmid_eq]
  simp only [List.append_assoc]
  exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

private theorem apply6_some_update_pre {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (en : nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) (m observed : Bool)
    (haddr_nz : address ≠ 0#u128)
    (haddr_active : ∀ en', some en = some en' →
      (en'.reach = .Incomplete ∨ en'.reach = .Delay ∨ en'.reach = .Probe) → address ≠ 1#u128)
    (hsol_reach : (actions.solicit = .Multicast → ∃ en', some en = some en' ∧ en'.reach = .Incomplete) ∧
      (actions.solicit = .Unicast → ∃ en', some en = some en' ∧ en'.reach = .Probe))
    (hinc_sol : ∀ en', some en = some en' → (en'.reach = .Incomplete ∨ en'.reach = .Probe) →
      (∀ nb ∈ s.nd.cache.val, nb.address = address → nb.failed = true ∨ nb.entry.reach ≠ en'.reach) →
      actions.solicit ≠ .Nothing)
    (hactive_bound : ∀ en', some en = some en' →
      (en'.reach = .Incomplete ∨ en'.reach = .Delay ∨ en'.reach = .Probe) →
      (∀ nb ∈ s.nd.cache.val, nb.address = address →
        nb.failed = true ∨ nb.entry.reach = .Reachable ∨ nb.entry.reach = .Stale) →
      activeCount s.nd.cache.val + 1 < 8)
    (hresolicit_ok : actions.solicit ≠ .Nothing →
      ∀ nb ∈ s.nd.cache.val, nb.address = address → (some en).any (fun e => decide (e.reach = nb.entry.reach)) = true →
        nb.want_ns = .Nothing ∧ nb.sent.val < 3)
    (h12 : Apply6Step12 c s q address (some en) actions confirmed m)
    (hfresh : h12.at0 ≠ 8#usize) :
    Nonempty (Apply6Pre c s q address en actions confirmed m observed h12) := by
        let q_base := apply6QBase s q address (some en) actions confirmed m observed
        let s2 := h12.s2
        let at0 := h12.at0
        have hs2_nd_fields := h12.hs2_nd_fields
        have hat0_le : at0.val ≤ 8 := h12.hat0_le
        have hat0_lt : at0.val < 8 → ∃ nb, s.nd.cache.val[at0.val]? = some nb ∧ nb.address = address := h12.hat0_lt
        have hat0_ne : ∀ j < at0.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address := h12.hat0_ne
        obtain ⟨dl_new, hdl_new_eq, hdl_new_val⟩ := apply6_dl_comp s en
        have hat0_lt8 : at0.val < 8 := by
          have hne : at0.val ≠ 8 := fun e => hfresh (UScalar.eq_of_val_eq e)
          omega
        obtain ⟨before, hbef_get, hbef_addr⟩ := hat0_lt hat0_lt8
        have hbef_el : s.nd.cache.val[at0.val]'(by rw [cache_len_8]; exact hat0_lt8) = before := by
          have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hat0_lt8 : at0.val < s.nd.cache.val.length)
          rw [hbef_get] at h; exact Option.some.inj h.symm
        have hbef_mem : before ∈ s.nd.cache.val := List.mem_of_getElem? hbef_get
        have hbef_cf := inv.cache_fields before hbef_mem (hbef_addr ▸ haddr_nz)
        obtain ⟨before0, hbef0, hbef0v⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s2.nd.cache.to_slice at0 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hat0_lt8))
        have hbef0_eq : before0 = before := by
          have hc2 : s2.nd.cache = s.nd.cache := hs2_nd_fields.2.2.1
          simp only [Array.val_to_slice, hc2] at hbef0v; rw [hbef0v, hbef_el]
        rw [hbef0_eq] at hbef0
        have hother_ne : ∀ j < 8, j ≠ at0.val → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address := by
          intro j hj hne nb hnb heq
          exact inv.cache_nodup j at0.val hj hat0_lt8 hne nb before hnb hbef_get (heq ▸ haddr_nz) (hbef_addr ▸ haddr_nz) (heq.trans hbef_addr.symm)
        have hq_view : q.nd.cache (ip6Of address) =
            if before.failed then none else some (readEntry before.entry) := by
          rw [← hbef_addr]; exact cache_of_mem inv hbef_mem (hbef_addr ▸ haddr_nz)
        let moved : Bool := before.failed || !decide (before.entry.reach = en.reach)
        have hnm : moved = false → before.failed = false ∧ before.entry.reach = en.reach := by
          intro h; simp only [moved, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at h; exact h
        have hmv_t : moved = true → before.failed = true ∨ before.entry.reach ≠ en.reach := by
          intro h; simpa [moved] using h
        let confirms : Bool := readConfirmed confirmed && decide (en.reach = .Reachable)
        let re_solicit : Bool := !moved && (match actions.solicit with | .Nothing => false | _ => true)
        have hmoved_q : decide ((q.nd.cache (ip6Of address)).map (·.reach) ≠ (Option.map readEntry (some en)).map (·.reach)) = moved := by
          rw [hq_view]
          cases hbf : before.failed
          · simp only [hbf, Bool.false_eq_true, ↓reduceIte, Option.map_some, ne_eq, Option.some.injEq, moved,
              Bool.false_or]
            by_cases h : before.entry.reach = en.reach
            · simp [h, readEntry]
            · have hne : readReach before.entry.reach ≠ readReach en.reach := fun e => h (readReach_inj e)
              simp [h, hne, readEntry]
          · simp [moved, hbf]
        have hconf_q : (readConfirmed confirmed && (Option.map readEntry (some en)).any (·.reach == .reachable)) = confirms := by
          dsimp only [confirms]; cases confirmed <;> cases hrc : en.reach <;> simp [readConfirmed, readEntry, readReach, hrc]
        have hresolicit_bef : moved = false → actions.solicit ≠ .Nothing → before.want_ns = .Nothing ∧ before.sent.val < 3 := by
          intro hnm' hne_s
          have hsame : before.entry.reach = en.reach := (hnm hnm').2
          exact hresolicit_ok hne_s before hbef_mem hbef_addr (by simp [hsame])
        let want_ns1 : nd.Solicit := match actions.solicit with
          | .Nothing => if moved then .Nothing else before.want_ns
          | s_ => s_
        let place : nd.Neighbour6 :=
          if moved || confirms || re_solicit then
            { address, entry := en, since := s.now, deadline := dl_new,
              sent := if moved then 0#u8 else before.sent, failed := false, want_ns := want_ns1,
              ns_spaced_from := before.ns_spaced_from }
          else
            { address, entry := en, since := before.since, deadline := before.deadline,
              sent := before.sent, failed := false, want_ns := want_ns1, ns_spaced_from := before.ns_spaced_from }
        have hact_lt' : activeCount (s.nd.cache.val.set at0.val place) < 8 := by
          have h := activeCount_set s.nd.cache.val at0.val place (by rw [cache_len_8]; exact hat0_lt8)
          dsimp only at h; rw [hbef_el] at h
          have hpl_a : place.address = address := by dsimp only [place]; split_ifs <;> rfl
          have hpl_e : place.entry = en := by dsimp only [place]; split_ifs <;> rfl
          have hpl_f : place.failed = false := by dsimp only [place]; split_ifs <;> rfl
          simp only [hpl_a, hpl_e, hpl_f, Bool.not_false, Bool.and_true] at h
          have hinv_a := inv.active_count_lt
          cases hrc : en.reach with
          | Reachable | Stale =>
            simp only [hrc, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
            split_ifs at h <;> omega
          | Incomplete | Delay | Probe =>
            simp only [hrc, Bool.and_true, bne_iff_ne, ne_eq, haddr_nz, not_false_eq_true, decide_true, ↓reduceIte] at h
            split_ifs at h with hcount
            · omega
            · have hab := hactive_bound en rfl (by simp [hrc]) (fun nb hnb hna => by
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                by_cases hja : j = at0.val
                · subst hja; rw [hbef_el]
                  cases hbf : before.failed
                  · cases hbrc : before.entry.reach
                    all_goals first
                      | exact Or.inr (Or.inl rfl)
                      | exact Or.inr (Or.inr rfl)
                      | exact absurd (by simp [hbf, hbrc, hbef_addr, haddr_nz]) hcount
                  · exact Or.inl rfl
                · exact absurd hna (hother_ne j hj8 hja _ (List.getElem?_eq_getElem hj)))
              omega
        have hcache_eq' : ∀ a, q_base.nd.cache a =
            ((s.nd.cache.val.set at0.val place).find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
          intro a
          have hpl_a : place.address = address := by dsimp only [place]; split_ifs <;> rfl
          have hpl_e : place.entry = en := by dsimp only [place]; split_ifs <;> rfl
          rw [cache_find?_set_other s.nd.cache.val at0.val place (by rw [cache_len_8]; exact hat0_lt8)
            (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
            (fun _ j hj hne nb hnb => hpl_a.symm ▸ hother_ne j (by rw [cache_len_8] at hj; exact hj) hne nb hnb) a, hbef_el, hbef_addr, hpl_a, hpl_e]
          dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
          by_cases ha : a = ip6Of address
          · subst ha
            have hpl_f : place.failed = false := by dsimp only [place]; split_ifs <;> rfl
            simp [haddr_nz, hpl_f]
          · simp [ha, inv.cache_eq a]
        have hfields' : ∀ n ∈ s.nd.cache.val.set at0.val place, n.address ≠ 0#u128 →
            (n.failed = false → n.since.val = q_base.nd.since (ip6Of n.address)) ∧ n.since.val ≤ s.now.val ∧
            (n.failed = false → n.sent.val = q_base.nd.sent (ip6Of n.address)) ∧ n.sent.val ≤ 3 ∧
            (n.want_ns = .Unicast → n.entry.reach ≠ .Incomplete) ∧
            (n.want_ns = .Multicast → n.entry.reach = .Incomplete) ∧
            (n.want_ns ≠ .Nothing → n.sent.val < 3 ∧ (n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)) ∧
            ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe) → n.address ≠ 1#u128) ∧
            (n.failed = false → n.deadline.val = cacheDeadline s.nd n) ∧
            (∀ t : U64, n.ns_spaced_from = .At t → t.val ≤ s.now.val) := by
          intro n hn hnz
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
          have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
          by_cases hja : j = at0.val
          · subst hja; rw [List.getElem_set_self]
            have hpl_a : place.address = address := by dsimp only [place]; split_ifs <;> rfl
            have hpl_e : place.entry = en := by dsimp only [place]; split_ifs <;> rfl
            have hpl_l : place.ns_spaced_from = before.ns_spaced_from := by dsimp only [place]; split_ifs <;> rfl
            have hpl_w : place.want_ns = want_ns1 := by dsimp only [place]; split_ifs <;> rfl
            have hsince_q : q_base.nd.since (ip6Of address) = if (moved || confirms || re_solicit) = true then s.now.val else q.nd.since (ip6Of address) := by
              dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, re_solicit]
              rw [hmoved_q, hconf_q]
              have hsol_cases : actions.solicit = .Nothing ∨ actions.solicit = .Multicast ∨ actions.solicit = .Unicast := by
                cases actions.solicit <;> simp
              rcases hsol_cases with hws | hws | hws <;> simp only [hws] <;> cases moved <;> cases confirms <;> simp
            have hsent_q : q_base.nd.sent (ip6Of address) = if moved = true then 0 else q.nd.sent (ip6Of address) := by
              dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
              rw [hmoved_q]; simp
            rw [hpl_a, hpl_e, hpl_l, hpl_w, hsince_q, hsent_q]
            have hsince_eq : place.since.val = if (moved || confirms || re_solicit) = true then s.now.val else q.nd.since (ip6Of address) := by
              by_cases hc : (moved || confirms || re_solicit) = true
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
                dsimp only [place]; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
              · have hmf : moved = false := by
                  cases hm : moved
                  · rfl
                  · exact absurd (by simp [hm]) hc
                rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
                dsimp only [place]; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
                exact (hbef_cf.1 (hnm hmf).1).trans (by rw [hbef_addr])
            have hsince_le : place.since.val ≤ s.now.val := by
              dsimp only [place]; split_ifs <;> first | exact le_refl _ | exact hbef_cf.2.1
            have hsent_eq : place.sent.val = if moved = true then 0 else q.nd.sent (ip6Of address) := by
              dsimp only [place]; cases hm_b : moved
              · have hl := (hnm hm_b).1
                cases hc_b : confirms <;> cases hr_b : re_solicit <;> simp [hm_b, hc_b, hr_b, hbef_cf.2.2.1 hl, hbef_addr]
              · cases hc_b : confirms <;> cases hr_b : re_solicit <;> simp [hm_b, hc_b, hr_b]
            have hsent_le : place.sent.val ≤ 3 := by
              dsimp only [place]; cases hm_b : moved <;> cases hc_b : confirms <;> cases hr_b : re_solicit <;> simp [hm_b, hc_b, hr_b, hbef_cf.2.2.2.1]
            have hw_u : want_ns1 = .Unicast → en.reach ≠ .Incomplete := by
              intro hw; dsimp only [want_ns1] at hw
              cases hws : actions.solicit with
              | Unicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hws; cases heq; simp [hrc]
              | Multicast => simp [hws] at hw
              | Nothing =>
                simp only [hws] at hw
                cases hm_b : moved with
                | true => simp [hm_b] at hw
                | false =>
                  simp only [hm_b, Bool.false_eq_true, ↓reduceIte] at hw
                  have hsame : before.entry.reach = en.reach := (hnm hm_b).2
                  rw [← hsame]; exact hbef_cf.2.2.2.2.1 hw
            have hw_m : want_ns1 = .Multicast → en.reach = .Incomplete := by
              intro hw; dsimp only [want_ns1] at hw
              cases hws : actions.solicit with
              | Multicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hws; cases heq; exact hrc
              | Unicast => simp [hws] at hw
              | Nothing =>
                simp only [hws] at hw
                cases hm_b : moved with
                | true => simp [hm_b] at hw
                | false =>
                  simp only [hm_b, Bool.false_eq_true, ↓reduceIte] at hw
                  have hsame : before.entry.reach = en.reach := (hnm hm_b).2
                  rw [← hsame]; exact hbef_cf.2.2.2.2.2.1 hw
            have hw_nz : want_ns1 ≠ .Nothing → place.sent.val < 3 ∧ (en.reach = .Incomplete ∨ en.reach = .Probe) := by
              intro hw
              cases hm_b : moved with
              | true =>
                have hs0 : place.sent.val = 0 := by dsimp only [place]; simp [hm_b]
                refine ⟨by omega, ?_⟩
                dsimp only [want_ns1] at hw; simp only [hm_b, ↓reduceIte] at hw
                cases hws : actions.solicit with
                | Nothing => simp [hws] at hw
                | Multicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hws; cases heq; exact Or.inl hrc
                | Unicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hws; cases heq; exact Or.inr hrc
              | false =>
                have hsame : before.entry.reach = en.reach := (hnm hm_b).2
                have hps : place.sent.val = before.sent.val := by
                  dsimp only [place]; cases confirms <;> cases re_solicit <;> simp [hm_b]
                cases hws : actions.solicit with
                | Nothing =>
                  have hw_eq : want_ns1 = before.want_ns := by simp [want_ns1, hws, hm_b]
                  rw [hw_eq] at hw
                  have hcfw := hbef_cf.2.2.2.2.2.2.1 hw
                  rw [hps, ← hsame]; exact hcfw
                | Multicast =>
                  have hlt3 := (hresolicit_bef hm_b (by simp [hws])).2
                  obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hws; cases heq
                  rw [hps]; exact ⟨hlt3, Or.inl hrc⟩
                | Unicast =>
                  have hlt3 := (hresolicit_bef hm_b (by simp [hws])).2
                  obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hws; cases heq
                  rw [hps]; exact ⟨hlt3, Or.inr hrc⟩
            have hdl_eq : place.deadline.val = cacheDeadline s.nd place := by
              unfold cacheDeadline; rw [hpl_e, hpl_w]
              cases hm_b : moved with
              | true =>
                have hpd : place.deadline = dl_new := by dsimp only [place]; simp [hm_b]
                have hps : place.since = s.now := by dsimp only [place]; simp [hm_b]
                rw [hpd, hps, hdl_new_val]
                cases hrc : en.reach with
                | Reachable | Delay | Stale => rfl
                | Incomplete | Probe =>
                  have hne_r := hmv_t hm_b
                  have hne_sol := hinc_sol en rfl (by simp [hrc]) (fun nb hnb hna => by
                    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hnb
                    have hi8 : i < 8 := by rw [cache_len_8] at hi; exact hi
                    by_cases hia : i = at0.val
                    · subst hia; rw [hbef_el]; exact hne_r
                    · exact absurd hna (hother_ne i hi8 hia _ (List.getElem?_eq_getElem hi)))
                  have hw_eq : want_ns1 = actions.solicit := by cases hws : actions.solicit <;> simp [want_ns1, hm_b, hws]
                  rw [hw_eq]; cases hws : actions.solicit with
                  | Nothing => exact absurd hws hne_sol
                  | Multicast | Unicast => rfl
              | false =>
                have hsame : before.entry.reach = en.reach := (hnm hm_b).2
                cases hws : actions.solicit with
                | Nothing =>
                  have hre_f : re_solicit = false := by simp [re_solicit, hws]
                  have hw_eq : want_ns1 = before.want_ns := by simp [want_ns1, hws, hm_b]
                  cases hc_b : confirms with
                  | true =>
                    have hrc : en.reach = .Reachable := by simp [confirms] at hc_b; exact hc_b.2
                    have hpd : place.deadline = dl_new := by dsimp only [place]; simp [hm_b, hc_b]
                    have hps : place.since = s.now := by dsimp only [place]; simp [hm_b, hc_b]
                    rw [hpd, hps, hdl_new_val, hrc]
                  | false =>
                    have hpd : place.deadline = before.deadline := by dsimp only [place]; simp [hm_b, hc_b, hre_f]
                    have hps : place.since = before.since := by dsimp only [place]; simp [hm_b, hc_b, hre_f]
                    rw [hpd, hps, hw_eq, ← hsame]; exact hbef_cf.2.2.2.2.2.2.2.2.1 (hnm hm_b).1
                | Multicast =>
                  have hre_t : re_solicit = true := by simp [re_solicit, hm_b, hws]
                  have hpd : place.deadline = dl_new := by dsimp only [place]; simp [hre_t]
                  have hw_eq : want_ns1 = .Multicast := by simp [want_ns1, hws]
                  obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hws; cases heq
                  rw [hpd, hdl_new_val, hw_eq, hrc]
                | Unicast =>
                  have hre_t : re_solicit = true := by simp [re_solicit, hm_b, hws]
                  have hpd : place.deadline = dl_new := by dsimp only [place]; simp [hre_t]
                  have hw_eq : want_ns1 = .Unicast := by simp [want_ns1, hws]
                  obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hws; cases heq
                  rw [hpd, hdl_new_val, hw_eq, hrc]
            exact ⟨fun _ => hsince_eq, hsince_le, fun _ => hsent_eq, hsent_le, hw_u, hw_m, hw_nz,
              fun h => haddr_active en rfl h, fun _ => hdl_eq, hbef_cf.2.2.2.2.2.2.2.2.2⟩
          · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
            have hne_a : (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ address :=
              hother_ne j hj8 hja _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8))
            have hne_ip : ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ ip6Of address :=
              fun e => hne_a (ip6Of_inj e)
            have hsince_j : q_base.nd.since (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) =
                q.nd.since (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) := by
              simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
            have hsent_j : q_base.nd.sent (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) =
                q.nd.sent (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) := by
              simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
            rw [hsince_j, hsent_j]
            exact inv.cache_fields _ (List.getElem_mem (by rw [cache_len_8]; exact hj8)) hnz
        have hns_perm' : q_base.nd.owedNs.Perm ((s.nd.cache.val.set at0.val place).filterMap fun n =>
            if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) :=
          apply6_some_update_ns_perm inv address en actions confirmed m at0 before place
            haddr_nz hat0_lt8 hbef_get hbef_addr hbef_el hat0_ne hother_ne
            (fun hnm' hne => by
              rcases Bool.eq_false_or_eq_true before.failed with hbf | hbf
              · exact (inv.cache_failed before hbef_mem (hbef_addr ▸ haddr_nz) hbf).2.1
              · exact (hresolicit_bef (by simpa [moved, hbf] using hnm') hne).1)
            (by dsimp only [place]; split_ifs <;> rfl)
            (by
              have hpw : place.want_ns = want_ns1 := by dsimp only [place]; split_ifs <;> rfl
              rw [hpw]; dsimp only [want_ns1, moved]
              rcases Bool.eq_false_or_eq_true before.failed with hbf | hbf
              · have hwn := (inv.cache_failed before hbef_mem (hbef_addr ▸ haddr_nz) hbf).2.1
                cases actions.solicit <;> simp [hbf, hwn]
              · simp [hbf])
        refine ⟨⟨at0, s2, place, [], q_base, ?_, hat0_lt8, rfl,
          by dsimp only [place]; split_ifs <;> rfl,
          by dsimp only [place]; split_ifs <;> rfl,
          .nil rfl, by simp,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv.ipv6_enabled, rfl, rfl, id⟩,
          hact_lt', hother_ne, hcache_eq', hfields', hns_perm', ?_, ?_, ?_, ?_, ?_,
          (by dsimp only [place]; split_ifs <;> rfl),
          ⟨before, hbef_get, fun _ distinct => (distinct hbef_addr).elim⟩⟩⟩
        · change _ = _
          rw [cache_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hfresh),
              mem_cache_ref, Std.bind_ok, hbef0, Std.bind_ok]
          have hfresh' : at0 ≠ 8#usize := hfresh
          have hcond : ¬ ((decide (at0 = 8#usize) && (before.address != 0#u128)) = true) := by simp [hfresh']
          rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), Std.bind_ok,
              same_reach_spec, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hfresh'), Std.bind_ok]
          have hs2_reach : s2.nd.reachable_ms = s.nd.reachable_ms := hs2_nd_fields.2.2.2.2.1
          have hdl_step : (match en.reach with
              | .Incomplete => ok core.num.U64.MAX
              | .Reachable => do let i6 ← lift (core.num.U64.saturating_add s.now s2.nd.reachable_ms); discovery.active_at i6
              | .Stale => ok core.num.U64.MAX
              | .Delay => do let i6 ← lift (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS); discovery.active_at i6
              | .Probe => ok core.num.U64.MAX) = ok dl_new := by
            rw [hs2_reach]; cases hrc : en.reach <;> simp [hrc] at hdl_new_eq ⊢
            · exact hdl_new_eq
            · obtain ⟨dl, hdl, _⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.reachable_ms)
              simp [lift, hdl] at hdl_new_eq ⊢; exact hdl_new_eq
            · exact hdl_new_eq
            · obtain ⟨dl, hdl, _⟩ := active_at_val (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS)
              simp [lift, hdl] at hdl_new_eq ⊢; exact hdl_new_eq
            · exact hdl_new_eq
          have hd_fr : decide (h12.at0 = 8#usize) = false := decide_eq_false hfresh
          dsimp only [place, want_ns1, moved, confirms, re_solicit]
          rcases en with ⟨erc, elk, ertr⟩
          dsimp only at hdl_step ⊢
          have hd_nt : decide (¬ true = true) = false := by decide
          have hd_nf : decide (¬ false = true) = true := by decide
          have hd_nT : decide (¬ True) = false := by decide
          have hd_nF : decide (¬ False) = true := by decide
          have hsol_cases : actions.solicit = .Nothing ∨ actions.solicit = .Multicast ∨ actions.solicit = .Unicast := by
            cases actions.solicit <;> simp
          rcases Bool.eq_false_or_eq_true before.failed with hbf | hbf
          all_goals
            by_cases hmv : before.entry.reach = erc
            · have hd_mv : decide (before.entry.reach = erc) = true := decide_eq_true hmv
              rcases hsol_cases with hws | hws | hws <;> simp only [hws] <;> cases confirmed <;> cases erc <;>
                (simp only [hbf, hd_fr, hd_mv, hd_nt, hd_nf, hd_nT, hd_nF, readConfirmed, bind_tc_ok, Std.bind_ok, uncurry_apply_pair,
                  ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true,
                  Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and] at hdl_step ⊢;
                 try (rw [hdl_step, Std.bind_ok]; simp only [bind_tc_ok, Std.bind_ok, uncurry_apply_pair]);
                 try (first | (rw [ok.injEq] at hdl_step; rw [hdl_step]) | rw [← hdl_step]);
                 try rfl)
            · have hd_mv : decide (before.entry.reach = erc) = false := decide_eq_false hmv
              rcases hsol_cases with hws | hws | hws <;> simp only [hws] <;> cases confirmed <;> cases erc <;>
                (simp only [hbf, hd_fr, hd_mv, hd_nt, hd_nf, hd_nT, hd_nF, readConfirmed, bind_tc_ok, Std.bind_ok, uncurry_apply_pair,
                  ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true,
                  Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and] at hdl_step ⊢;
                 try (rw [hdl_step, Std.bind_ok]; simp only [bind_tc_ok, Std.bind_ok, uncurry_apply_pair]);
                 try (first | (rw [ok.injEq] at hdl_step; rw [hdl_step]) | rw [← hdl_step]);
                 try rfl)
        · intro a t ht
          rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
            by_cases hja : j = at0.val
            · subst hja; rw [hbef_el] at hnba hnl
              have hpl_a : place.address = address := by dsimp only [place]; split_ifs <;> rfl
              have hpl_l : place.ns_spaced_from = before.ns_spaced_from := by dsimp only [place]; split_ifs <;> rfl
              left; refine ⟨place, ?_, hpl_a ▸ haddr_nz, by rw [hpl_a, ← hbef_addr]; exact hnba, l, hpl_l ▸ hnl, htl⟩
              have hms : (s.nd.cache.val.set at0.val place)[at0.val]'(by rw [List.length_set]; exact hj) = place :=
                List.getElem_set_self _
              have hmem : (s.nd.cache.val.set at0.val place)[at0.val]'(by rw [List.length_set]; exact hj) ∈ s.nd.cache.val.set at0.val place :=
                List.getElem_mem _
              rw [hms] at hmem; exact hmem
            · left; refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba, l, hnl, htl⟩
              have hms : (s.nd.cache.val.set at0.val place)[j]'(by rw [List.length_set]; exact hj) = s.nd.cache.val[j]'hj :=
                List.getElem_set_ne (Ne.symm hja) _
              exact hms ▸ List.getElem_mem (by rw [List.length_set]; exact hj)
          · have hpl_a : place.address = address := by dsimp only [place]; split_ifs <;> rfl
            refine Or.inr ⟨uncached_set hnc (fun _ => ?_), u,
              by rw [hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hu, htu⟩
            rw [hpl_a, ← hbef_addr]; exact hnc before hbef_mem (hbef_addr ▸ haddr_nz)
        · intro u hu; rw [hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hu
          exact inv.ns_unheld_le u hu
        · intro l hl
          have hpl_l : place.ns_spaced_from = before.ns_spaced_from := by dsimp only [place]; split_ifs <;> rfl
          rw [hpl_l] at hl
          have h1 := inv.cache_spaced_le_since before hbef_mem (hbef_addr ▸ haddr_nz) l hl
          have h2 := (inv.cache_fields before hbef_mem (hbef_addr ▸ haddr_nz)).2.1
          dsimp only [place]; split_ifs <;> dsimp only <;> omega
        · dsimp only [place]
          by_cases hcond : (moved || confirms || re_solicit) = true
          · exact Or.inr (by simp only [hcond, ↓reduceIte])
          · have hmv_f : moved = false := by cases hm : moved; rfl; simp [hm] at hcond
            have hrc_eq : before.entry.reach = en.reach := (hnm hmv_f).2
            have hsol_n : actions.solicit = .Nothing := by
              cases hws : actions.solicit with
              | Nothing => rfl
              | Multicast | Unicast =>
                have hre_t : re_solicit = true := by simp [re_solicit, hmv_f, hws]
                simp [hre_t] at hcond
            have hwn_eq : want_ns1 = before.want_ns := by simp [want_ns1, hsol_n, hmv_f]
            have hcond_f : (moved || confirms || re_solicit) = false := Bool.eq_false_iff.mpr hcond
            simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
            exact Or.inl ⟨before, hbef_mem, hbef_addr, hrc_eq, rfl, rfl, hwn_eq⟩
        · intro hsol_nz
          have hpw : place.want_ns = want_ns1 := by dsimp only [place]; split_ifs <;> rfl
          rw [hpw]; cases h : actions.solicit <;> simp [want_ns1, h] at hsol_nz ⊢

private theorem runs_preserve_field {c : _root_.Link.Calls.Config} {q0 q' : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev} {α : Type} (read : _root_.Link.Calls.State → α)
    (hrun : Machines.Rfc.Runs (fun x => x = q0) (_root_.Link.Calls.Step c) es q')
    (hpres : ∀ e ∈ es, ∀ q q'', _root_.Link.Calls.Step c q e q'' → read q'' = read q) :
    read q' = read q0 := by
  revert hpres
  induction hrun with
  | nil h => intro _; rw [h]
  | snoc r s ih =>
    rename_i log q1 q2 e
    intro hpres
    rw [hpres e (List.mem_append_right _ (List.mem_singleton_self _)) q1 q2 s]
    exact ih (fun e' he' => hpres e' (List.mem_append_left _ he'))

/-- A run whose every step keeps the refused Duplicate Address Detection
solicitations ends with them as it started. -/
theorem runs_preserve_dadRefused {c : _root_.Link.Calls.Config} {q0 q' : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev}
    (hrun : Machines.Rfc.Runs (fun x => x = q0) (_root_.Link.Calls.Step c) es q')
    (hpres : ∀ e ∈ es, ∀ q q'', _root_.Link.Calls.Step c q e q'' → q''.nd.dadRefused = q.nd.dadRefused) :
    q'.nd.dadRefused = q0.nd.dadRefused :=
  runs_preserve_field (fun q => q.nd.dadRefused) hrun hpres

theorem step_collect_dadRefused {c : _root_.Link.Calls.Config} {q q'' : _root_.Link.Calls.State}
    {t : Nat} {a : _root_.Link.Nd.Ip6} (h : _root_.Link.Calls.Step c q (.collect t a) q'') :
    q''.nd.dadRefused = q.nd.dadRefused := by
  obtain ⟨-, en, m, -, -, -, rfl⟩ := h; rfl

theorem step_nsUnsendable_dadRefused {c : _root_.Link.Calls.Config} {q q'' : _root_.Link.Calls.State}
    {t : Nat} {a : _root_.Link.Nd.Ip6} {act : _root_.Link.Nd.Host.Action}
    (h : _root_.Link.Calls.Step c q (.nsUnsendable t a act) q'') :
    q''.nd.dadRefused = q.nd.dadRefused := by
  obtain ⟨-, -, -, -, m, -, rfl⟩ := h; rfl

/-- A run whose every step keeps the IPv4 cooldowns ends with them as it started. -/
theorem runs_preserve_failed4 {c : _root_.Link.Calls.Config} {q0 q' : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev}
    (hrun : Machines.Rfc.Runs (fun x => x = q0) (_root_.Link.Calls.Step c) es q')
    (hpres : ∀ e ∈ es, ∀ q q'', _root_.Link.Calls.Step c q e q'' → q''.failed4 = q.failed4) :
    q'.failed4 = q0.failed4 :=
  runs_preserve_field (fun q => q.failed4) hrun hpres

theorem step_collect_failed4 {c : _root_.Link.Calls.Config} {q q'' : _root_.Link.Calls.State}
    {t : Nat} {a : _root_.Link.Nd.Ip6} (h : _root_.Link.Calls.Step c q (.collect t a) q'') :
    q''.failed4 = q.failed4 := by
  obtain ⟨-, en, m, -, -, -, rfl⟩ := h; rfl

theorem step_nsUnsendable_failed4 {c : _root_.Link.Calls.Config} {q q'' : _root_.Link.Calls.State}
    {t : Nat} {a : _root_.Link.Nd.Ip6} {act : _root_.Link.Nd.Host.Action}
    (h : _root_.Link.Calls.Step c q (.nsUnsendable t a act) q'') :
    q''.failed4 = q.failed4 := by
  obtain ⟨-, -, -, -, m, -, rfl⟩ := h; rfl

private theorem apply6_finish {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (en : nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m observed : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m)
    (haddr_nz : address ≠ 0#u128) (haddr_nm : address.val / 2 ^ 120 ≠ 0xff)
    (h12 : Apply6Step12 c s q address (some en) actions confirmed m)
    (hpre : Apply6Pre c s q address en actions confirmed m observed h12)
    (hquiet : observed = false → ∀ row ∈ s.nd.cache.val, row.address = address →
      row.failed = true → row.deadline.val ≤ s.now.val) :
    let q_base := apply6QBase s q address (some en) actions confirmed m observed
    ∃ s' es q',
      discovery.Link.apply6 Mem s s.now address (some en) actions confirmed = ok s' ∧
      s' = { s with
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
        due := s'.due } ∧
      Apply6Post s address (some en) actions s' ∧
      Machines.Rfc.Runs (fun x => x = q_base) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e ∧
        ((∃ a, e = .collect s.now.val a) ∨
         ((∃ act, e = .nsUnsendable s.now.val (ip6Of address) act) ∧
           ¬ ∃ a, q.nd.assigned a = true))) ∧
      StateInv c s' q' := by
    intro q_base
    unfold discovery.Link.apply6
    obtain ⟨s1, s2, hs1_eq, hs2_eq, hs12_step, hr_nodup1, hr_eq1, hr_f1, hr_due1, hd_nodup1, hd_nm1, hd_eq1,
      hs2_ost, hs2_olen, hs2_arp, hs2_ust, hs2_ulen, hs2_upeq, hs2_nd, hs2_keep, hs2_no_unr, hs2_nd_fields,
      at0, hat0, _, _, _, _, _, _⟩ := h12
    obtain ⟨at1, s3, place, es_col, q_col, hpre_eq, hat1_lt8, hs3_eq, hpl_addr, hpl_entry,
      hruns_col, hsil_col, hqcol_f, hact_lt', hother_ne, hcache_eq', hfields', hns_perm',
      hns_t, hnu_b, hpl_spaced, hpl_since, hpl_want, hpl_live, hprevious⟩ := hpre
    have hs3_eq' : s3 = { s2 with nd := { s2.nd with ns_unheld := s3.nd.ns_unheld } } := hs3_eq
    have hs3_nd_f : s3.nd.own = s.nd.own ∧ s3.nd.own_len = s.nd.own_len ∧ s3.nd.cache = s.nd.cache ∧
        s3.nd.retrans_ms = s.nd.retrans_ms ∧ s3.nd.reachable_ms = s.nd.reachable_ms ∧
        s3.nd.routers = s1.nd.routers ∧ s3.nd.dests = s1.nd.dests ∧
        s3.now = s.now ∧ s3.due = s.due ∧ s3.address = s.address ∧
        s3.owed = s2.owed ∧ s3.owed_start = s2.owed_start ∧ s3.owed_len = s2.owed_len ∧
        s3.owed_up = s2.owed_up ∧ s3.owed_up_start = s2.owed_up_start ∧ s3.owed_up_len = s2.owed_up_len := by
      rw [hs3_eq']
      exact ⟨hs2_nd_fields.1, hs2_nd_fields.2.1, hs2_nd_fields.2.2.1, hs2_nd_fields.2.2.2.2.2.1,
        hs2_nd_fields.2.2.2.2.1, hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hs2_nd_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        hs2_keep.2.2.2.2.2.2.1, hs2_keep.2.2.2.2.2.2.2.1, hs2_keep.2.1, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hpl_mem : place ∈ s.nd.cache.val.set at1.val place := by
      have hms : (s.nd.cache.val.set at1.val place)[at1.val]'(by rw [List.length_set, cache_len_8]; exact hat1_lt8) = place :=
        List.getElem_set_self _
      have hmem := List.getElem_mem (l := s.nd.cache.val.set at1.val place) (n := at1.val) (by rw [List.length_set, cache_len_8]; exact hat1_lt8)
      rw [hms] at hmem; exact hmem
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hfields' place hpl_mem (hpl_addr ▸ haddr_nz)
    have hpl_cf := And.intro (c1 hpl_live) (And.intro c2 (And.intro (c3 hpl_live) (And.intro c4
      (And.intro c5 (And.intro c6 (And.intro c7 (And.intro c8 (And.intro (c9 hpl_live) c10))))))))
    -- Analyze `finish_apply6`
    obtain ⟨asrc, hasrc, _, hasrc_z⟩ := assigned_source_spec s3.nd (by rw [hs3_nd_f.2.1]; exact inv.own_len_le)
      (fun i hi o ho => (inv.own_nonzero i (by rw [← hs3_nd_f.2.1]; exact hi) o (by rw [← hs3_nd_f.1]; exact ho)).1)
    have hno_ass : asrc = 0#u128 → ¬ ∃ a, q_col.nd.assigned a = true := by
      intro haz; rintro ⟨a, ha⟩
      unfold _root_.Link.Calls.NdState.assigned at ha
      rw [hqcol_f.2.2.2.1, inv.own_eq, List.any_eq_true] at ha
      obtain ⟨x, hx, hxp⟩ := ha
      obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hx
      cases hst : o.state <;> simp [hst] at hfm
      · subst hfm; simp at hxp
      · exact hasrc_z haz o (by rw [hs3_nd_f.1, hs3_nd_f.2.1]; exact ho) hst
    -- Branch in `finish_apply6`: `want_ns ≠ Nothing ∧ asrc = 0` vs not
    have hns_branch : ∃ (place1 : nd.Neighbour6) (es_ns : List _root_.Link.Calls.Ev) (q_ns : _root_.Link.Calls.State),
        (∀ {α : Type} (K : ArrayNd × nd.Entry × U64 × U64 × U8 × nd.Solicit → Result α),
          (do
            let (s_, b) ← match place.want_ns with | .Nothing => ok (nd.Solicit.Nothing, true) | .Multicast => ok (nd.Solicit.Multicast, false) | .Unicast => ok (nd.Solicit.Unicast, false)
            let i ← nd.Nd.assigned_source Mem s3.nd
            let res ← if (¬ b) && (i = 0#u128) then do
                let i4 ← lift (core.num.U8.saturating_add place.sent 1#u8)
                let (r, b1) ← match place.entry.reach with
                  | .Incomplete => ok (nd.Reach.Incomplete, true) | .Reachable => ok (nd.Reach.Reachable, false)
                  | .Stale => ok (nd.Reach.Stale, false) | .Delay => ok (nd.Reach.Delay, false) | .Probe => ok (nd.Reach.Probe, true)
                let (n1, i5) ← if b1 then do let i6 ← lift (core.num.U64.saturating_add s.now s3.nd.retrans_ms); let i7 ← discovery.active_at i6; ok (s3.nd, i7)
                  else ok (s3.nd, place.deadline)
                ok (n1, { place.entry with reach := r }, s.now, i5, i4, nd.Solicit.Nothing)
              else ok (s3.nd, place.entry, place.since, place.deadline, place.sent, s_)
            K res) = K (s3.nd, place1.entry, place1.since, place1.deadline, place1.sent, place1.want_ns)) ∧
        place1 = { place with since := place1.since, deadline := place1.deadline, sent := place1.sent, want_ns := place1.want_ns } ∧
        Machines.Rfc.Runs (fun x => x = q_col) (_root_.Link.Calls.Step c) es_ns q_ns ∧
        (∀ e ∈ es_ns, (∃ act, e = .nsUnsendable s.now.val (ip6Of address) act) ∧
          ¬ ∃ a, q.nd.assigned a = true) ∧
        (q_ns.arp = q.arp ∧ q_ns.addrs4 = q.addrs4 ∧ q_ns.dups = q.dups ∧
          q_ns.nd.own = q.nd.own ∧ q_ns.nd.started = q.nd.started ∧ q_ns.nd.dadTimes = q.nd.dadTimes ∧
          q_ns.nd.cache = q_col.nd.cache ∧ q_ns.nd.routers = q_base.nd.routers ∧ q_ns.nd.dest = q_base.nd.dest ∧
          q_ns.nd.vars = q.nd.vars ∧ q_ns.nd.owedNa = q_base.nd.owedNa ∧ q_ns.nd.owedUp = q_base.nd.owedUp ∧
          q_ns.nd.nsTimes = q.nd.nsTimes ∧ q_ns.nd.rs = q.nd.rs ∧ q_ns.nd.ras = q.nd.ras ∧
          q_ns.nd.enabled = q.nd.enabled ∧ q_ns.nd.ipv6Disabled = false ∧
          q_ns.nd.retransChangedAt = q.nd.retransChangedAt ∧
          q_ns.nd.dadFinished = q.nd.dadFinished ∧ (q_col.nd.missedDeadline = true → q_ns.nd.missedDeadline = true)) ∧
        (∀ n ∈ s.nd.cache.val.set at1.val place1, n.address ≠ 0#u128 →
          (n.failed = false → n.since.val = q_ns.nd.since (ip6Of n.address)) ∧ n.since.val ≤ s.now.val ∧
          (n.failed = false → n.sent.val = q_ns.nd.sent (ip6Of n.address)) ∧ n.sent.val ≤ 3 ∧
          (n.want_ns = .Unicast → n.entry.reach ≠ .Incomplete) ∧
          (n.want_ns = .Multicast → n.entry.reach = .Incomplete) ∧
          (n.want_ns ≠ .Nothing → n.sent.val < 3 ∧ (n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)) ∧
          ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe) → n.address ≠ 1#u128) ∧
          (n.failed = false → n.deadline.val = cacheDeadline s.nd n) ∧
          (∀ t : U64, n.ns_spaced_from = .At t → t.val ≤ s.now.val)) ∧
        q_ns.nd.owedNs.Perm ((s.nd.cache.val.set at1.val place1).filterMap fun n =>
          if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) ∧
        (asrc ≠ 0#u128 → place1 = place) ∧
        (place1 = place ∨ place1.since = s.now) := by
      by_cases huns : place.want_ns ≠ .Nothing ∧ asrc = 0#u128
      · obtain ⟨hwn_nz, hasrc0⟩ := huns
        obtain ⟨hsent_lt3, hreach_ip⟩ := hpl_cf.2.2.2.2.2.2.1 hwn_nz
        obtain ⟨act, hact_eq⟩ : ∃ act, readSolicit place.want_ns = some act := by
          cases h : place.want_ns <;> simp [h, readSolicit] at hwn_nz ⊢
        obtain ⟨dl1, hdl1, hdl1v, _⟩ := active_at_val (core.num.U64.saturating_add s.now s3.nd.retrans_ms)
        have hdl1_val : dl1.val = activeAt (s.now.val + s.nd.retrans_ms.val) := by
          rw [hdl1v, u64_saturating_add_val, hs3_nd_f.2.2.2.1]; unfold activeAt; simp only [u64_max_nat]; omega
        let sent1 : U8 := core.num.U8.saturating_add place.sent 1#u8
        have hsent1_val : sent1.val = place.sent.val + 1 := by
          have h := UScalar.saturating_add_val_eq place.sent 1#u8
          change sent1.val = min (UScalar.max .U8) (place.sent.val + (1#u8).val) at h
          have hmax : (UScalar.max .U8 : Nat) = 255 := by simp [UScalar.max, U8.max, U8.numBits]
          have h1 : (1#u8).val = 1 := rfl
          omega
        let place1 : nd.Neighbour6 := { place with since := s.now, deadline := dl1, sent := sent1, want_ns := .Nothing }
        obtain ⟨m_ns, hm_ns⟩ := _root_.Link.Calls.exists_missedAt c q_col.nd s.now.val
        have hm_ns_mono : q_col.nd.missedDeadline = true → m_ns = true := by
          intro h; unfold _root_.Link.Calls.missedAt at hm_ns; exact hm_ns.mpr (Or.inl h)
        let q_ns : _root_.Link.Calls.State :=
          { q_col.at s.now.val with nd := { q_col.nd with
              owedNs := q_col.nd.owedNs.erase (ip6Of address, act),
              sent := fun x => if x = ip6Of address then q_col.nd.sent x + 1 else q_col.nd.sent x,
              since := fun x => if x = ip6Of address then s.now.val else q_col.nd.since x,
              missedDeadline := m_ns } }
        have hmem_ns : (ip6Of address, act) ∈ q_col.nd.owedNs := by
          apply hns_perm'.symm.subset
          apply List.mem_filterMap.mpr
          exact ⟨place, hpl_mem, by simp [hpl_addr, haddr_nz, hact_eq]⟩
        have hstep_ns : _root_.Link.Calls.Step c q_col (.nsUnsendable s.now.val (ip6Of address) act) q_ns :=
          ⟨by rw [hqcol_f.1, inv.clock_eq], hqcol_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hmem_ns, hno_ass hasrc0, m_ns, hm_ns, rfl⟩
        have hqcol_at : q_col.at s.now.val = q_col :=
          state_at_self q_col s.now.val (by rw [hqcol_f.1]; exact inv.clock_eq)
        have hns_perm1 : q_ns.nd.owedNs.Perm ((s.nd.cache.val.set at1.val place1).filterMap fun n =>
            if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
          let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
            fun n => if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)
          have hfm0 := filterMap_set_perm f s.nd.cache.val at1.val place (by rw [cache_len_8]; exact hat1_lt8)
          have hfm1 := filterMap_set_perm f s.nd.cache.val at1.val place1 (by rw [cache_len_8]; exact hat1_lt8)
          have hf0 : (f place).toList = [(ip6Of address, act)] := by simp [f, hpl_addr, haddr_nz, hact_eq]
          have hf1 : (f place1).toList = [] := by simp [f, place1, readSolicit]
          dsimp only [q_ns]
          have hper : q_col.nd.owedNs.Perm (((ip6Of address, act)) ::
              ((s.nd.cache.val.take at1.val).filterMap f ++ (s.nd.cache.val.drop (at1.val + 1)).filterMap f)) := by
            refine hns_perm'.trans ?_
            rw [hfm0.1, hf0]; simp only [List.append_assoc, List.singleton_append]
            exact List.perm_middle
          have her := hper.erase (ip6Of address, act)
          rw [List.erase_cons_head] at her
          rw [hfm1.1, hf1, List.append_nil]; exact her
        refine ⟨place1, [.nsUnsendable s.now.val (ip6Of address) act], q_ns, ?_, rfl,
          runs_single_step hstep_ns,
          fun e he => by
            simp at he; subst he
            exact ⟨⟨_, rfl⟩, fun ⟨a, ha⟩ => hno_ass hasrc0 ⟨a, by
              unfold _root_.Link.Calls.NdState.assigned at ha ⊢
              rw [hqcol_f.2.2.2.1]; exact ha⟩⟩,
          ⟨by dsimp only [q_ns]; rw [hqcol_at]; exact hqcol_f.1, hqcol_f.2.1, hqcol_f.2.2.1, hqcol_f.2.2.2.1, hqcol_f.2.2.2.2.1,
            hqcol_f.2.2.2.2.2.1, rfl, hqcol_f.2.2.2.2.2.2.1, hqcol_f.2.2.2.2.2.2.2.1, hqcol_f.2.2.2.2.2.2.2.2.1,
            hqcol_f.2.2.2.2.2.2.2.2.2.1, hqcol_f.2.2.2.2.2.2.2.2.2.2.1, hqcol_f.2.2.2.2.2.2.2.2.2.2.2.1,
            hqcol_f.2.2.2.2.2.2.2.2.2.2.2.2.1, hqcol_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hqcol_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hqcol_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hqcol_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hqcol_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm_ns_mono⟩, ?_, hns_perm1, fun h => absurd hasrc0 h, Or.inr rfl⟩
        · intro α K
          have hd_asrc : decide (asrc = 0#u128) = true := decide_eq_true hasrc0
          have hd_nf : decide (¬ false = true) = true := by decide
          cases hws : place.want_ns with
          | Nothing => exact absurd hws hwn_nz
          | Multicast | Unicast =>
            simp only [Std.bind_ok, uncurry_apply_pair, hasrc, hd_asrc, hd_nf, Bool.true_and, ↓reduceIte]
            rcases hreach_ip with hrc | hrc <;>
              (cases hpe : place.entry; rw [hpe] at hrc; dsimp only at hrc ⊢; subst hrc;
               simp only [lift, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, hdl1]; rfl)
        · intro n hn hnz
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
          have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
          by_cases hja : j = at1.val
          · subst hja; rw [List.getElem_set_self]
            refine ⟨fun _ => by simp [place1, q_ns, hpl_addr], by simp [place1],
              fun _ => by simp [place1, q_ns, hpl_addr, hsent1_val, hpl_cf.2.2.1], by simp [place1, hsent1_val]; omega,
              by simp [place1], by simp [place1], by simp [place1],
              fun h => hpl_cf.2.2.2.2.2.2.2.1 h,
              fun _ => by dsimp only [place1, cacheDeadline]; rcases hreach_ip with hrc | hrc <;> simp [hrc, hdl1_val],
              hpl_cf.2.2.2.2.2.2.2.2.2⟩
          · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
            have hne_a := hother_ne j hj8 hja _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8))
            have hne_ip : ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ ip6Of address :=
              fun e => hne_a (ip6Of_inj e)
            have hms : (s.nd.cache.val.set at1.val place)[j]'(by rw [List.length_set, cache_len_8]; exact hj8) = s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8) :=
              List.getElem_set_ne (Ne.symm hja) _
            have hcf := hfields' _ (hms ▸ List.getElem_mem (by rw [List.length_set, cache_len_8]; exact hj8)) hnz
            simpa [q_ns, hne_ip] using hcf
      · -- No `nsUnsendable`
        refine ⟨place, [], q_col, ?_, rfl, .nil rfl, by simp,
          ⟨hqcol_f.1, hqcol_f.2.1, hqcol_f.2.2.1, hqcol_f.2.2.2.1, hqcol_f.2.2.2.2.1,
            hqcol_f.2.2.2.2.2.1, rfl, hqcol_f.2.2.2.2.2.2.1, hqcol_f.2.2.2.2.2.2.2.1, hqcol_f.2.2.2.2.2.2.2.2.1,
            hqcol_f.2.2.2.2.2.2.2.2.2.1, hqcol_f.2.2.2.2.2.2.2.2.2.2.1, hqcol_f.2.2.2.2.2.2.2.2.2.2.2.1,
            hqcol_f.2.2.2.2.2.2.2.2.2.2.2.2.1, hqcol_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hqcol_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hqcol_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hqcol_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hqcol_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, id⟩, hfields', hns_perm', fun _ => rfl, Or.inl rfl⟩
        intro α K
        have hd_nt : decide (¬ true = true) = false := by decide
        have hd_nf : decide (¬ false = true) = true := by decide
        have hd_nT : decide (¬ True) = false := by decide
        have hd_nF : decide (¬ False) = true := by decide
        cases hws : place.want_ns with
        | Nothing =>
          simp only [Std.bind_ok, uncurry_apply_pair, hasrc, hd_nt, hd_nT, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        | Multicast | Unicast =>
          have hne0 : asrc ≠ 0#u128 := fun h => huns ⟨by simp [hws], h⟩
          have hd_asrc : decide (asrc = 0#u128) = false := decide_eq_false hne0
          simp only [Std.bind_ok, uncurry_apply_pair, hasrc, hd_asrc, hd_nf, hd_nF, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨place1, es_ns, q_ns, hns_exec, hpl1_eq, hruns_ns, hsil_ns, hqns_f, hfields1, hns_perm1, hpl1_asrc, hpl1_since⟩ := hns_branch
    have hpl1_addr : place1.address = address := by rw [hpl1_eq]; exact hpl_addr
    have hpl1_entry : place1.entry = en := by rw [hpl1_eq]; exact hpl_entry
    have hpl1_live : place1.failed = false := by rw [hpl1_eq]; exact hpl_live
    have hpl1_last : place1.ns_spaced_from = place.ns_spaced_from := by rw [hpl1_eq]
    obtain ⟨sl3, hsl3, hsl3v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec s3.nd.cache.to_slice at1 place1 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hat1_lt8))
    let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s3.nd.cache sl3
    have hc_val : c_arr.val = s.nd.cache.val.set at1.val place1 := by
      have hb : sl3.val = s.nd.cache.val.set at1.val place1 := by
        rw [hsl3v, slice_set_val, Array.val_to_slice, hs3_nd_f.2.2.1]
      rw [arrayMutBack_val s3.nd.cache sl3 (by rw [hb, List.length_set, cache_len_8]; rfl), hb]
    let s4_pre : ArrayLink := { s3 with nd := { s3.nd with cache := c_arr } }
    have hsch1 := schedule_spec s4_pre place1.deadline
    let s4 : ArrayLink := { s4_pre with due := if place1.deadline < s4_pre.due then place1.deadline else s4_pre.due }
    have hs4_due : s4.due.val = min s.due.val place1.deadline.val := by
      change (if place1.deadline < s3.due then place1.deadline else s3.due).val = _
      rw [hs3_nd_f.2.2.2.2.2.2.2.2.1]
      by_cases h : place1.deadline < s.due
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; have : place1.deadline.val < s.due.val := h; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; have : s.due.val ≤ place1.deadline.val := Nat.not_lt.mp h; omega
    -- Second `schedule` when `place1.want_ns ≠ Nothing`
    have hsch2 : ∃ s5 : ArrayLink,
        (∀ {α : Type} (K : ArrayLink → Result α),
          (do let b1 ← match place1.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
              let self2 ← if b1 then ok s4 else do let i4 ← discovery.Link.ns_ready_at Mem s4 place.ns_spaced_from; let i5 ← discovery.active_at i4; Link.schedule Mem s4 i5
              K self2) = K s5) ∧
        s5 = { s4 with due := s5.due } ∧
        s5.due.val ≤ s.due.val ∧ s5.due.val ≤ place1.deadline.val ∧
        (place1.want_ns ≠ .Nothing → s5.due.val ≤ activeAt (whenReady place.ns_spaced_from s.nd.retrans_ms.val)) := by
      cases hwn : place1.want_ns with
      | Nothing =>
        exact ⟨s4, fun K => by simp [Std.bind_ok], rfl, by omega, by omega, fun h => absurd rfl h⟩
      | Multicast | Unicast =>
        obtain ⟨r, hr, hrv⟩ := ns_ready_at_spec s4 place.ns_spaced_from
        obtain ⟨ready, hready, hreadyv, _⟩ := active_at_val r
        have hs5_sch := schedule_spec s4 ready
        let s5 : ArrayLink := { s4 with due := if ready < s4.due then ready else s4.due }
        have hs5_due : s5.due.val = min s4.due.val ready.val := by
          change (if ready < s4.due then ready else s4.due).val = _
          by_cases h : ready < s4.due
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; have : ready.val < s4.due.val := h; omega
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; have : s4.due.val ≤ ready.val := Nat.not_lt.mp h; omega
        have hready_act : ready.val = activeAt (whenReady place.ns_spaced_from s.nd.retrans_ms.val) := by
          unfold activeAt; rw [hreadyv, hrv]
          have h2 : s4.nd.retrans_ms = s.nd.retrans_ms := hs3_nd_f.2.2.2.1
          rw [h2]
        refine ⟨s5, fun K => by simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hr, hready, hs5_sch]; rfl, rfl, by omega, by omega, fun _ => by omega⟩
    obtain ⟨s5, hs5_exec, hs5_eq, hs5_due_s, hs5_due_dl, hs5_due_ns⟩ := hsch2
    -- Repair `owed_nd_rel` via `resolve_owed_na_repair_spec`!
    have hs5_nd : s5.nd = { s.nd with
        cache := c_arr, routers := s1.nd.routers, dests := s1.nd.dests,
        generation := s1.nd.generation, ns_unheld := s3.nd.ns_unheld } := by
      rw [hs5_eq]; change { s3.nd with cache := c_arr } = _
      rw [hs3_eq', hs2_eq, hs1_eq]
    have hs5_owed : s5.owed = s2.owed ∧ s5.owed_start = s2.owed_start ∧ s5.owed_len = s2.owed_len ∧
        s5.owed_up = s2.owed_up ∧ s5.owed_up_start = s2.owed_up_start ∧ s5.owed_up_len = s2.owed_up_len ∧
        s5.now = s.now ∧ s5.address = s.address := by
      rw [hs5_eq]; exact ⟨hs3_nd_f.2.2.2.2.2.2.2.2.2.2.1, hs3_nd_f.2.2.2.2.2.2.2.2.2.2.2.1,
        hs3_nd_f.2.2.2.2.2.2.2.2.2.2.2.2.1, hs3_nd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hs3_nd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs3_nd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        hs3_nd_f.2.2.2.2.2.2.2.1, hs3_nd_f.2.2.2.2.2.2.2.2.2.1⟩
    have hqns_cache_addr : q_ns.nd.cache (ip6Of address) = some (readEntry en) := by
      rw [hqns_f.2.2.2.2.2.2.1, hcache_eq']
      have hne_other : ∀ j < 8, j ≠ at1.val → ∀ nb, (s.nd.cache.val.set at1.val place)[j]? = some nb → nb.address ≠ address := by
        intro j hj hne nb hnb; rw [List.getElem?_set_ne (Ne.symm hne)] at hnb; exact hother_ne j hj hne nb hnb
      have hf : (s.nd.cache.val.set at1.val place).find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of address)) = some place := by
        rw [find?_set_key nd.Neighbour6.address s.nd.cache.val at1.val place (by rw [cache_len_8]; exact hat1_lt8)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
          (fun _ j hj hne nb hnb => hpl_addr ▸ hother_ne j (by rw [cache_len_8] at hj; exact hj) hne nb hnb) (ip6Of address)]
        simp [hpl_addr, haddr_nz]
      rw [hf]; simp [hpl_entry, hpl_live]
    have hqns_cache_eq : ∀ a, q_ns.nd.cache a =
        (c_arr.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
      intro a
      rw [hqns_f.2.2.2.2.2.2.1, hcache_eq', hc_val]
      rw [cache_find?_set_other s.nd.cache.val at1.val place (by rw [cache_len_8]; exact hat1_lt8)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
          (fun _ j hj hne nb hnb => hpl_addr ▸ hother_ne j (by rw [cache_len_8] at hj; exact hj) hne nb hnb) a,
        cache_find?_set_other s.nd.cache.val at1.val place1 (by rw [cache_len_8]; exact hat1_lt8)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
          (fun _ j hj hne nb hnb => hpl1_addr ▸ hother_ne j (by rw [cache_len_8] at hj; exact hj) hne nb hnb) a]
      rw [hpl_addr, hpl_entry, hpl1_addr, hpl1_entry, hpl_live, hpl1_live]
    -- Build `NdNaRelExcept address` for `s5` and `q_ns` (and full `NdNaRel` if `en.reach = Incomplete`)
    have hqns_cache_other : ∀ a, a ≠ ip6Of address → q_ns.nd.cache a = none ∨ q_ns.nd.cache a = q.nd.cache a := by
      intro a hne
      rw [hqns_cache_eq a, hc_val, cache_find?_set_other s.nd.cache.val at1.val place1 (by rw [cache_len_8]; exact hat1_lt8)
        (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
        (fun _ j hj hne' nb hnb => hpl1_addr ▸ hother_ne j (by rw [cache_len_8] at hj; exact hj) hne' nb hnb) a]
      rw [hpl1_addr]; simp only [hne, and_false, ↓reduceIte]
      split_ifs with hb
      · exact Or.inl rfl
      · exact Or.inr (inv.cache_eq a).symm
    obtain ⟨dr2, lv2, hp2, hd2, hl2⟩ := hs2_nd
    have hmd_ns : m = true → q_ns.nd.missedDeadline = true := fun h => hqns_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (hqcol_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h)
    have hnd_except : ∃ dropped live, q_ns.nd.owedNa.Perm (dropped ++ live) ∧
        (∀ x ∈ dropped, q_ns.nd.missedDeadline = true ∨
          ((q_ns.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
            (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
              (q_ns.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
            x.received + 1000 < s5.now.val)) ∧
        List.Forall₂ (NdNaRelExcept address c q_ns s5.address)
          (owedNds (ringElems s5.owed.val s5.owed_start.val s5.owed_len.val 8)) live := by
      refine ⟨dr2, lv2, by rw [hqns_f.2.2.2.2.2.2.2.2.2.2.1]; exact hp2,
        fun x hx => Or.inl (hmd_ns (hd2 x hx)), ?_⟩
      rw [hs5_owed.1, hs5_owed.2.1, hs5_owed.2.2.1, hs5_owed.2.2.2.2.2.2.2]
      refine hl2.imp fun out sol hrel => ?_
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrel
      refine ⟨by rw [hqns_f.1]; exact r1, by simpa [hqns_f.2.2.2.1] using r2,
        by simpa [hqns_f.2.2.2.1] using r3, by simpa [hqns_f.2.2.2.1] using r4, ?_,
        by simpa [hqns_f.2.2.2.1, _root_.Link.Calls.NdState.assigned] using r6⟩
      intro hne_dst
      have hne_ip : (_root_.Link.Nd.Host.naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target
          (q_ns.nd.own.any fun o => o.address == sol.target && o.anycast) false true).destination ≠ ip6Of address := by
        rw [hqns_f.2.2.2.1, ← r3]; exact fun e => hne_dst (ip6Of_inj e)
      cases htl : out.target_link with
      | Known =>
        rw [htl] at r5; simp only [hqns_f.2.2.2.1] at r5 ⊢
        split_ifs at r5 ⊢ with hmc
        · exact r5
        · intro en' hen' hne'
          rcases hqns_cache_other _ (by simpa [hqns_f.2.2.2.1] using hne_ip) with hnone | heq_c
          · rw [hnone] at hen'; cases hen'
          · rw [heq_c] at hen'; exact r5 en' hen' hne'
      | Resolve =>
        rw [htl] at r5; simp only [hqns_f.2.2.2.1] at r5 ⊢
        refine ⟨r5.1, ?_⟩
        rcases hqns_cache_other _ (by simpa [hqns_f.2.2.2.1] using hne_ip) with hnone | heq_c
        · rw [hnone]; rfl
        · rw [heq_c]; exact r5.2
    have hnd_inc_full : place1.entry.reach = .Incomplete ∨ s5.owed_len = 0#usize ∨ address = nd.ALL_NODES →
        ∃ dropped live, q_ns.nd.owedNa.Perm (dropped ++ live) ∧
        (∀ x ∈ dropped, q_ns.nd.missedDeadline = true ∨
          ((q_ns.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
            (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
              (q_ns.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
            x.received + 1000 < s5.now.val)) ∧
        List.Forall₂ (NdNaRel c q_ns s5.address)
          (owedNds (ringElems s5.owed.val s5.owed_start.val s5.owed_len.val 8)) live := by
      intro hcase
      obtain ⟨dr, lv, hp, hd, hl⟩ := hnd_except
      refine ⟨dr, lv, hp, hd, ?_⟩
      rcases hcase with hinc | h0 | hall
      · rw [hpl1_entry] at hinc
        refine hl.imp fun out sol hrel => ?_
        by_cases hdeq : out.destination = address
        · obtain ⟨r1, r2, r3, r4, _, r6⟩ := hrel
          refine ⟨r1, r2, r3, r4, ?_, r6⟩
          have hdst_eq : (_root_.Link.Nd.Host.naReply false (macOf s5.address) sol.ip.src sol.ip.dst sol.target
              (q_ns.nd.own.any fun o => o.address == sol.target && o.anycast) false true).destination = ip6Of address := by
            rw [← r3, hdeq]
          have hmc_f := isMulticast_ip6Of_false address haddr_nm
          cases htl : out.target_link with
          | Known =>
            rw [hdst_eq, hmc_f]; simp only [Bool.false_eq_true, ↓reduceIte]
            intro en' hen' hne'; rw [hqns_cache_addr] at hen'; cases hen'
            exact absurd (by simp [readEntry, readReach, hinc]) hne'
          | Resolve =>
            rw [hdst_eq, hmc_f, hqns_cache_addr]; simp [readEntry, readReach, hinc]
        · exact ndNaRelExcept_to_full hrel hdeq
      · have he : ringElems s5.owed.val s5.owed_start.val s5.owed_len.val 8 = [] := by
          have : s5.owed_len.val = 0 := by rw [h0]; rfl
          simp [ringElems, this]
        rw [he] at hl ⊢; simp only [owedNds, List.filterMap_nil] at hl ⊢; cases hl; exact .nil
      · exfalso; apply haddr_nm; rw [hall]; simp [nd.ALL_NODES, fictionet_proto_link.ndp.ALL_NODES]
    obtain ⟨s', hs'_res, hs'_eq, hs'_ost, hs'_olen, hs'_arp, hs'_nd_rel⟩ :=
      resolve_owed_na_repair_spec address place1.entry
        (by rw [hqns_f.1, hs5_owed.2.2.2.2.2.2.1]; exact inv.clock_eq)
        (by rw [hs5_owed.2.1]; exact hs2_ost) (by rw [hs5_owed.2.2.1]; exact hs2_olen.1)
        (by rw [hqns_f.1, hs5_owed.1, hs5_owed.2.1, hs5_owed.2.2.1, hs5_owed.2.2.2.2.2.2.2]; exact hs2_arp)
        hnd_except (fun _ _ => by rw [hpl1_entry]; exact hqns_cache_addr) haddr_nm hnd_inc_full
    -- Stitch the full execution of `apply6`
    have hfin_exec : discovery.Link.finish_apply6 Mem s3 s.now at1 place = ok s' := by
      unfold discovery.Link.finish_apply6
      refine (hns_exec _).trans ?_
      simp only [uncurry_apply_pair]
      have hpl_rec : { place with entry := place1.entry, since := place1.since, deadline := place1.deadline, sent := place1.sent, want_ns := place1.want_ns } = place1 := by
        have hpe : place1.entry = place.entry := by rw [hpl1_eq]
        conv_rhs => rw [hpl1_eq]
        rw [hpe]
      rw [hpl_rec, array_as_mut_eq, Std.bind_ok]
      simp only [uncurry_apply_pair, hsl3, Std.bind_ok]
      change (do
        let self1 ← Link.schedule Mem s4_pre place1.deadline
        let b1 ← match place1.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
        let self2 ← if b1 then ok self1 else do let i4 ← discovery.Link.ns_ready_at Mem self1 place.ns_spaced_from; let i5 ← discovery.active_at i4; Link.schedule Mem self1 i5
        discovery.Link.resolve_owed_na Mem self2 s.now place.address place1.entry) = ok s'
      rw [hsch1, Std.bind_ok]
      refine (hs5_exec _).trans ?_
      rw [hpl_addr, ← hs5_owed.2.2.2.2.2.2.1]; exact hs'_res
    have happly_exec : discovery.Link.apply6 Mem s s.now address (some en) actions confirmed = ok s' := by
      unfold discovery.Link.apply6
      refine (hs12_step _).trans ?_
      dsimp only
      rw [hat0, Std.bind_ok]
      exact hpre_eq.trans hfin_exec
    have hs'_nd : s'.nd = { s.nd with
        cache := c_arr, routers := s1.nd.routers, dests := s1.nd.dests,
        generation := s1.nd.generation, ns_unheld := s3.nd.ns_unheld } := by
      rw [hs'_eq]; exact hs5_nd
    have hs'_keep : s'.medium = s.medium ∧ s'.address = s.address ∧ s'.addresses = s.addresses ∧
        s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧ s'.keep_ms = s.keep_ms ∧
        s'.owed_up = s2.owed_up ∧ s'.owed_up_start = s2.owed_up_start ∧ s'.owed_up_len = s2.owed_up_len ∧
        s'.now = s.now ∧ s'.due = s5.due ∧ s'.unheld_since = s.unheld_since ∧ s'.arp_due = s.arp_due := by
      rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]
      rw [hs3_eq', hs2_eq, hs1_eq]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨s', es_col ++ es_ns, q_ns, happly_exec, ?_, ?_, runs_append hruns_col hruns_ns,
      fun e he => (List.mem_append.mp he).elim
        (fun h1 => let ⟨a, ha⟩ := hsil_col e h1; ⟨ha ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩, Or.inl ⟨a, ha⟩⟩)
        (fun h2 => let ⟨⟨act, ha⟩, hna⟩ := hsil_ns e h2; ⟨ha ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩, Or.inr ⟨⟨act, ha⟩, hna⟩⟩), ?_⟩
    · rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; rw [hs3_eq', hs2_eq, hs1_eq]
    · refine ⟨by rw [hs'_keep.2.2.2.2.2.2.2.2.2.2.1]; exact hs5_due_s, ?_, ?_, ?_, ?_, ?_,
        by have h1 := hs'_olen.2; rw [hs5_owed.2.2.1] at h1; exact Nat.le_trans h1 hs2_olen.2,
        (fun hr hq => by
          obtain ⟨hs1_id, hs2_id⟩ := hs2_no_unr.2 hr hq
          refine ⟨by rw [hs'_nd, hs1_id], by rw [hs'_nd, hs1_id], by rw [hs'_nd, hs1_id],
            by rw [hs'_keep.2.2.2.2.2.2.1, hs2_id], by rw [hs'_keep.2.2.2.2.2.2.2.2.1, hs2_id]⟩),
        fun en' hen' => by
          have hen_eq : en = en' := Option.some.inj hen'
          subst hen_eq
          have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
          refine ⟨at1.val, hat1_lt8, place1, by rw [hcs, hc_val], hpl1_addr, hpl1_entry, hother_ne⟩⟩
      · intro hnu hinc
        have hrc_inc : place1.entry.reach = .Incomplete := by rw [hpl1_entry]; exact hinc en rfl
        have hres_id : discovery.Link.resolve_owed_na Mem s5 s5.now address place1.entry = ok s5 := by
          unfold discovery.Link.resolve_owed_na; simp [hrc_inc, Std.bind_ok]
        rw [hres_id, ok.injEq] at hs'_res; subst hs'_res
        obtain ⟨ho1, ho2, ho3⟩ := hs2_no_unr.1 hnu
        exact ⟨hs5_owed.1.trans ho1, hs5_owed.2.1.trans ho2, hs5_owed.2.2.1.trans ho3⟩
      · intro nb' hnb' _ hne_a
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val] at hnb'
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
        by_cases hja : j = at1.val
        · subst hja; rw [List.getElem_set_self] at hne_a; exact absurd hpl1_addr hne_a
        · rw [List.getElem_set_ne (Ne.symm hja)]; exact List.getElem_mem (by simpa using hj)
      · intro nb' hnb' hna
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val] at hnb'
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
        have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
        by_cases hja : j = at1.val
        · subst hja; rw [List.getElem_set_self]
          refine ⟨en, rfl, hpl1_entry, ?_, ?_⟩
          · rcases hpl1_since with hpeq | hsn
            · rwa [hpeq]
            · exact Or.inr hsn
          · intro hass hsol_nz
            obtain ⟨i_a, hi_a, o_a, ho_a, hst_a⟩ := hass
            have hasrc_nz : asrc ≠ 0#u128 := by
              intro h0
              apply hno_ass h0
              refine ⟨ip6Of o_a.address, ?_⟩
              unfold _root_.Link.Calls.NdState.assigned
              rw [hqcol_f.2.2.2.1, inv.own_eq]
              exact List.any_eq_true.mpr ⟨⟨ip6Of o_a.address, o_a.anycast, .assigned false, none, none⟩,
                List.mem_filterMap.mpr ⟨o_a, List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hi_a]; exact ho_a), by simp [hst_a]⟩,
                by simp⟩
            rw [hpl1_asrc hasrc_nz]
            exact hpl_want hsol_nz
        · rw [List.getElem_set_ne (Ne.symm hja)] at hna
          exact absurd hna (hother_ne j hj8 hja _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)))
      · intro r hr hrz
        rw [hs'_nd] at hr
        exact routers_mem_of_find?_eq inv (routers_len_2 s1.nd) hr_nodup1 address actions hr_eq1 r hr hrz
      · intro _ _
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val]
        refine ⟨place1, ?_, hpl1_addr⟩
        have hms : (s.nd.cache.val.set at1.val place1)[at1.val]'(by rw [List.length_set, cache_len_8]; exact hat1_lt8) = place1 :=
          List.getElem_set_self _
        have hmem := List.getElem_mem (l := s.nd.cache.val.set at1.val place1) (n := at1.val)
          (by rw [List.length_set, cache_len_8]; exact hat1_lt8)
        rw [hms] at hmem; exact hmem
    · have hact_lt1 : activeCount s'.nd.cache.val < 8 := by
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val]
        have h1 := activeCount_set s.nd.cache.val at1.val place (by rw [cache_len_8]; exact hat1_lt8)
        have h2 := activeCount_set s.nd.cache.val at1.val place1 (by rw [cache_len_8]; exact hat1_lt8)
        dsimp only at h1 h2; simp only [hpl_addr, hpl_entry, hpl_live] at h1
        simp only [hpl1_addr, hpl1_entry, hpl1_live] at h2
        omega
      have hcnodup1 : ∀ i j, i < 8 → j < 8 → i ≠ j → ∀ n1 n2,
          s'.nd.cache.val[i]? = some n1 → s'.nd.cache.val[j]? = some n2 →
          n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address := by
        intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val] at hn1 hn2
        by_cases hi1 : i = at1.val
        · subst hi1; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hat1_lt8)] at hn1; cases hn1
          rw [List.getElem?_set_ne hij] at hn2
          exact Ne.symm (hpl1_addr ▸ hother_ne j hj (Ne.symm hij) n2 hn2)
        · rw [List.getElem?_set_ne (Ne.symm hi1)] at hn1
          by_cases hj1 : j = at1.val
          · subst hj1; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hat1_lt8)] at hn2; cases hn2
            exact hpl1_addr ▸ hother_ne i hi hi1 n1 hn1
          · rw [List.getElem?_set_ne (Ne.symm hj1)] at hn2
            exact inv.cache_nodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
      have hdue' : dueBound s' := by
        obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
        refine ⟨by rw [hs'_nd, hs'_keep.2.2.2.2.2.2.2.2.2.2.1]; exact Nat.le_trans hs5_due_s d1,
          fun i hi o ho ht => by rw [hs'_nd] at hi ho; rw [hs'_keep.2.2.2.2.2.2.2.2.2.2.1]; exact Nat.le_trans hs5_due_s (d2 i hi o ho ht),
          fun n hn hnz => ?_,
          fun r hr hnz => by rw [hs'_nd] at hr; rw [hs'_keep.2.2.2.2.2.2.2.2.2.2.1]; exact Nat.le_trans hs5_due_s (hr_due1 r hr hnz)⟩
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        have hrt : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_nd]
        rw [hcs, hc_val] at hn
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
        by_cases hja : j = at1.val
        · subst hja; rw [List.getElem_set_self]
          rw [hs'_keep.2.2.2.2.2.2.2.2.2.2.1, hrt, hpl1_last]
          exact ⟨hs5_due_dl, hs5_due_ns⟩
        · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
          obtain ⟨ha, hb⟩ := d3 _ (List.getElem_mem (by simpa using hj)) hnz
          rw [hs'_keep.2.2.2.2.2.2.2.2.2.2.1, hrt]
          exact ⟨Nat.le_trans hs5_due_s ha, fun hwn => Nat.le_trans hs5_due_s (hb hwn)⟩
      have hinv_m := inv.with_missedDeadline q_ns.nd.missedDeadline (fun h => hmd_ns (by unfold _root_.Link.Calls.missedAt at hm; exact hm.mpr (Or.inl h)))
      have hq_f4 : q_ns.failed4 = q.failed4 :=
        (runs_preserve_failed4 hruns_ns (fun e he _ _ hs => by
          obtain ⟨⟨act, rfl⟩, -⟩ := hsil_ns e he; exact step_nsUnsendable_failed4 hs)).trans
        ((runs_preserve_failed4 hruns_col (fun e he _ _ hs => by
          obtain ⟨a, rfl⟩ := hsil_col e he; exact step_collect_failed4 hs)).trans rfl)
      have harpf := arp_fields_congr (q' := q_ns) inv
        (by rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; rw [hs3_eq', hs2_eq, hs1_eq])
        hs'_keep.2.2.2.2.1 hs'_keep.2.2.2.2.2.2.2.2.2.1 hs'_keep.2.2.2.2.2.1 hq_f4 hqns_f.1
      exact
        { hinv_m with
          medium := hs'_keep.1.trans inv.medium
          station_hw := by rw [hs'_keep.2.1]; exact inv.station_hw
          station_mac := by rw [hs'_keep.2.1]; exact inv.station_mac
          station_timeout := by rw [hs'_keep.2.2.2.2.2.1]; exact inv.station_timeout
          station_broadcasts := by rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; rw [hs3_eq', hs2_eq, hs1_eq]; exact inv.station_broadcasts
          nb_arp_unresolved_wanted := by rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; rw [hs3_eq', hs2_eq, hs1_eq]; exact inv.nb_arp_unresolved_wanted
          nb_arp_attempts := harpf.2.2.1
          nb_arp_waiting := harpf.2.2.2.1
          nb_arp_cooldown := harpf.2.2.2.2
          keep_ms_eq := by rw [hs'_keep.2.2.2.2.2.1]; exact inv.keep_ms_eq
          transmits_eq := by rw [hs'_nd]; exact inv.transmits_eq
          dad_one := by rw [hs'_nd]; exact inv.dad_one
          loopback_s := by rw [hs'_nd]; exact inv.loopback_s
          clock_eq := by rw [hqns_f.1, hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.clock_eq
          addrs4_len := by rw [hs'_keep.2.2.2.1]; exact inv.addrs4_len
          addrs4_nodup := by rw [hs'_keep.2.2.1, hs'_keep.2.2.2.1]; exact inv.addrs4_nodup
          addrs4_eq := by rw [hqns_f.2.1, hs'_keep.2.2.1, hs'_keep.2.2.2.1]; exact inv.addrs4_eq
          nb_nodup := by rw [hs'_keep.2.2.2.2.1]; exact inv.nb_nodup
          nb_resolved_in_table := by rw [hqns_f.1, hs'_keep.2.2.2.2.1, hs'_keep.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_resolved_in_table
          table_in_nb := by rw [hqns_f.1, hs'_keep.2.2.2.2.1, hs'_keep.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_in_nb
          table_pro := by rw [hqns_f.1, hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.table_pro
          table_nodup := by rw [hqns_f.1]; exact inv.table_nodup
          asked_bound := by rw [hqns_f.1, hs'_keep.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.asked_bound
          asked_spacing := by rw [hqns_f.1]; exact inv.asked_spacing
          nb_asked_le := by rw [hs'_keep.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_asked_le
          unheld_le := by rw [hqns_f.1, hs'_keep.2.2.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.unheld_le
          arp_due_bound := by rw [hs'_keep.2.2.2.1, hs'_keep.2.2.2.2.1, hs'_keep.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2]; exact inv.arp_due_bound
          nb_want_unicast := by rw [hs'_keep.2.2.2.2.1]; exact inv.nb_want_unicast
          owed_start_lt := hs'_ost
          owed_len_le := hs'_olen.1
          owed_arp_rel := hs'_arp
          owed_nd_rel := hs'_nd_rel
          owed_up_start_lt := by rw [hs'_keep.2.2.2.2.2.2.2.1]; exact hs2_ust
          owed_up_len_le := by rw [hs'_keep.2.2.2.2.2.2.2.2.1]; exact hs2_ulen
          owed_up_eq := by rw [hqns_f.2.2.2.2.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.1]; exact hs2_upeq
          ipv6_enabled := hqns_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          own_len_le := by rw [hs'_nd]; exact inv.own_len_le
          own_nonzero := by rw [hs'_nd]; exact inv.own_nonzero
          own_nodup := by rw [hs'_nd]; exact inv.own_nodup
          own_eq := by rw [hqns_f.2.2.2.1, hs'_nd]; exact inv.own_eq
          dups_mem := by rw [hqns_f.2.2.1, hs'_nd]; exact inv.dups_mem
          dups_false := by rw [hqns_f.2.2.1]; exact inv.dups_false
          own_dad_inv := by rw [hqns_f.2.2.2.2.1, hqns_f.2.2.2.2.2.1, hs'_nd, hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.own_dad_inv
          own_refused_inv := by
            have hdr : q_ns.nd.dadRefused = q.nd.dadRefused :=
              (runs_preserve_dadRefused hruns_ns (fun e he _ _ hs => by
                obtain ⟨⟨act, rfl⟩, -⟩ := hsil_ns e he; exact step_nsUnsendable_dadRefused hs)).trans
              ((runs_preserve_dadRefused hruns_col (fun e he _ _ hs => by
                obtain ⟨a, rfl⟩ := hsil_col e he; exact step_collect_dadRefused hs)).trans rfl)
            rw [hdr, hqns_f.2.2.2.2.1]; (try rw [hs'_nd]); (try rw [hs'_keep.2.2.2.2.2.2.2.2.2.1])
            exact inv.own_refused_inv
          active_count_lt := hact_lt1
          cache_nodup := hcnodup1
          cache_failed := by
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            rw [hcs, hc_val]
            refine cacheFailed_set _ _ _ inv.cache_failed (fun _ hf => ?_)
            rw [hpl1_live] at hf; cases hf
          nd_cooldown := by
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            have hclock : s'.now = s.now := hs'_keep.2.2.2.2.2.2.2.2.2.1
            rw [hcs, hc_val, hclock]
            have hmodel : q_ns.nd.failedUntil = q_base.nd.failedUntil :=
              (runs_preserve_field (fun state => state.nd.failedUntil) hruns_ns (fun e he _ _ hs => by
                obtain ⟨⟨act, rfl⟩, -⟩ := hsil_ns e he
                obtain ⟨-, -, -, -, m', -, rfl⟩ := hs
                rfl)).trans
              (runs_preserve_field (fun state => state.nd.failedUntil) hruns_col (fun e he _ _ hs => by
                obtain ⟨a, rfl⟩ := hsil_col e he
                obtain ⟨-, en', m', -, -, -, rfl⟩ := hs
                rfl))
            obtain ⟨old, hold, hvictim⟩ := hprevious
            cases hobs : observed
            · refine inv.nd_cooldown.writeWithoutFailure hold ?_ (by simp [hpl1_live]) ?_
              · intro valid failed
                by_cases same : old.address = address
                · exact hquiet hobs old (List.mem_of_getElem? hold) same failed
                · rw [hvictim valid same] at failed
                  cases failed
              · rw [hmodel]
                funext a
                simp [q_base, apply6QBase, hobs, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
            · refine NdCooldownInv.update (key := address) (expiry := none) inv.nd_cooldown hold
                ?_ ?_ (by simp [hpl1_live]) ?_ (by simp [hpl1_live])
              · intro i row hrow same
                obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hrow
                by_contra distinct
                exact hother_ne i (by simpa [cache_len_8] using hi) distinct row hrow same
              · intro valid distinct failed
                rw [hvictim valid distinct] at failed
                cases failed
              · intro a
                rw [hmodel]
                simpa [q_base, hobs] using apply6QBase_failedUntil s q address (some en) actions confirmed m observed a
          cache_nonmcast := by
            intro n hn hnz
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            rw [hcs, hc_val] at hn
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
            by_cases hja : j = at1.val
            · subst hja; rw [List.getElem_set_self, hpl1_addr]; exact haddr_nm
            · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
              exact inv.cache_nonmcast _ (List.getElem_mem (by simpa using hj)) hnz
          cache_eq := by intro a; rw [hs'_nd]; exact hqns_cache_eq a
          cache_fields := by
            intro n hn hnz
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            rw [hcs, hc_val] at hn
            rw [hs'_keep.2.2.2.2.2.2.2.2.2.1]
            have hdl : cacheDeadline s'.nd n = cacheDeadline s.nd n := by unfold cacheDeadline; rw [hs'_nd]
            rw [hdl]; exact hfields1 n hn hnz
          owedNs_perm := by rw [hs'_nd]; dsimp only; rw [hc_val]; exact hns_perm1
          nsTimes_bound := by
            intro a t ht
            rw [hqns_f.2.2.2.2.2.2.2.2.2.2.2.2.1] at ht
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            have hnu : s'.nd.ns_unheld = s3.nd.ns_unheld := by rw [hs'_nd]
            rcases hns_t a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
              by_cases hja : j = at1.val
              · subst hja; rw [List.getElem_set_self] at hnbz hnba hnl
                left; refine ⟨place1, ?_, hpl1_addr ▸ haddr_nz, by rw [hpl1_addr, ← hpl_addr]; exact hnba, l, hpl1_last ▸ hnl, htl⟩
                rw [hcs, hc_val]
                have hms : (s.nd.cache.val.set at1.val place1)[at1.val]'(by rw [List.length_set, cache_len_8]; exact hat1_lt8) = place1 :=
                  List.getElem_set_self _
                have hmem : (s.nd.cache.val.set at1.val place1)[at1.val]'(by rw [List.length_set, cache_len_8]; exact hat1_lt8) ∈ s.nd.cache.val.set at1.val place1 :=
                  List.getElem_mem _
                rw [hms] at hmem; exact hmem
              · rw [List.getElem_set_ne (Ne.symm hja)] at hnbz hnba hnl
                left; refine ⟨s.nd.cache.val[j]'(by simpa using hj), ?_, hnbz, hnba, l, hnl, htl⟩
                rw [hcs, hc_val]
                have hms : (s.nd.cache.val.set at1.val place1)[j]'(by simpa using hj) = s.nd.cache.val[j]'(by simpa using hj) :=
                  List.getElem_set_ne (Ne.symm hja) _
                exact hms ▸ List.getElem_mem (by simpa using hj)
            · refine Or.inr ⟨fun n hn hnz => ?_, u, hnu.trans hu, htu⟩
              rw [hcs, hc_val] at hn
              rcases mem_set_swap (y := place) hn with rfl | hn'
              · rw [hpl1_addr, ← hpl_addr]; exact hnc place hpl_mem (hpl_addr ▸ haddr_nz)
              · exact hnc n hn' hnz
          ns_unheld_le := by intro u hu; rw [hs'_nd] at hu; rw [hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact hnu_b u hu
          cache_spaced_le_since := by
            intro n hn hnz l hl
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            rw [hcs, hc_val] at hn
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
            by_cases hja : j = at1.val
            · subst hja; rw [List.getElem_set_self, hpl1_last] at hl; rw [List.getElem_set_self]
              have h1 := hpl_spaced l hl
              rcases hpl1_since with hpeq | hsn
              · rw [hpeq]; exact h1
              · rw [hsn]; exact Nat.le_trans h1 hpl_cf.2.1
            · rw [List.getElem_set_ne (Ne.symm hja)] at hnz hl ⊢
              exact inv.cache_spaced_le_since _ (List.getElem_mem (by simpa using hj)) hnz l hl
          retransChangedAt_le := by rw [hqns_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.retransChangedAt_le
          routers_nodup := by rw [hs'_nd]; exact hr_nodup1
          routers_eq := by intro a; rw [hs'_nd, hqns_f.2.2.2.2.2.2.2.1]; exact hr_eq1 a
          routers_fields := by rw [hs'_nd, hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact hr_f1
          dests_nodup := by rw [hs'_nd]; exact hd_nodup1
          dests_nonmcast := by rw [hs'_nd]; exact hd_nm1
          dest_next_lt := by rw [hs'_nd]; exact inv.dest_next_lt
          dests_eq := by intro a; rw [hs'_nd, hqns_f.2.2.2.2.2.2.2.2.1]; exact hd_eq1 a
          vars_eq := by rw [hqns_f.2.2.2.2.2.2.2.2.2.1, hs'_nd]; exact inv.vars_eq
          mtu_bounds := by rw [hs'_nd]; exact inv.mtu_bounds
          retrans_bounds := by rw [hs'_nd]; exact inv.retrans_bounds
          reachable_bounds := by rw [hs'_nd]; exact inv.reachable_bounds
          enabled_eq := by rw [hqns_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs'_nd]; exact inv.enabled_eq
          enabled_inv := by rw [hs'_nd, hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.enabled_inv
          rs_len := by rw [hqns_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hqns_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs'_nd, hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_len
          rs_last := by rw [hqns_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs'_nd, hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_last
          rs_solicit_at := by rw [hqns_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hqns_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs'_nd]; exact inv.rs_solicit_at
          due_bound := hdue' }

/-- A queued advertisement keeps its relation when the model's ARP side and own
addresses stay and each cache entry either stays or is deleted. -/
theorem ndNaRel_congr {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {mac : Std.Array U8 6#usize} {out : ndwire.NdOut} {sol : _root_.Link.Calls.Solicited}
    (h : NdNaRel c q mac out sol) (harp : q'.arp = q.arp) (hown : q'.nd.own = q.nd.own)
    (hcache : ∀ a, q'.nd.cache a = none ∨ q'.nd.cache a = q.nd.cache a) :
    NdNaRel c q' mac out sol := by
  have hassign : q'.nd.assigned sol.target = q.nd.assigned sol.target := by
    unfold _root_.Link.Calls.NdState.assigned; rw [hown]
  unfold NdNaRel at h ⊢
  rw [harp, hown, hassign]
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := h
  refine ⟨r1, r2, r3, r4, ?_, r6⟩
  cases htl : out.target_link with
  | Known =>
    rw [htl] at r5
    dsimp only at r5 ⊢
    split_ifs at r5 ⊢ with hmc
    · exact r5
    · intro en hen hne
      rcases hcache _ with h0 | h1
      · rw [h0] at hen; cases hen
      · rw [h1] at hen; exact r5 en hen hne
  | Resolve =>
    rw [htl] at r5
    refine ⟨r5.1, ?_⟩
    rcases hcache _ with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; exact r5.2

/-- `fail_resolution6` with the upward queue full changes nothing: the
notice cannot be queued, so the row stays as it was and its timer runs out
again on the next sweep. -/
theorem fail_resolution6_full (s : ArrayLink) (now : U64) (address : U128)
    (hfull : ¬ s.owed_up_len.val < 16) :
    discovery.Link.fail_resolution6 Mem s now address = ok s := by
  unfold discovery.Link.fail_resolution6 fictionet_layer_link.Link.owe_up
  have h16 : (OWED_UP : Usize).val = 16 := by simp [OWED_UP]
  have hnlt : ¬ s.owed_up_len < OWED_UP := by
    intro h; apply hfull; have : s.owed_up_len.val < OWED_UP.val := h; omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnlt)]
  simp

/-- `fail_resolution6` with room in the upward queue: it queues the
unreachable notice, drops the advertisements waiting on the neighbour, marks
the neighbour's row failed with the cooldown deadline (`UNREACHABLE_MS`
from `now`) and schedules that deadline. -/
theorem fail_resolution6_room (s : ArrayLink) (now : U64) (address : U128)
    (hst : s.owed_up_start.val < 16) (hroom : s.owed_up_len.val < 16)
    (hos : s.owed_start.val < 8) (hol : s.owed_len.val ≤ 8)
    (place : Usize) (hpl : place.val < 8) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n) (haddr : n.address = address) (hnz : address ≠ 0#u128)
    (hfirst : ∀ j < place.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address) :
    ∃ s' dl,
      discovery.Link.fail_resolution6 Mem s now address = ok s' ∧
      dl.val = min (min U64.max (now.val + UNREACHABLE_MS.val)) (U64.max - 1) ∧ dl.val < U64.max ∧
      s' = { s with
        nd := { s.nd with cache := s'.nd.cache }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
        due := s'.due } ∧
      s'.nd.cache.val = s.nd.cache.val.set place.val { n with deadline := dl, failed := true } ∧
      s'.due = (if dl < s.due then dl else s.due) ∧
      s'.owed_up_len.val = s.owed_up_len.val + 1 ∧
      ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 16 =
        ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 16 ++ [OwedUp.Unreachable address] ∧
      s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
      ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
        (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).filter (fun
          | .Arp _ => true
          | .Nd out => !((out.destination == address) && (out.destination != nd.ALL_NODES))) := by
  unfold discovery.Link.fail_resolution6
  obtain ⟨s1, hs1, hs1_st, hs1_len, hs1_eq, hs1_ring⟩ := owe_up_spec s (OwedUp.Unreachable address) hst hroom
  simp only [hs1, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
  have hs1_owed : s1.owed = s.owed ∧ s1.owed_start = s.owed_start ∧ s1.owed_len = s.owed_len ∧ s1.nd = s.nd := by
    rw [hs1_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨s2, hs2, hs2_eq, hs2_st, hs2_len, hs2_ring⟩ :=
    drop_owed_na_to_spec s1 address (by rw [hs1_owed.2.1]; exact hos) (by rw [hs1_owed.2.2.1]; exact hol)
  rw [hs2, Std.bind_ok]
  have hnd2 : s2.nd = s.nd := by rw [hs2_eq]; exact hs1_owed.2.2.2
  obtain ⟨idx, hidx, hle, -, hlt, hne⟩ := place_spec s2.nd address
  have hidx_v : idx.val = place.val := by
    rw [hnd2] at hlt hne
    by_contra hneq
    rcases Nat.lt_or_gt_of_ne hneq with h | h
    · obtain ⟨_, nb, hnb, hnba⟩ := hlt (by omega)
      exact hfirst idx.val h nb hnb hnba
    · exact hne hnz place.val h n hn haddr
  have hidx_lt : idx < 8#usize := by
    have : idx.val < 8 := by omega
    exact this
  rw [hidx, Std.bind_ok, cache_len_eq, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hidx_lt)]
  obtain ⟨dl, hdl, hdlv, hdl_lt⟩ := active_at_val (core.num.U64.saturating_add now UNREACHABLE_MS)
  simp only [lift, Std.bind_ok, hdl, mem_cache_mut, array_as_mut_eq, uncurry_apply_pair]
  have hidx_len : idx.val < s2.nd.cache.val.length := by rw [cache_len_8]; omega
  obtain ⟨⟨n1, back⟩, hmut, hn1v, hback⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s2.nd.cache.to_slice idx (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
  have hn1 : n1 = n := by
    simp only [Array.val_to_slice] at hn1v
    have hget2 : s2.nd.cache.val[idx.val]? = some n := by rw [hnd2, hidx_v]; exact hn
    have h := List.getElem?_eq_getElem hidx_len
    rw [hget2] at h
    rw [hn1v]; exact (Option.some.inj h).symm
  simp only [hmut, Std.bind_ok, uncurry_apply_pair, schedule_spec]
  subst hn1
  let t : Std.Array nd.Neighbour6 8#usize := arrayMutBack s2.nd.cache (back { n1 with deadline := dl, failed := true })
  have ht_val : t.val = s.nd.cache.val.set place.val { n1 with deadline := dl, failed := true } := by
    have hb : (back { n1 with deadline := dl, failed := true }).val =
        s2.nd.cache.val.set idx.val { n1 with deadline := dl, failed := true } := by
      rw [hback, slice_set_val, Array.val_to_slice]
    rw [arrayMutBack_val s2.nd.cache _ (by rw [hb, List.length_set, cache_len_8]; rfl), hb, hnd2, hidx_v]
  have hs2_f : s2.owed_up = s1.owed_up ∧ s2.owed_up_start = s1.owed_up_start ∧ s2.owed_up_len = s1.owed_up_len ∧
      s2.now = s.now ∧ s2.due = s.due := by
    rw [hs2_eq, hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨_, dl, rfl, ?_, hdl_lt, ?_, ht_val, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdlv, u64_saturating_add_val]
  · rw [hs2_eq, hs1_eq]
  · simp only [hs2_f.2.2.2.2]
  · simp only [hs2_f.2.2.1, hs1_len]
  · simp only [hs2_f.1, hs2_f.2.1, hs2_f.2.2.1]; exact hs1_ring
  · exact hs2_st
  · rw [← hs1_owed.2.2.1]; exact hs2_len
  · rw [hs2_ring, hs1_owed.1, hs1_owed.2.1, hs1_owed.2.2.1]

/-- `apply6` for an exhausted INCOMPLETE entry (RFC 4861 section 7.3.3: address
resolution failed). With room in the upward queue the link queues the
unreachable notice, drops the advertisements waiting on the neighbour and
keeps the row hidden while its cooldown runs; the model deletes the entry,
which the hidden row stands for. With the queue full nothing changes. -/
theorem apply6_unreach_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (place : Usize) (hpl : place.val < 8) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hlive : n.failed = false) (hrc : n.entry.reach = .Incomplete) (hwn : n.want_ns = .Nothing)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m) :
    let acts : nd.Actions := { routers := .Keep, solicit := .Nothing, queued := .Unreachable }
    ∃ s', discovery.Link.apply6 Mem s s.now n.address none acts discovery.Confirmed.No = ok s' ∧
      s' = { s with
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
        due := s'.due } ∧
      s'.due.val ≤ s.due.val ∧
      ((s.owed_up_len.val < 16 ∧
          StateInv c s' (apply6FailureQBase s q n.address m)) ∨
        (¬ s.owed_up_len.val < 16 ∧ s' = s)) := by
  intro acts
  have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn
  have hn_cf := inv.cache_fields n hn_mem hnz
  have hn_nm := inv.cache_nonmcast n hn_mem hnz
  have hfirst : ∀ j < place.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ n.address := by
    intro j hj nb hnb heq
    exact inv.cache_nodup j place.val (by omega) hpl (by omega) _ _ hnb hn (heq ▸ hnz) hnz heq
  have hother : ∀ j < 8, j ≠ place.val → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ n.address := by
    intro j hj hne nb hnb heq
    exact inv.cache_nodup j place.val hj hpl hne _ _ hnb hn (heq ▸ hnz) hnz heq
  have hexec_of : ∀ s', discovery.Link.fail_resolution6 Mem s s.now n.address = ok s' →
      discovery.Link.apply6 Mem s s.now n.address none acts discovery.Confirmed.No = ok s' := by
    intro s' h
    unfold discovery.Link.apply6
    simp only [acts, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact h
  by_cases hroom : s.owed_up_len.val < 16
  swap
  · exact ⟨s, hexec_of s (fail_resolution6_full s s.now n.address hroom), rfl, le_refl _, Or.inr ⟨hroom, rfl⟩⟩
  obtain ⟨s', dl, hfr, hdl, hdl_lt, hs'_eq, hcache', hdue', hulen', hupring', hos', hol', hring'⟩ :=
    fail_resolution6_room s s.now n.address inv.owed_up_start_lt hroom inv.owed_start_lt inv.owed_len_le
      place hpl n hn rfl hnz hfirst
  have hdue_le : s'.due.val ≤ s.due.val := by
    rw [hdue']; split_ifs with h
    · have : dl.val < s.due.val := h; omega
    · exact le_refl _
  refine ⟨s', hexec_of s' hfr, by rw [hs'_eq], hdue_le, Or.inl ⟨hroom, ?_⟩⟩
  -- The model after the failure.
  let q_base := apply6FailureQBase s q n.address m
  let x : nd.Neighbour6 := { n with deadline := dl, failed := true }
  have hq_n : q.nd.cache (ip6Of n.address) = some (readEntry n.entry) := by
    rw [cache_of_mem inv hn_mem hnz, hlive]; rfl
  have hu_t : (readActions { routers := .Keep, solicit := .Nothing, queued := .Unreachable }).contains
      .addressUnreachable = true := by rw [readActions_contains_unreach]; rfl
  have hsol_nil : ((readActions { routers := .Keep, solicit := .Nothing, queued := .Unreachable }).filter
      fun x => x == .multicastNs || x == .unicastNs) = [] := by rw [readActions_filter_solicit]; rfl
  have haddr_ne_all : n.address ≠ nd.ALL_NODES := by
    intro heq; apply hn_nm; rw [heq]; simp [nd.ALL_NODES, fictionet_proto_link.ndp.ALL_NODES]
  have hqb_cache : ∀ a, q_base.nd.cache a = if a = ip6Of n.address then none else q.nd.cache a := by
    intro a; simp [q_base, apply6FailureQBase, apply6QBase, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  have hqb_since : ∀ a, a ≠ ip6Of n.address → q_base.nd.since a = q.nd.since a := by
    intro a ha; simp [q_base, apply6FailureQBase, apply6QBase, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, ha]
  have hqb_sent : ∀ a, a ≠ ip6Of n.address → q_base.nd.sent a = q.nd.sent a := by
    intro a ha; simp [q_base, apply6FailureQBase, apply6QBase, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, ha]
  have huniq : ∀ nb ∈ s.nd.cache.val, nb.address = n.address → nb = n := by
    intro nb hnb ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
    by_cases hjp : j = place.val
    · subst hjp
      have h := List.getElem?_eq_getElem hj; rw [hn] at h; exact Option.some.inj h.symm
    · exact absurd ha (hother j hj8 hjp _ (List.getElem?_eq_getElem hj))
  have hq_not_ns : ∀ p ∈ q.nd.owedNs, p.1 ≠ ip6Of n.address := by
    intro p hp heq
    obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp (inv.owedNs_perm.mem_iff.mp hp)
    by_cases hz : (nb.address == 0#u128) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hfp; cases hfp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hfp
      cases hwn' : nb.want_ns <;> simp only [readSolicit, hwn', Option.map_none, Option.map_some] at hfp
      · cases hfp
      all_goals
        cases hfp
        have ha : nb.address = n.address := ip6Of_inj heq
        rw [huniq nb hnb ha, hwn] at hwn'; cases hwn'
  have hqb_ns : q_base.nd.owedNs = q.nd.owedNs := by
    simp only [q_base, apply6FailureQBase, apply6QBase, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
      hsol_nil, List.map_nil, List.append_nil]
    rw [List.filter_eq_self]
    intro p hp; simp [hq_not_ns p hp]
  -- The owed rings.
  obtain ⟨dropped0, live0, hperm0, hdrop0, hlive0⟩ := inv.owed_nd_rel
  have hdrop0_m : ∀ x ∈ dropped0, m = true :=
    fun x hx => missedAt_of_dropped_mem inv hm hperm0 hdrop0 hx
  have harps' : owedArps (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
      owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
    rw [hring', owedArps_filter_nd_only]
  have hnds' : owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)).filter
        (fun out => !(decide (out.destination = n.address) && decide (out.destination ≠ nd.ALL_NODES))) := by
    rw [hring', owedNds_filter_nd_only]
    congr 1; funext out
    by_cases h1 : out.destination = n.address
    · rw [h1]; simp [haddr_ne_all]
    · simp [h1]
  let p_sol : _root_.Link.Calls.Solicited → Bool :=
    fun sol => !(sol.ip.src == ip6Of n.address && !_root_.Link.Nd.isUnspecified sol.ip.src)
  have hlive' : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) (live0.filter p_sol) := by
    rw [hnds']
    refine list_forall2_filter hlive0 fun out sol hrel => ?_
    dsimp only [p_sol]
    by_cases hdst : out.destination = n.address
    · have hne : out.destination ≠ nd.ALL_NODES := hdst ▸ haddr_ne_all
      obtain ⟨hnu, hsrc⟩ := ndNaRel_non_allNodes_src hrel hne
      rw [hdst] at hsrc
      simp only [hdst, decide_true, haddr_ne_all, ne_eq, not_false_eq_true, Bool.and_self,
        Bool.not_true, ← hsrc, beq_self_eq_true]
      rw [hsrc, hnu]; rfl
    · simp only [hdst, decide_false, Bool.false_and, Bool.not_false]
      symm; rw [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases hu : _root_.Link.Nd.isUnspecified sol.ip.src = true
      · exact Or.inr (by simp [hu])
      · left; intro heq
        have h3 := hrel.2.2.1
        dsimp only [_root_.Link.Nd.Host.naReply] at h3
        have hnu : ¬ sol.ip.src = _root_.Link.Nd.unspecified := by
          intro h; apply hu; rw [h]; decide
        simp only [hnu, ↓reduceIte] at h3
        exact hdst (ip6Of_inj (h3.trans heq))
  have hperm' : q_base.nd.owedNa.Perm (dropped0.filter p_sol ++ live0.filter p_sol) := by
    have hna : q_base.nd.owedNa = q.nd.owedNa.filter p_sol := by
      simp only [q_base, apply6FailureQBase, apply6QBase, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
        hu_t, ↓reduceIte, p_sol]
    rw [hna, ← List.filter_append]
    exact List.Perm.filter p_sol hperm0
  have hup_eq : q_base.nd.owedUp =
      (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 16).map readOwedUp := by
    have hst' : s'.owed_up_start = s.owed_up_start := by rw [hs'_eq]
    rw [hupring', List.map_append, ← inv.owed_up_eq]
    have hlen : q.nd.owedUp.length = s.owed_up_len.val := by
      rw [inv.owed_up_eq]; simp [ringElems]
    simp only [q_base, apply6FailureQBase, apply6QBase, acts, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
      hu_t, ↓reduceIte, _root_.Link.Calls.pushOwedUp, readOwedUp, ip6Of_toList, List.map_cons, List.map_nil]
    simp [hlen] <;> omega
  -- The new cache.
  have hx_addr : x.address = n.address := rfl
  have hcache_nodup' : ∀ i j, i < 8 → j < 8 → i ≠ j → ∀ n1 n2,
      s'.nd.cache.val[i]? = some n1 → s'.nd.cache.val[j]? = some n2 →
      n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address := by
    intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
    rw [hcache'] at hn1 hn2
    by_cases hi0 : i = place.val
    · subst hi0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl)] at hn1; cases hn1
      rw [List.getElem?_set_ne hij] at hn2
      exact Ne.symm (hother j hj (Ne.symm hij) n2 hn2)
    · rw [List.getElem?_set_ne (Ne.symm hi0)] at hn1
      by_cases hj0 : j = place.val
      · subst hj0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl)] at hn2; cases hn2
        exact hother i hi hi0 n1 hn1
      · rw [List.getElem?_set_ne (Ne.symm hj0)] at hn2
        exact inv.cache_nodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
  have hn_el : s.nd.cache.val[place.val]'(by rw [cache_len_8]; exact hpl) = n := by
    have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl : place.val < s.nd.cache.val.length)
    rw [hn] at h; exact Option.some.inj h.symm
  have hact' : activeCount s'.nd.cache.val < 8 := by
    rw [hcache']
    have h := activeCount_set s.nd.cache.val place.val x (by rw [cache_len_8]; exact hpl)
    have hinv_a := inv.active_count_lt
    dsimp only at h
    simp only [x, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero] at h ⊢
    split_ifs at h <;> omega
  have hcache_eq' : ∀ a, q_base.nd.cache a =
      (s'.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind
        (fun n => if n.failed then none else some (readEntry n.entry)) := by
    intro a
    rw [hcache', cache_find?_set_other s.nd.cache.val place.val x (by rw [cache_len_8]; exact hpl)
      (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi)
        (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
      (fun _ j hj hne nb hnb => hother j (by rw [cache_len_8] at hj; exact hj) hne nb hnb) a, hn_el, hqb_cache]
    by_cases ha : a = ip6Of n.address
    · simp [ha, x, hnz]
    · have ha' : ¬ (a = ip6Of x.address) := ha
      simp only [ha, ↓reduceIte, ha', and_false]
      exact inv.cache_eq a
  have hmem_set : ∀ nb ∈ s'.nd.cache.val, nb = x ∨ (nb ∈ s.nd.cache.val ∧ nb.address ≠ n.address ∨ nb.address = 0#u128) := by
    intro nb hnb
    rw [hcache'] at hnb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
    by_cases hjp : j = place.val
    · subst hjp; left; exact List.getElem_set_self _
    · right
      rw [List.getElem_set_ne (Ne.symm hjp)]
      by_cases hz : (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address = 0#u128
      · exact Or.inr hz
      · exact Or.inl ⟨List.getElem_mem _, hother j hj8 hjp _ (List.getElem?_eq_getElem _)⟩
  have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
  rw [hs'_eq]
  exact
    { hinv_m with
      owed_start_lt := hos'
      owed_len_le := Nat.le_trans hol' inv.owed_len_le
      owed_arp_rel := by dsimp only; rw [harps']; exact inv.owed_arp_rel
      owed_nd_rel := by
        refine ⟨dropped0.filter p_sol, live0.filter p_sol, hperm',
          fun x hx => Or.inl (hdrop0_m x (List.mem_of_mem_filter hx)), ?_⟩
        have hcongr : ∀ out sol, NdNaRel c q s.address out sol →
            NdNaRel c (apply6FailureQBase s q n.address m) s.address out sol :=
          fun out sol hrel => ndNaRel_congr hrel rfl rfl (fun a => by
            have h := hqb_cache a
            split_ifs at h
            · exact Or.inl h
            · exact Or.inr h)
        exact hlive'.imp (fun a b hab => hcongr a b hab)
      owed_up_len_le := by show s'.owed_up_len.val ≤ 16; omega
      owed_up_eq := by
        have hst : s'.owed_up_start = s.owed_up_start := by rw [hs'_eq]
        show q_base.nd.owedUp = (ringElems s'.owed_up.val s.owed_up_start.val s'.owed_up_len.val 16).map readOwedUp
        rw [← hst]; exact hup_eq
      active_count_lt := hact'
      cache_nodup := hcache_nodup'
      cache_nonmcast := by
        intro nb hnb hnbz
        rcases hmem_set nb hnb with rfl | ⟨hm', -⟩ | hz
        · exact hn_nm
        · exact inv.cache_nonmcast nb hm' hnbz
        · exact absurd hz hnbz
      cache_eq := hcache_eq'
      cache_fields := by
        intro nb hnb hnbz
        rcases hmem_set nb hnb with rfl | ⟨hm', hne⟩ | hz
        · obtain ⟨-, c2, -, c4, c5, c6, c7, c8, -, c10⟩ := hn_cf
          exact ⟨fun h => by simp [x] at h, c2, fun h => by simp [x] at h, c4, c5, c6, c7, c8,
            fun h => by simp [x] at h, c10⟩
        · have hne_ip : ip6Of nb.address ≠ ip6Of n.address := fun e => hne (ip6Of_inj e)
          obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := inv.cache_fields nb hm' hnbz
          exact ⟨fun h => (c1 h).trans (hqb_since _ hne_ip).symm, c2,
            fun h => (c3 h).trans (hqb_sent _ hne_ip).symm, c4, c5, c6, c7, c8, c9, c10⟩
        · exact absurd hz hnbz
      cache_failed := by
        intro nb hnb
        have hnb' : nb ∈ s.nd.cache.val.set place.val x := by rw [← hcache']; exact hnb
        exact cacheFailed_set _ _ x inv.cache_failed (fun _ _ => ⟨hrc, hwn, hdl_lt⟩) nb hnb'
      nd_cooldown := by
        change NdCooldownInv s'.nd.cache.val s.now.val q_base.nd
        rw [hcache']
        refine NdCooldownInv.update (key := n.address)
          (expiry := some (min (2 ^ 64 - 2) (s.now.val + 3000))) inv.nd_cooldown hn ?_ ?_ ?_ ?_ ?_
        · intro i row hrow same
          obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hrow
          by_contra different
          exact hother i (by simpa [cache_len_8] using hi) different row hrow same
        · intro _ different
          exact (different rfl).elim
        · intro _ different
          exact (different rfl).elim
        · exact apply6FailureQBase_failedUntil s q n.address m
        · intro d _
          have hdl' : dl.val = min (2 ^ 64 - 2) (s.now.val + 3000) := by
            have hunreachable : UNREACHABLE_MS.val = 3000 := by simp [UNREACHABLE_MS]
            rw [hdl, hunreachable, u64_max_nat]
            omega
          simp [x, hdl']
      owedNs_perm := by
        show q_base.nd.owedNs.Perm (s'.nd.cache.val.filterMap _)
        rw [hqb_ns, hcache']
        let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
          fun n => if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)
        have hfm := filterMap_set_perm f s.nd.cache.val place.val x (by rw [cache_len_8]; exact hpl)
        have hfx : f x = f n := rfl
        rw [hn_el] at hfm
        change q.nd.owedNs.Perm ((s.nd.cache.val.set place.val x).filterMap f)
        rw [hfm.1, hfx, ← hfm.2]
        exact inv.owedNs_perm
      nsTimes_bound := by
        dsimp only
        intro a t ht
        rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
        · by_cases hna : nb.address = n.address
          · have := huniq nb hnb hna; subst this
            refine Or.inl ⟨x, ?_, hnbz, hnba, l, hnl, htl⟩
            rw [hcache']; exact List.mem_of_getElem? (List.getElem?_set_self (by rw [cache_len_8]; exact hpl))
          · refine Or.inl ⟨nb, ?_, hnbz, hnba, l, hnl, htl⟩
            rw [hcache']
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
            have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
            have hjp : j ≠ place.val := fun e => by subst e; rw [hn_el] at hna; exact hna rfl
            have hms : (s.nd.cache.val.set place.val x)[j]'(by rw [List.length_set]; exact hj) =
                s.nd.cache.val[j]'hj := List.getElem_set_ne (Ne.symm hjp) _
            exact hms ▸ List.getElem_mem _
        · refine Or.inr ⟨fun nb hnb hnbz => ?_, u, hu, htu⟩
          rw [hcache'] at hnb
          exact uncached_set (n' := x) hnc (fun h => hnc n hn_mem h) nb hnb hnbz
      cache_spaced_le_since := by
        intro nb hnb hnbz l hl
        rcases hmem_set nb hnb with rfl | ⟨hm', -⟩ | hz
        · exact inv.cache_spaced_le_since n hn_mem hnz l hl
        · exact inv.cache_spaced_le_since nb hm' hnbz l hl
        · exact absurd hz hnbz
      due_bound := by
        dsimp only [dueBound]
        obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
        refine ⟨Nat.le_trans hdue_le d1,
          fun i hi o ho ht => Nat.le_trans hdue_le (d2 i hi o ho ht), ?_,
          fun r hr hnz' => Nat.le_trans hdue_le (d4 r hr hnz')⟩
        intro nb hnb hnbz
        rcases hmem_set nb hnb with rfl | ⟨hm', -⟩ | hz
        · refine ⟨?_, fun h => absurd hwn h⟩
          rw [hdue']; split_ifs with h
          · exact le_refl _
          · exact Nat.le_of_not_lt h
        · obtain ⟨da, db⟩ := d3 nb hm' hnbz
          exact ⟨Nat.le_trans hdue_le da, fun h => Nat.le_trans hdue_le (db h)⟩
        · exact absurd hz hnbz }

/-- Core spec for `discovery.Link.apply6` when no address resolution failed:
router removal, cache deletion or insertion/update (with optional `.collect`
eviction), optional `.nsUnsendable` when no assigned address exists, deadline
scheduling, and `resolve_owed_na`. -/
theorem apply6_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (after1 : Option nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m)
    (haddr_nz : address ≠ 0#u128)
    (haddr_nm : address.val / 2 ^ 120 ≠ 0xff)
    (haddr_active : ∀ en, after1 = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) → address ≠ 1#u128)
    (hsol_reach : (actions.solicit = .Multicast → ∃ en, after1 = some en ∧ en.reach = .Incomplete) ∧
      (actions.solicit = .Unicast → ∃ en, after1 = some en ∧ en.reach = .Probe))
    (hinc_sol : ∀ en, after1 = some en → (en.reach = .Incomplete ∨ en.reach = .Probe) →
      (∀ nb ∈ s.nd.cache.val, nb.address = address → nb.failed = true ∨ nb.entry.reach ≠ en.reach) →
      actions.solicit ≠ .Nothing)
    (hnu : actions.queued ≠ .Unreachable)
    (hactive_bound : ∀ en, after1 = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) →
      (∀ nb ∈ s.nd.cache.val, nb.address = address →
        nb.failed = true ∨ nb.entry.reach = .Reachable ∨ nb.entry.reach = .Stale) →
      activeCount s.nd.cache.val + 1 < 8)
    (hresolicit_ok : actions.solicit ≠ .Nothing →
      ∀ nb ∈ s.nd.cache.val, nb.address = address → after1.any (fun e => decide (e.reach = nb.entry.reach)) = true →
        nb.want_ns = .Nothing ∧ nb.sent.val < 3)
    (hvictim : ∀ en, after1 = some en →
      (∀ nb ∈ s.nd.cache.val, nb.address ≠ address) →
      ∃ nb ∈ s.nd.cache.val, nb.address = 0#u128 ∨
        ((nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing))
    (observed : Bool)
    (hquiet : observed = false → ∀ row ∈ s.nd.cache.val, row.address = address →
      row.failed = true → row.deadline.val ≤ s.now.val) :
    let q_base := apply6QBase s q address after1 actions confirmed m observed
    ∃ s' es q',
      discovery.Link.apply6 Mem s s.now address after1 actions confirmed = ok s' ∧
      s' = { s with
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
        due := s'.due } ∧
      Apply6Post s address after1 actions s' ∧
      Machines.Rfc.Runs (fun x => x = q_base) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e ∧
        ((∃ a, e = .collect s.now.val a) ∨
         ((∃ act, e = .nsUnsendable s.now.val (ip6Of address) act) ∧
           ¬ ∃ a, q.nd.assigned a = true))) ∧
      StateInv c s' q' := by
  obtain ⟨h12⟩ := apply6_step12 inv address after1 actions confirmed m hm haddr_nz haddr_nm hnu
  cases after1 with
  | none => exact apply6_none_branch inv address actions confirmed m hm haddr_nz hsol_reach h12 observed hquiet
  | some en =>
    by_cases hfresh : h12.at0 = 8#usize
    · obtain ⟨v, hv, hv_le, hv_lt, hv_full⟩ := victim_spec s.nd
      by_cases hv8 : v.val < 8
      · obtain ⟨hpre⟩ := apply6_some_fresh_pre inv address en actions confirmed m observed haddr_nz
          haddr_active hsol_reach hinc_sol hactive_bound h12 hfresh
          (fun v' hv' => by rw [hv, ok.injEq] at hv'; subst hv'; exact hv8)
        exact apply6_finish inv address en actions confirmed m observed hm haddr_nz haddr_nm h12 hpre hquiet
      · exfalso
        have h08 : h12.at0.val = 8 := by rw [hfresh]; rfl
        have hnot_mem : ∀ nb ∈ s.nd.cache.val, nb.address ≠ address := by
          intro nb hnb; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          exact h12.hat0_ne j (by rw [cache_len_8] at hj; omega) _ (List.getElem?_eq_getElem hj)
        obtain ⟨nb, hnb, hfree⟩ := hvictim en rfl hnot_mem
        obtain ⟨hnz, hno⟩ := hv_full (by omega) nb hnb
        rcases hfree with h0 | h1
        · exact hnz h0
        · exact hno h1
    · obtain ⟨hpre⟩ := apply6_some_update_pre inv address en actions confirmed m observed haddr_nz
        haddr_active hsol_reach hinc_sol hactive_bound hresolicit_ok h12 hfresh
      exact apply6_finish inv address en actions confirmed m observed hm haddr_nz haddr_nm h12 hpre hquiet

private theorem cacheRow_failure_due {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {index : Nat} {chosen : nd.Neighbour6}
    (selected : s.nd.cache.val[index]? = some chosen) (valid : chosen.address ≠ 0#u128)
    (due : chosen.failed = true → chosen.deadline.val ≤ s.now.val) :
    ∀ row ∈ s.nd.cache.val, row.address = chosen.address → row.failed = true → row.deadline.val ≤ s.now.val := by
  intro row member same failed
  obtain ⟨i, hi, hread⟩ := List.getElem_of_mem member
  have sameSlot : i = index := by
    by_contra different
    have hi8 : i < 8 := by simpa [cache_len_8] using hi
    obtain ⟨hindex, _⟩ := List.getElem?_eq_some_iff.mp selected
    have hindex8 : index < 8 := by simpa [cache_len_8] using hindex
    exact inv.cache_nodup i index hi8 hindex8 different row chosen
      (List.getElem?_eq_some_iff.mpr ⟨hi, hread⟩) selected (same ▸ valid) valid same
  subst i
  obtain ⟨_, chosenRead⟩ := List.getElem?_eq_some_iff.mp selected
  rw [chosenRead] at hread
  subst row
  exact due failed

/-! ## Part 3B: `is_multicast`, `confirm6`, `sending6`, `wrapping6`, `withdraw`, `install`, `request` -/

theorem is_multicast_spec (address : U128) :
    nd.is_multicast address = ok (decide (address.val / 2 ^ 120 = 0xff)) ∧
    decide (address.val / 2 ^ 120 = 0xff) = _root_.Link.Nd.isMulticast (ip6Of address) := by
  have hsh := U128.ShiftRight_IScalar_spec (x := address) (y := 120#i32) (by decide) (by decide)
  obtain ⟨r, hr, hrv, _⟩ := LinkStationSend.ok_of_spec hsh
  have hrv' : r.val = address.val / 2 ^ 120 := by
    have : r.val = address.val >>> 120 := by simpa using hrv
    rw [this, Nat.shiftRight_eq_div_pow]
  have heq : decide (r = 255#u128) = decide (address.val / 2 ^ 120 = 0xff) := by
    by_cases h : address.val / 2 ^ 120 = 0xff
    · have hr255 : r = 255#u128 := UScalar.eq_of_val_eq (by rw [hrv', h]; rfl)
      rw [decide_eq_true hr255, decide_eq_true h]
    · have hrne : r ≠ 255#u128 := fun e => h (by rw [← hrv', e]; rfl)
      rw [decide_eq_false hrne, decide_eq_false h]
  constructor
  · unfold nd.is_multicast
    rw [hr, Std.bind_ok]; exact congrArg ok heq
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, isMulticast_ip6Of_iff]

theorem ip6Of_toList (a : U128) : (ip6Of a).toList = bytes16 a := by
  have hlen : (bytes16 a).length = 16 := by simp [bytes16, Wire.beBytes]
  apply List.ext_getElem
  · simp [ip6Of, hlen]
  · intro j hj1 hj2
    have hj16 : j < 16 := by simpa using hj1
    simp only [ip6Of, _root_.Link.Nd.ip6At, Vector.getElem_toList, Vector.getElem_ofFn,
      List.getD_eq_getElem?_getD, Nat.zero_add, List.getElem?_eq_getElem (by omega : j < (bytes16 a).length),
      Option.getD_some]

/-- Helper: `nud_step` on `UpperConfirm`. -/
private theorem nud_step_upperConfirm_spec (before : Option nd.Entry) :
    ∃ after1,
      nd.nud_step before nd.Event.UpperConfirm = ok (after1, nd.NO_ACTIONS) ∧
      after1 = before.map (fun en =>
        match en.reach with
        | .Incomplete => en
        | _ => { en with reach := .Reachable }) := by
  cases before with
  | none =>
    refine ⟨none, ?_, rfl⟩
    unfold nd.nud_step; rfl
  | some en =>
    rcases en with ⟨rc, lk, rt⟩
    cases rc <;> (refine ⟨some _, ?_, rfl⟩; unfold nd.nud_step nd.same nd.in_state; simp [nd.NO_ACTIONS, Std.bind_ok])

/-- Upper-layer reachability confirmation (`discovery.Link.confirm6`) refines `Step.confirm`
followed by silent internal steps, preserving `StateInv` and all 5 RS fields. -/
theorem confirm6_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (confirm : fictionet_interface_packets.Confirm) :
    ∃ s' es q',
      discovery.Link.confirm6 Mem s s.now confirm = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
        (.confirm s.now.val (readConfirm confirm) :: es) q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      RsFieldsUnchangedOrCleared s s' ∧
      StateInv c s' q' := by
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  obtain ⟨before, hbefore, hbef_eq⟩ := entry_eq_cache inv confirm.neighbor
  obtain ⟨before_f, hbefore_f, hbef_find⟩ := entry_spec s.nd confirm.neighbor
  rw [hbefore, ok.injEq] at hbefore_f; subst hbefore_f
  obtain ⟨after1, hnud, hafter1⟩ := nud_step_upperConfirm_spec before
  have hrfc := LinkStationSend.ok_of_spec (LinkNdHostRfc.nud_step_rfc before nd.Event.UpperConfirm)
  obtain ⟨r_rfc, hr_eq, hr_prop⟩ := hrfc
  rw [hnud, ok.injEq] at hr_eq; subst hr_eq
  have hread_en : (after1.map readEntry, readActions nd.NO_ACTIONS) =
      _root_.Link.Nd.Host.nudStep (q.nd.cache (ip6Of confirm.neighbor)) .upperConfirm := by
    have h1 : ∀ o : Option nd.Entry, o.map readEntry =
        o.map (fun en =>
          { reach := match en.reach with
              | nd.Reach.Incomplete => _root_.Link.Nd.Host.Reach.incomplete
              | nd.Reach.Reachable => _root_.Link.Nd.Host.Reach.reachable
              | nd.Reach.Stale => _root_.Link.Nd.Host.Reach.stale
              | nd.Reach.Delay => _root_.Link.Nd.Host.Reach.delay
              | nd.Reach.Probe => _root_.Link.Nd.Host.Reach.probe
            linkAddr := match en.reach with
              | nd.Reach.Incomplete => none
              | _ => some (Vector.ofFn fun i => _root_.Link.ofWire (en.link.val.getD i.val 0#u8))
            isRouter := match en.router with | nd.IsRouter.No => false | nd.IsRouter.Yes => true }) := by
      intro o; cases o with | none => rfl | some e => cases e.reach <;> cases e.router <;> rfl
    rw [← hbef_eq, h1 after1, h1 before]; exact hr_prop
  have ha_list : (ip6Of confirm.neighbor).toList = (readConfirm confirm).neighbor :=
    ip6Of_toList confirm.neighbor
  have hstep_cf : _root_.Link.Calls.Step c q (.confirm s.now.val (readConfirm confirm))
      (apply6QBase s q confirm.neighbor after1 nd.NO_ACTIONS discovery.Confirmed.Yes m true) := by
    refine ⟨by rw [inv.clock_eq], m, hm, Or.inl ⟨ip6Of confirm.neighbor, ha_list, ?_⟩⟩
    dsimp only [_root_.Link.Nd.Host.Confirm.event, apply6QBase, readConfirmed, _root_.Link.Calls.NdState.setObservedEntry]
    rw [state_at_self q s.now.val inv.clock_eq, ← hread_en]
    have hcap_none : (if nd.NO_ACTIONS.queued = .Unreachable then some 16 else none) = none := by
      simp [nd.NO_ACTIONS]
    rw [hcap_none]
    simp [nd.NO_ACTIONS, readActions, _root_.Link.Calls.NdState.act,
      _root_.Link.Calls.NdState.setEntry]
  cases hbef : before with
  | none =>
    subst hbef
    have ha1_none : after1 = none := by simpa using hafter1
    subst ha1_none
    cases hfind_none : s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of confirm.neighbor)) with
    | some nb =>
      -- Confirmation clears the retained cooldown even though the entry is hidden.
      have hnb_mem : nb ∈ s.nd.cache.val := List.mem_of_find?_eq_some hfind_none
      have hnb_pred := List.find?_some hfind_none
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hnb_pred
      have hnb_addr : nb.address = confirm.neighbor := ip6Of_inj hnb_pred.2
      have haddr_nz : confirm.neighbor ≠ 0#u128 := hnb_addr ▸ hnb_pred.1
      have haddr_nm : confirm.neighbor.val / 2 ^ 120 ≠ 0xff :=
        hnb_addr ▸ inv.cache_nonmcast nb hnb_mem (hnb_addr ▸ haddr_nz)
      obtain ⟨s', es, q', happly, hs'_eq, _, hruns, hsil, hinv'⟩ :=
        apply6_spec inv confirm.neighbor none nd.NO_ACTIONS discovery.Confirmed.Yes m hm
          haddr_nz haddr_nm (fun _ h => by cases h)
          ⟨by simp [nd.NO_ACTIONS], by simp [nd.NO_ACTIONS]⟩
          (fun _ h => by cases h) (by simp [nd.NO_ACTIONS]) (fun _ h => by cases h) (by simp [nd.NO_ACTIONS])
          (fun _ h => by cases h) true (by simp)
      have hconfirm_exec : discovery.Link.confirm6 Mem s s.now confirm = ok s' := by
        unfold discovery.Link.confirm6
        rw [hbefore, Std.bind_ok, hnud, Std.bind_ok]; simp only [uncurry_apply_pair]; exact happly
      exact ⟨s', es, q', hconfirm_exec, runs_append (runs_single_step hstep_cf) hruns,
        fun e he => (hsil e he).1,
        ⟨by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], Or.inl (by rw [hs'_eq])⟩,
        hinv'⟩
    | none =>
      obtain ⟨pl, hpl, hpl_le, hpl_hz, hpl_lt, hpl_ne⟩ := place_spec s.nd confirm.neighbor
      have hpl8 : nd.Nd.place Mem s.nd confirm.neighbor = ok 8#usize := by
        have hcf := cache_find_iff_place s.nd confirm.neighbor pl hpl_le hpl_hz hpl_lt hpl_ne
        rw [hfind_none] at hcf
        by_cases hlt : pl.val < 8
        · rw [ite_eq_left hlt] at hcf
          obtain ⟨_, nb, hnb_get, _⟩ := hpl_lt hlt
          rw [hnb_get] at hcf; cases hcf
        · have h8 : pl = 8#usize := UScalar.eq_of_val_eq (by have : (8#usize).val = 8 := rfl; omega)
          rwa [h8] at hpl
      have happly_id : discovery.Link.apply6 Mem s s.now confirm.neighbor none nd.NO_ACTIONS discovery.Confirmed.Yes = ok s := by
        unfold discovery.Link.apply6
        simp only [nd.NO_ACTIONS, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hpl8, cache_len_eq]
        rw [ite_eq_right_of_eq_false _ _ (by decide)]
      have hconfirm_exec : discovery.Link.confirm6 Mem s s.now confirm = ok s := by
        unfold discovery.Link.confirm6
        rw [hbefore, Std.bind_ok, hnud, Std.bind_ok]; simp only [uncurry_apply_pair]; exact happly_id
      have hq_none : q.nd.cache (ip6Of confirm.neighbor) = none := by simpa using hbef_eq.symm
      have hq_not_ns : ∀ p ∈ q.nd.owedNs, p.1 ≠ ip6Of confirm.neighbor := by
        intro p hp heq
        have hmem := inv.owedNs_perm.mem_iff.mp hp
        obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hmem
        by_cases hnz : (nb.address == 0#u128) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hnz)] at hfp; cases hfp
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hnz)] at hfp
          have hnb_nz : nb.address ≠ 0#u128 := by simpa using hnz
          cases hwn : nb.want_ns <;> simp only [readSolicit, hwn, Option.map_none, Option.map_some] at hfp
          · cases hfp
          · cases hfp; dsimp only at heq; have hfn := List.find?_eq_none.mp hfind_none nb hnb; simp [hnb_nz, heq] at hfn
          · cases hfp; dsimp only at heq; have hfn := List.find?_eq_none.mp hfind_none nb hnb; simp [hnb_nz, heq] at hfn
      have hno : readActions nd.NO_ACTIONS = [] := by simp [readActions, nd.NO_ACTIONS]
      let hop := ip6Of confirm.neighbor
      have hqb_eq : apply6QBase s q confirm.neighbor none nd.NO_ACTIONS discovery.Confirmed.Yes m true =
          { q with nd := { q.nd with missedDeadline := m, failedUntil := fun a =>
              if a = hop then none else q.nd.failedUntil a } } := by
        dsimp only [apply6QBase]; rw [hno]
        dsimp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
        simp only [Option.map_none, Option.any_none, Bool.and_false, List.contains_nil, List.filter_nil, List.map_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
        have hch : ¬ (q.nd.cache (ip6Of confirm.neighbor)).map (·.reach) ≠ none := by simp [hq_none]
        have hch_f : decide ((q.nd.cache (ip6Of confirm.neighbor)).map (·.reach) ≠ none) = false := decide_eq_false hch
        have hcf : (fun x => if x = ip6Of confirm.neighbor then none else q.nd.cache x) = q.nd.cache := by
          funext x; split_ifs with hx
          · subst hx; exact hq_none.symm
          · rfl
        have hns : q.nd.owedNs.filter (fun p => if p.1 = ip6Of confirm.neighbor then false else true) = q.nd.owedNs := by
          rw [List.filter_eq_self]; intro p hp; simp [hq_not_ns p hp]
        simp only [hch_f, Bool.or_false, Bool.false_eq_true, nd.NO_ACTIONS, ne_eq, not_true_eq_false, and_false, ↓reduceIte, hcf, hns, _root_.Link.Calls.pushOwedUp_nil, hop]
      have hinv_m : StateInv c s (apply6QBase s q confirm.neighbor none nd.NO_ACTIONS discovery.Confirmed.Yes m true) := by
        rw [hqb_eq]
        refine { inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h)) with nd_cooldown := ?_ }
        refine NdCooldownInv.clearWithoutFailure (key := confirm.neighbor) inv.nd_cooldown ?_ ?_
        · intro row member valid same _
          have h := List.find?_eq_none.mp hfind_none row member
          have hvalid : (row.address != 0#u128) = true := bne_iff_ne.mpr valid
          have haddress : decide (ip6Of row.address = ip6Of confirm.neighbor) = true :=
            decide_eq_true (congrArg ip6Of same)
          simp only [hvalid, haddress, Bool.and_true, Bool.true_eq_false] at h
          exact (h True.intro).elim
        · intro addr
          by_cases same : addr = confirm.neighbor
          · subst addr; simp [hop]
          · have hip : ip6Of addr ≠ ip6Of confirm.neighbor := fun h => same (ip6Of_inj h)
            simp [hop, same, hip]
      exact ⟨s, [], _, hconfirm_exec, runs_single_step hstep_cf, by simp, rsFieldsUnchangedOrCleared_refl s, hinv_m⟩
  | some en =>
    subst hbef
    cases hfd : s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of confirm.neighbor)) with
    | none => rw [hfd] at hbef_find; simp at hbef_find
    | some nb =>
      rw [hfd] at hbef_find
      have hnb_live : nb.failed = false := by
        cases h : nb.failed
        · rfl
        · simp [h] at hbef_find
      have hnb_en : nb.entry = en := by simpa [hnb_live] using hbef_find.symm
      have hnb_mem : nb ∈ s.nd.cache.val := List.mem_of_find?_eq_some hfd
      have hnb_pred := List.find?_some hfd
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hnb_pred
      have hnb_addr : nb.address = confirm.neighbor := ip6Of_inj hnb_pred.2
      have haddr_nz : confirm.neighbor ≠ 0#u128 := hnb_addr ▸ hnb_pred.1
      have haddr_nm : confirm.neighbor.val / 2 ^ 120 ≠ 0xff :=
        hnb_addr ▸ inv.cache_nonmcast nb hnb_mem (hnb_addr ▸ haddr_nz)
      have hnb_cf := inv.cache_fields nb hnb_mem (hnb_addr ▸ haddr_nz)
      have haddr_active : ∀ en', after1 = some en' →
          (en'.reach = .Incomplete ∨ en'.reach = .Delay ∨ en'.reach = .Probe) → confirm.neighbor ≠ 1#u128 := by
        intro en' ha' hrc
        rw [hafter1] at ha'; simp only [Option.map_some, Option.some.injEq] at ha'; subst ha'
        cases hrc0 : en.reach <;> simp [hrc0] at hrc
        rw [← hnb_addr]; exact hnb_cf.2.2.2.2.2.2.2.1 (Or.inl (hnb_en ▸ hrc0))
      have hinc_sol : ∀ en', after1 = some en' → (en'.reach = .Incomplete ∨ en'.reach = .Probe) →
          (∀ nb' ∈ s.nd.cache.val, nb'.address = confirm.neighbor →
            nb'.failed = true ∨ nb'.entry.reach ≠ en'.reach) →
          nd.NO_ACTIONS.solicit ≠ .Nothing := by
        intro en' ha' hrc hall
        rw [hafter1] at ha'; simp only [Option.map_some, Option.some.injEq] at ha'; subst ha'
        cases hrc0 : en.reach <;> simp [hrc0] at hrc
        exact absurd (by rw [hnb_en]; simp only [hrc0])
          ((hall nb hnb_mem hnb_addr).resolve_left (by simp [hnb_live]))
      have hactive_bound : ∀ en', after1 = some en' →
          (en'.reach = .Incomplete ∨ en'.reach = .Delay ∨ en'.reach = .Probe) →
          (∀ nb' ∈ s.nd.cache.val, nb'.address = confirm.neighbor →
            nb'.failed = true ∨ nb'.entry.reach = .Reachable ∨ nb'.entry.reach = .Stale) →
          activeCount s.nd.cache.val + 1 < 8 := by
        intro en' ha' hrc hall
        rw [hafter1] at ha'; simp only [Option.map_some, Option.some.injEq] at ha'; subst ha'
        cases hrc0 : en.reach <;> simp [hrc0] at hrc
        have hcontra := (hall nb hnb_mem hnb_addr).resolve_left (by simp [hnb_live])
        rw [hnb_en, hrc0] at hcontra; rcases hcontra with h | h <;> cases h
      obtain ⟨s', es, q', happly, hs'_eq, _, hruns, hsil, hinv'⟩ :=
        apply6_spec inv confirm.neighbor after1 nd.NO_ACTIONS discovery.Confirmed.Yes m hm
          haddr_nz haddr_nm haddr_active
          ⟨by simp [nd.NO_ACTIONS], by simp [nd.NO_ACTIONS]⟩
          hinc_sol (by simp [nd.NO_ACTIONS]) hactive_bound (by simp [nd.NO_ACTIONS])
          (fun _ _ hall => absurd hnb_addr (hall nb hnb_mem)) true (by simp)
      have hconfirm_exec : discovery.Link.confirm6 Mem s s.now confirm = ok s' := by
        unfold discovery.Link.confirm6
        rw [hbefore, Std.bind_ok, hnud, Std.bind_ok]; simp only [uncurry_apply_pair]; exact happly
      exact ⟨s', es, q', hconfirm_exec, runs_append (runs_single_step hstep_cf) hruns,
        fun e he => (hsil e he).1,
        ⟨by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], Or.inl (by rw [hs'_eq])⟩,
        hinv'⟩

/-- Helper: the Neighbor Cache read of `q` at a neighbor held in slot `place` of `s`. -/
private theorem neighbour_cache_read {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (place : Usize) (hpl : place.val < 8)
    (n : nd.Neighbour6) (hn : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hlive : n.failed = false) :
    q.nd.cache (ip6Of n.address) = some (readEntry n.entry) := by
  rw [inv.cache_eq]
  have hfd : s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of n.address)) = some n := by
    have hne_pre : ∀ j < place.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ n.address := by
      intro j hj nb hnb heq
      exact inv.cache_nodup j place.val (by omega) hpl (by omega) _ _ hnb hn (heq ▸ hnz) hnz heq
    have hcf := cache_find_iff_place s.nd n.address place (by omega)
      (fun h => absurd h hnz) (fun _ => ⟨hnz, n, hn, rfl⟩) (fun _ => hne_pre)
    rw [ite_eq_left hpl, hn] at hcf; exact hcf
  rw [hfd]; simp [hlive]

/-- RFC 4861 7.3.3: the timer of a `Reachable` entry whose ReachableTime has run out moves it to
`Stale`. `neighbour_timer` does it in place: the slot `place` of the new cache holds the `Stale`
entry, the log is the `.nud … .reachableTimeout` event and what `apply6` adds to it. -/
theorem neighbour_timer_aged_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (place : Usize) (hpl : place.val < 8) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hrc : n.entry.reach = .Reachable) (hel : n.since.val + s.nd.reachable_ms.val ≤ s.now.val) :
    ∃ s' es q' nb',
      discovery.Link.neighbour_timer Mem s s.now n = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      (∀ e ∈ es, (∃ t a, e = .nud t a .reachableTimeout) ∨ (∃ t a, e = .collect t a) ∨
        (∃ t a act, e = .nsUnsendable t a act)) ∧
      s' = { s with
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
        due := s'.due } ∧
      s'.due.val ≤ s.due.val ∧
      s'.nd.cache.val = s.nd.cache.val.set place.val nb' ∧
      nb'.address = n.address ∧ nb'.entry = { n.entry with reach := .Stale } ∧
      StateInv c s' q' := by
  have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn
  have hlive : n.failed = false := live_of_not_incomplete inv hn_mem hnz (by rw [hrc]; decide)
  have hn_cf := inv.cache_fields n hn_mem hnz
  have hn_nm := inv.cache_nonmcast n hn_mem hnz
  have hq_cache_n := neighbour_cache_read inv place hpl n hn hnz hlive
  have hel_t : elapsed s.now n.since s.nd.reachable_ms = ok true := by
    rw [elapsed_spec, decide_eq_true hel]
  let after1 : Option nd.Entry := some { n.entry with reach := .Stale }
  have hnud : nd.nud_step (some n.entry) nd.Event.ReachableTimeout = ok (after1, nd.NO_ACTIONS) := by
    dsimp only [after1]
    cases hne : n.entry with
    | mk rc lk rt =>
      rw [hne] at hrc; dsimp only at hrc; subst hrc
      unfold nd.nud_step nd.in_state; simp [nd.NO_ACTIONS, Std.bind_ok]
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hstep_nud : _root_.Link.Calls.Step c q (.nud s.now.val (ip6Of n.address) .reachableTimeout)
      (apply6QBase s q n.address after1 nd.NO_ACTIONS discovery.Confirmed.No m) := by
    refine ⟨by rw [inv.clock_eq], Or.inl rfl, ?_, m, hm, ?_⟩
    · dsimp only [_root_.Link.Nd.Host.TimerAfter]; rw [inv.vars_eq, ← hn_cf.1 hlive]; exact hel
    · dsimp only [apply6QBase, readConfirmed, _root_.Link.Calls.NdState.applyNud]
      rw [state_at_self q s.now.val inv.clock_eq, hq_cache_n]
      have hnud_r : _root_.Link.Nd.Host.nudStep (some (readEntry n.entry)) .reachableTimeout =
          (after1.map readEntry, readActions nd.NO_ACTIONS) := by
        dsimp only [after1]
        cases hne : n.entry with
        | mk rc lk rt =>
          rw [hne] at hrc; dsimp only at hrc; subst hrc
          simp [readEntry, readReach, readActions, nd.NO_ACTIONS, _root_.Link.Nd.Host.nudStep]
      rw [hnud_r]; simp only [Bool.false_and, nd.NO_ACTIONS, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
        _root_.Link.Calls.NdState.act, readActions, _root_.Link.Calls.pushOwedUp,
        List.contains_nil, List.append_nil]
      simp [inv.maxOwedUp_eq]
  obtain ⟨s', es, q', happly, hs'_eq, hpost, hruns, hsil, hinv'⟩ :=
    apply6_spec inv n.address after1 nd.NO_ACTIONS discovery.Confirmed.No m hm
      hnz hn_nm
      (fun en' ha' h => by simp [after1] at ha'; subst ha'; rcases h with h | h | h <;> cases h)
      ⟨by simp [nd.NO_ACTIONS], by simp [nd.NO_ACTIONS]⟩
      (fun en' ha' h _ => by simp [after1] at ha'; subst ha'; rcases h with h | h <;> cases h)
      (by simp [nd.NO_ACTIONS])
      (fun en' ha' h _ => by simp [after1] at ha'; subst ha'; rcases h with h | h | h <;> cases h)
      (by simp [nd.NO_ACTIONS])
      (fun _ _ hall => absurd rfl (hall n hn_mem)) false
      (fun _ => cacheRow_failure_due inv hn hnz (by simp [hlive]))
  have hnt_exec : discovery.Link.neighbour_timer Mem s s.now n = ok s' := by
    unfold discovery.Link.neighbour_timer
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlive])), hrc, hel_t, Std.bind_ok]; simp only [↓reduceIte, hnud, Std.bind_ok, uncurry_apply_pair]
    exact happly
  obtain ⟨k, hk8, nb', hcache, haddr, hentry, hother⟩ := hpost.2.2.2.2.2.2.2.2 _ rfl
  have hkp : k = place.val := by
    by_contra hne
    exact hother place.val hpl (Ne.symm hne) n hn rfl
  subst hkp
  exact ⟨s', .nud s.now.val (ip6Of n.address) .reachableTimeout :: es, q', nb', hnt_exec,
    runs_append (runs_single_step hstep_nud) hruns,
    fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩) (fun h => (hsil e h).1),
    fun e he => (List.mem_cons.mp he).elim (fun h => Or.inl ⟨_, _, h⟩)
      (fun h => ((hsil e h).2).elim (fun ⟨a, ha⟩ => Or.inr (Or.inl ⟨_, a, ha⟩))
        (fun ⟨⟨act, ha⟩, _⟩ => Or.inr (Or.inr ⟨_, _, act, ha⟩))),
    hs'_eq, hpost.1, hcache, haddr, hentry, hinv'⟩

/-- Helper: `nud_step` on `Send` for a `Stale` entry transitions to `Delay` with `NO_ACTIONS`. -/
private theorem nud_step_send_stale (en : nd.Entry) (hr : en.reach = .Stale) :
    nd.nud_step (some en) (nd.Event.Send en.router) =
      ok (some { en with reach := .Delay }, nd.NO_ACTIONS) := by
  rcases en with ⟨rc, lk, rt⟩; dsimp only at hr; subst hr
  unfold nd.nud_step nd.in_state; simp [nd.NO_ACTIONS, Std.bind_ok]

/-- Helper: `nudStep` on `Send` for a `Reachable`/`Delay`/`Probe` entry leaves `q` unchanged. -/
private theorem sending6_set_same {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (t : Nat) (en : _root_.Link.Nd.Host.Entry)
    (haddr_nz : address ≠ 0#u128)
    (hen : q.nd.cache (ip6Of address) = some en)
    (hrc : en.reach = .reachable ∨ en.reach = .delay ∨ en.reach = .probe) :
    let r := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
    { q with nd := (q.nd.setEntry t (ip6Of address) r.1 false).act (ip6Of address) r.2 } = q := by
  have hr_id : _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter) = (some en, []) := by
    rcases en with ⟨rc, la, rt⟩; dsimp only at hrc ⊢
    rcases hrc with rfl | rfl | rfl <;> rfl
  dsimp only; rw [hr_id]
  dsimp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  simp only [List.contains_nil, List.filter_nil, List.map_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
  have hch : ¬ (q.nd.cache (ip6Of address)).map (·.reach) ≠ (some en).map (·.reach) := by simp [hen]
  have hcf : (fun x => if x = ip6Of address then some en else q.nd.cache x) = q.nd.cache := by
    funext x; split_ifs with hx
    · subst hx; exact hen.symm
    · rfl
  have hns : q.nd.owedNs.filter (fun p =>
      if p.1 = ip6Of address then
        (p.2 == .multicastNs && (some en).any (·.reach == .incomplete)) ||
        (p.2 == .unicastNs && (some en).any (·.reach == .probe))
      else true) = q.nd.owedNs := by
    obtain ⟨pl, _, hpl_le, hpl_hz, hpl_lt, hpl_ne⟩ := place_spec s.nd address
    rw [List.filter_eq_self]; intro p hp
    split_ifs with hp1
    · have hmem := inv.owedNs_perm.mem_iff.mp hp
      obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hmem
      by_cases hnz : (nb.address == 0#u128) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hnz)] at hfp; cases hfp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hnz)] at hfp
        have hnb_nz : nb.address ≠ 0#u128 := by simpa using hnz
        have hcf_nb := inv.cache_fields nb hnb hnb_nz
        have hnb_entry_eq : ∀ (hnb_a : nb.address = address), readEntry nb.entry = en := by
          intro hnb_a
          have hce := inv.cache_eq (ip6Of address)
          rw [hen, cache_find_iff_place s.nd address pl hpl_le hpl_hz hpl_lt hpl_ne] at hce
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
          have hpl_lt' : pl.val < 8 := by
            by_contra hge
            exact hpl_ne haddr_nz j (by omega) _ (List.getElem?_eq_getElem hj) hnb_a
          rw [ite_eq_left hpl_lt'] at hce
          obtain ⟨_, nb', hnb'_get, hnb'_a⟩ := hpl_lt hpl_lt'
          have hjp : pl.val = j := by
            by_contra hne_j
            exact inv.cache_nodup pl.val j hpl_lt' hj8 hne_j _ _ hnb'_get (List.getElem?_eq_getElem hj)
              (hnb'_a ▸ haddr_nz) (hnb_a ▸ haddr_nz) (hnb'_a.trans hnb_a.symm)
          rw [hjp, List.getElem?_eq_getElem hj] at hce
          simp only [Option.bind_some] at hce
          split at hce
          · cases hce
          · exact (Option.some.inj hce).symm
        cases hwn : nb.want_ns <;> simp only [readSolicit, hwn, Option.map_none, Option.map_some] at hfp
        · cases hfp
        · cases hfp
          have hnb_a : nb.address = address := ip6Of_inj hp1
          have hinc := hcf_nb.2.2.2.2.2.1 hwn
          have hrc_eq : en.reach = .incomplete := by rw [← hnb_entry_eq hnb_a]; simp [readEntry, readReach, hinc]
          rcases hrc with h | h | h <;> rw [hrc_eq] at h <;> cases h
        · cases hfp
          have hnb_a : nb.address = address := ip6Of_inj hp1
          have hpr : nb.entry.reach = .Probe :=
            (hcf_nb.2.2.2.2.2.2.1 (by simp [hwn])).2.resolve_left (hcf_nb.2.2.2.2.1 hwn)
          have hrc_eq : en.reach = .probe := by rw [← hnb_entry_eq hnb_a]; simp [readEntry, readReach, hpr]
          simp [hrc_eq]
    · rfl
  have hch_f : decide ((q.nd.cache (ip6Of address)).map (·.reach) ≠ (some en).map (·.reach)) = false :=
    decide_eq_false hch
  simp only [hch_f, Bool.or_false, Bool.false_eq_true, and_false, ↓reduceIte, hcf, hns, _root_.Link.Calls.pushOwedUp_nil]

/-- Helper for the `Stale` branch of `sending6_spec`. -/
private theorem sending6_stale_helper {c : _root_.Link.Calls.Config}
    {s1 : ArrayLink} {q_d : _root_.Link.Calls.State}
    (hinv_qd : StateInv c s1 q_d) (address : U128) (nb : nd.Neighbour6) (m : Bool)
    (haddr_nz : address ≠ 0#u128) (haddr_nm : address.val / 2 ^ 120 ≠ 0xff)
    (haddr_ne1 : address ≠ 1#u128) (hact_b : activeCount s1.nd.cache.val + 1 < 8)
    (hrow : nb ∈ s1.nd.cache.val ∧ nb.address = address)
    (hrc : nb.entry.reach = .Stale) (hmd_qd : q_d.nd.missedDeadline = m)
    (hm_qd : _root_.Link.Calls.missedAt c q_d.nd s1.now.val m) :
    ∃ s' es_post q',
      discovery.Link.apply6 Mem s1 s1.now address (some { nb.entry with reach := .Delay })
        nd.NO_ACTIONS discovery.Confirmed.No = ok s' ∧
      (let r := _root_.Link.Nd.Host.nudStep (some (readEntry nb.entry)) (.send (readEntry nb.entry).isRouter)
       let q_send := { q_d with nd := (q_d.nd.setEntry s1.now.val (ip6Of address) r.1 false).act (ip6Of address) r.2 }
       Machines.Rfc.Runs (fun x => x = q_send) (_root_.Link.Calls.Step c) es_post q' ∧
       (∀ e ∈ es_post, SilentAt c s1.now.val e) ∧
       StateInv c s' q') := by
  let after1 : Option nd.Entry := some { nb.entry with reach := .Delay }
  obtain ⟨s', es_post, q', happly, _, _, hruns_post, hsil_post, hinv'⟩ :=
    apply6_spec hinv_qd address after1 nd.NO_ACTIONS discovery.Confirmed.No m hm_qd
      haddr_nz haddr_nm
      (fun _ _ _ => haddr_ne1)
      ⟨by simp [nd.NO_ACTIONS], by simp [nd.NO_ACTIONS]⟩
      (fun en' ha' h => by simp [after1] at ha'; subst ha'; rcases h with h | h <;> cases h)
      (by simp [nd.NO_ACTIONS])
      (fun _ _ _ _ => hact_b)
      (by simp [nd.NO_ACTIONS])
      (fun _ _ hall => absurd hrow.2 (hall nb hrow.1)) false
      (by
        intro _
        obtain ⟨i, hi, hread⟩ := List.getElem_of_mem hrow.1
        have hnb : s1.nd.cache.val[i]? = some nb := List.getElem?_eq_some_iff.mpr ⟨hi, hread⟩
        have valid : nb.address ≠ 0#u128 := hrow.2 ▸ haddr_nz
        have live := live_of_not_incomplete hinv_qd hrow.1 valid (by rw [hrc]; decide)
        intro row member same
        exact cacheRow_failure_due hinv_qd hnb valid (by simp [live]) row member (same.trans hrow.2.symm))
  have hnud_rfc : _root_.Link.Nd.Host.nudStep (some (readEntry nb.entry)) (.send (readEntry nb.entry).isRouter) =
      (some (readEntry { nb.entry with reach := .Delay }), []) := by
    rcases nb with ⟨a, ⟨rc, lk, rt⟩, _, _, _, _, _, _⟩; dsimp only at hrc; subst hrc
    cases rt <;> rfl
  have hqsend_eq : apply6QBase s1 q_d address after1 nd.NO_ACTIONS discovery.Confirmed.No m =
      (let r := _root_.Link.Nd.Host.nudStep (some (readEntry nb.entry)) (.send (readEntry nb.entry).isRouter)
       { q_d with nd := (q_d.nd.setEntry s1.now.val (ip6Of address) r.1 false).act (ip6Of address) r.2 }) := by
    have hno : readActions nd.NO_ACTIONS = [] := by simp [readActions, nd.NO_ACTIONS]
    dsimp only [apply6QBase, readConfirmed, after1]
    rw [hno, hnud_rfc]
    simp only [Option.map_some, Bool.false_and, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
      List.contains_nil, List.filter_nil, List.map_nil, List.append_nil, Bool.false_eq_true,
      nd.NO_ACTIONS, ne_eq, not_true_eq_false, and_false, ↓reduceIte, hmd_qd, _root_.Link.Calls.pushOwedUp_nil]
  refine ⟨s', es_post, q', happly, ?_⟩
  dsimp only; rw [← hqsend_eq]; exact ⟨hruns_post, fun e he => (hsil_post e he).1, hinv'⟩

/-- The state with its Destination Cache replaced. -/
abbrev withDest (q : _root_.Link.Calls.State) (d : _root_.Link.Nd.Host.DestinationCache) :
    _root_.Link.Calls.State :=
  { q with nd := { q.nd with dest := d } }

/-- The events the timer of a `Reachable` entry logs: they do not read the Destination Cache and
leave it as it was. -/
def DestFreeEv (e : _root_.Link.Calls.Ev) : Prop :=
  (∃ t a, e = .nud t a .reachableTimeout) ∨ (∃ t a, e = .collect t a) ∨
    (∃ t a act, e = .nsUnsendable t a act)

theorem nudStep_reachableTimeout_actions (o : Option _root_.Link.Nd.Host.Entry) :
    (_root_.Link.Nd.Host.nudStep o .reachableTimeout).2 = [] := by
  rcases o with _ | en
  · rfl
  · by_cases h : en.reach = .reachable <;> simp [_root_.Link.Nd.Host.nudStep, h]

theorem step_dest_eq {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {e : _root_.Link.Calls.Ev} (he : DestFreeEv e) (h : _root_.Link.Calls.Step c q e q') :
    q'.nd.dest = q.nd.dest := by
  rcases he with ⟨t, a, rfl⟩ | ⟨t, a, rfl⟩ | ⟨t, a, act, rfl⟩
  · obtain ⟨-, -, -, m, -, rfl⟩ := h
    simp [_root_.Link.Calls.NdState.applyNud, _root_.Link.Calls.NdState.act,
      _root_.Link.Calls.NdState.setEntry, nudStep_reachableTimeout_actions]
  · obtain ⟨-, en, m, -, -, -, rfl⟩ := h
    rfl
  · obtain ⟨-, -, -, -, m, -, rfl⟩ := h
    rfl

theorem step_withDest {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {e : _root_.Link.Calls.Ev} (d : _root_.Link.Nd.Host.DestinationCache) (he : DestFreeEv e)
    (h : _root_.Link.Calls.Step c q e q') :
    _root_.Link.Calls.Step c (withDest q d) e (withDest q' d) := by
  rcases he with ⟨t, a, rfl⟩ | ⟨t, a, rfl⟩ | ⟨t, a, act, rfl⟩
  · obtain ⟨h1, h2, h3, m, hm, rfl⟩ := h
    refine ⟨h1, h2, h3, m, hm, ?_⟩
    simp [_root_.Link.Calls.NdState.applyNud, _root_.Link.Calls.NdState.act,
      _root_.Link.Calls.NdState.setEntry, nudStep_reachableTimeout_actions, _root_.Link.Calls.State.at]
  · obtain ⟨h1, en, m, h2, h3, h4, rfl⟩ := h
    exact ⟨h1, en, m, h2, h3, h4, rfl⟩
  · obtain ⟨h1, h2, h3, h4, m, hm, rfl⟩ := h
    exact ⟨h1, h2, h3, h4, m, hm, rfl⟩

theorem runs_dest_eq {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev} (hes : ∀ e ∈ es, DestFreeEv e)
    (h : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q') :
    q'.nd.dest = q.nd.dest := by
  induction h with
  | nil h => subst h; rfl
  | snoc _ hstep ih =>
    exact (step_dest_eq (hes _ (List.mem_append_right _ (List.mem_singleton_self _))) hstep).trans
      (ih fun e he => hes e (List.mem_append_left _ he))

theorem runs_withDest {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev} (d : _root_.Link.Nd.Host.DestinationCache)
    (hes : ∀ e ∈ es, DestFreeEv e)
    (h : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q') :
    Machines.Rfc.Runs (fun x => x = withDest q d) (_root_.Link.Calls.Step c) es (withDest q' d) := by
  induction h with
  | nil h => subst h; exact .nil rfl
  | snoc _ hstep ih =>
    exact .snoc (ih fun e he => hes e (List.mem_append_left _ he))
      (step_withDest d (hes _ (List.mem_append_right _ (List.mem_singleton_self _))) hstep)

/-- A `Reachable` entry whose ReachableTime has not run out is left alone by its timer. -/
theorem neighbour_timer_reachable_idle (s : ArrayLink) (n : nd.Neighbour6)
    (hlive : n.failed = false)
    (hrc : n.entry.reach = .Reachable) (hel : ¬ (n.since.val + s.nd.reachable_ms.val ≤ s.now.val)) :
    discovery.Link.neighbour_timer Mem s s.now n = ok s := by
  have hel_f : elapsed s.now n.since s.nd.reachable_ms = ok false := by
    rw [elapsed_spec, decide_eq_false hel]
  unfold discovery.Link.neighbour_timer
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlive])), hrc, hel_f, Std.bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]

/-- The check at the start of `sending6`'s stale step: a `Reachable` entry that asks for no
solicitation runs its own timer first. -/
private theorem sending6_timer_step (s1 : ArrayLink) (n : nd.Neighbour6) (now : U64)
    (hwn : n.entry.reach = .Reachable → n.want_ns = .Nothing) {α : Type}
    (K : ArrayLink → Result α) :
    (do
      let (r, b2) ←
        match n.entry.reach with
        | nd.Reach.Incomplete => ok (nd.Reach.Incomplete, false)
        | nd.Reach.Reachable => ok (nd.Reach.Reachable, true)
        | nd.Reach.Stale => ok (nd.Reach.Stale, false)
        | nd.Reach.Delay => ok (nd.Reach.Delay, false)
        | nd.Reach.Probe => ok (nd.Reach.Probe, false)
      let (s1', b3) ←
        match n.want_ns with
        | nd.Solicit.Nothing => ok (nd.Solicit.Nothing, true)
        | nd.Solicit.Multicast => ok (nd.Solicit.Multicast, false)
        | nd.Solicit.Unicast => ok (nd.Solicit.Unicast, false)
      let self2 ←
        if b2 && b3
        then
          discovery.Link.neighbour_timer Mem s1 now
            { n with entry := { n.entry with reach := r }, want_ns := s1' }
        else ok s1
      K self2) =
    (if n.entry.reach = .Reachable then
      (do let self2 ← discovery.Link.neighbour_timer Mem s1 now n; K self2)
     else K s1) := by
  rcases n with ⟨a, ⟨rc, lk, rt⟩, sn, dl, st, fl, wn, ln⟩
  cases rc <;> cases wn <;> simp_all [Std.bind_ok]

/-- Helper for step 1 of `sending6_spec`: optional `set_dest` update plus `missedAt`. -/
private theorem sending6_dest_step {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address destination : U128) (haddr_nz : address ≠ 0#u128) :
    ∃ s1 es_pre q1 m q_d d1,
      (if ((¬ decide (address.val / 2 ^ 120 = 0xff)) && (¬ decide (destination.val / 2 ^ 120 = 0xff))) &&
          (destination != 0#u128)
       then do let n ← nd.Nd.set_dest Mem s.nd destination address; ok { s with nd := n }
       else ok s) = ok s1 ∧
      s1 = { s with nd := { s.nd with dests := s1.nd.dests, dest_next := s1.nd.dest_next } } ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre q1 ∧
      (∀ e ∈ es_pre, SilentAt c s.now.val e) ∧
      q1 = { q with nd := { q.nd with dest := q1.nd.dest } } ∧
      _root_.Link.Calls.missedAt c q1.nd s.now.val m ∧
      (let qt := { q1 with nd := { q1.nd with missedDeadline := m } }
       q_d = if _root_.Link.Nd.isMulticast (ip6Of address) ||
           _root_.Link.Nd.isMulticast (ip6Of destination) ||
           _root_.Link.Nd.isUnspecified (ip6Of destination) then qt
         else { qt with nd := { qt.nd with dest := qt.nd.dest.sent (ip6Of destination) (ip6Of address) } }) ∧
      q_d.nd.cache = q1.nd.cache ∧
      q_d.nd.missedDeadline = m ∧
      _root_.Link.Calls.missedAt c q_d.nd s1.now.val m ∧
      StateInv c s1 q_d ∧
      StateInv c s1 { q1 with nd := { q1.nd with dest := d1 } } ∧
      q_d = { q1 with nd := { q1.nd with dest := d1, missedDeadline := m } } ∧
      (if _root_.Link.Nd.isMulticast (ip6Of address) || _root_.Link.Nd.isMulticast (ip6Of destination) ||
          _root_.Link.Nd.isUnspecified (ip6Of destination) then q1
        else { q1 with nd := { q1.nd with dest := q1.nd.dest.sent (ip6Of destination) (ip6Of address) } }) =
        { q1 with nd := { q1.nd with dest := d1 } } := by
  obtain ⟨_, hmc_a_eq⟩ := is_multicast_spec address
  obtain ⟨_, hmc_d_eq⟩ := is_multicast_spec destination
  have h1 : ∃ s1 es_pre q1,
      (if ((¬ decide (address.val / 2 ^ 120 = 0xff)) && (¬ decide (destination.val / 2 ^ 120 = 0xff))) &&
          (destination != 0#u128)
       then do let n ← nd.Nd.set_dest Mem s.nd destination address; ok { s with nd := n }
       else ok s) = ok s1 ∧
      s1 = { s with nd := { s.nd with dests := s1.nd.dests, dest_next := s1.nd.dest_next } } ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre q1 ∧
      (∀ e ∈ es_pre, SilentAt c s.now.val e) ∧
      q1 = { q with nd := { q.nd with dest := q1.nd.dest } } ∧
      StateInv c s1
        (if _root_.Link.Nd.isMulticast (ip6Of address) ||
            _root_.Link.Nd.isMulticast (ip6Of destination) ||
            _root_.Link.Nd.isUnspecified (ip6Of destination) then q1
         else { q1 with nd := { q1.nd with dest := q1.nd.dest.sent (ip6Of destination) (ip6Of address) } }) := by
    by_cases hcond : address.val / 2 ^ 120 ≠ 0xff ∧ destination.val / 2 ^ 120 ≠ 0xff ∧ destination ≠ 0#u128
    · obtain ⟨hanm, hdnm, hdnz⟩ := hcond
      obtain ⟨nd1, es_pre, q1, hset, hnd1_eq, hruns_pre, hsil_pre, hq1_eq, hinv1⟩ :=
        set_dest_spec inv destination address hdnz hdnm haddr_nz hanm
      have hc_t : (((¬ decide (address.val / 2 ^ 120 = 0xff)) && (¬ decide (destination.val / 2 ^ 120 = 0xff))) &&
          (destination != 0#u128)) = true := by
        rw [decide_eq_false hanm, decide_eq_false hdnm, bne_iff_ne.mpr hdnz]; decide
      have hflag_f : (_root_.Link.Nd.isMulticast (ip6Of address) ||
          _root_.Link.Nd.isMulticast (ip6Of destination) ||
          _root_.Link.Nd.isUnspecified (ip6Of destination)) = false := by
        rw [← hmc_a_eq, ← hmc_d_eq, decide_eq_false hanm, decide_eq_false hdnm]
        have hu : _root_.Link.Nd.isUnspecified (ip6Of destination) = false := by
          cases hu' : _root_.Link.Nd.isUnspecified (ip6Of destination)
          · rfl
          · exact absurd ((isUnspecified_ip6Of_iff destination).mp hu') hdnz
        rw [hu]; decide
      refine ⟨{ s with nd := nd1 }, es_pre, q1, ?_, ?_, hruns_pre, hsil_pre, hq1_eq, ?_⟩
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc_t), hset, Std.bind_ok]
      · rw [hnd1_eq]
      · rw [hflag_f]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv1
    · have hc_f : ¬ ((((¬ decide (address.val / 2 ^ 120 = 0xff)) && (¬ decide (destination.val / 2 ^ 120 = 0xff))) &&
          (destination != 0#u128)) = true) := by
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
        exact hcond ⟨h.1.1, h.1.2, h.2⟩
      have hflag_t : (_root_.Link.Nd.isMulticast (ip6Of address) ||
          _root_.Link.Nd.isMulticast (ip6Of destination) ||
          _root_.Link.Nd.isUnspecified (ip6Of destination)) = true := by
        rw [← hmc_a_eq, ← hmc_d_eq]
        by_cases ha : address.val / 2 ^ 120 = 0xff
        · rw [decide_eq_true ha]; simp
        · by_cases hd : destination.val / 2 ^ 120 = 0xff
          · rw [decide_eq_true hd]; simp
          · have hdz : destination = 0#u128 := by by_contra h; exact hcond ⟨ha, hd, h⟩
            have hu : _root_.Link.Nd.isUnspecified (ip6Of destination) = true :=
              (isUnspecified_ip6Of_iff destination).mpr hdz
            rw [hu]; simp
      refine ⟨s, [], q, ?_, rfl, .nil rfl, by simp, rfl, ?_⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc_f)]
      · rw [hflag_t]; simp only [↓reduceIte]; exact inv
  obtain ⟨s1, es_pre, q1, hs1_exec, hs1_eq, hruns_pre, hsil_pre, hq1_eq, hinv1⟩ := h1
  obtain ⟨m, hm1⟩ := _root_.Link.Calls.exists_missedAt c q1.nd s.now.val
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  cases hfl : (_root_.Link.Nd.isMulticast (ip6Of address) ||
      _root_.Link.Nd.isMulticast (ip6Of destination) ||
      _root_.Link.Nd.isUnspecified (ip6Of destination)) with
  | true =>
    rw [hfl] at hinv1; simp only [↓reduceIte] at hinv1
    let q_d := { q1 with nd := { q1.nd with missedDeadline := m } }
    have hinv_qd : StateInv c s1 q_d := hinv1.with_missedDeadline m (fun h => hm1.mpr (Or.inl h))
    have hm_qd : _root_.Link.Calls.missedAt c q_d.nd s1.now.val m := by
      rw [hs1_now]; exact ⟨fun h => Or.inl h, fun h => h.elim id (fun hov => hm1.mpr (Or.inr hov))⟩
    refine ⟨s1, es_pre, q1, m, q_d, q1.nd.dest, hs1_exec, hs1_eq, hruns_pre, hsil_pre, hq1_eq, hm1, rfl, rfl, rfl, hm_qd, hinv_qd, hinv1, rfl, rfl⟩
  | false =>
    rw [hfl] at hinv1; simp only [Bool.false_eq_true, ↓reduceIte] at hinv1
    let q_base := { q1 with nd := { q1.nd with dest := q1.nd.dest.sent (ip6Of destination) (ip6Of address) } }
    let q_d := { q_base with nd := { q_base.nd with missedDeadline := m } }
    have hinv_qd : StateInv c s1 q_d := hinv1.with_missedDeadline m (fun h => hm1.mpr (Or.inl h))
    have hm_qd : _root_.Link.Calls.missedAt c q_d.nd s1.now.val m := by
      rw [hs1_now]; exact ⟨fun h => Or.inl h, fun h => h.elim id (fun hov => hm1.mpr (Or.inr hov))⟩
    refine ⟨s1, es_pre, q1, m, q_d, q_base.nd.dest, hs1_exec, hs1_eq, hruns_pre, hsil_pre, hq1_eq, hm1, rfl, rfl, rfl, hm_qd, hinv_qd, hinv1, rfl, rfl⟩

/-- The second half of `sending6`, from the neighbor's slot `pl` on. -/
private def sending6Tail (now : U64) (address : U128) (pl : Usize) (sx : ArrayLink) :
    Result ArrayLink := do
  let s2 ← Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref sx.nd.cache
  let n1 ← Slice.index_usize s2 pl
  let (r1, b4) ←
    match n1.entry.reach with
    | nd.Reach.Incomplete => ok (nd.Reach.Incomplete, false)
    | nd.Reach.Reachable => ok (nd.Reach.Reachable, false)
    | nd.Reach.Stale => ok (nd.Reach.Stale, true)
    | nd.Reach.Delay => ok (nd.Reach.Delay, false)
    | nd.Reach.Probe => ok (nd.Reach.Probe, false)
  if b4
  then
    do
    let (after1, actions) ←
      nd.nud_step (some { n1.entry with reach := r1 }) (nd.Event.Send n1.entry.router)
    discovery.Link.apply6 Mem sx now address after1 actions discovery.Confirmed.No
  else ok sx

/-- `sending6Tail`: a `Stale` entry in slot `pl` moves to `Delay`, any other is left as it is. -/
private theorem sending6_tail (sx : ArrayLink) (pl : Usize) (hpl : pl.val < 8)
    (nbx : nd.Neighbour6) (now : U64) (address : U128)
    (hnbx : sx.nd.cache.val[pl.val]? = some nbx) :
    sending6Tail now address pl sx =
    (if nbx.entry.reach = .Stale then
      discovery.Link.apply6 Mem sx now address (some { nbx.entry with reach := .Delay })
        nd.NO_ACTIONS discovery.Confirmed.No
     else ok sx) := by
  obtain ⟨nb0, hnb0, hnb0v⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec sx.nd.cache.to_slice pl
      (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl))
  have hnb0_eq : nb0 = nbx := by
    have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl : pl.val < sx.nd.cache.val.length)
    rw [hnbx] at h; simp only [Array.val_to_slice] at hnb0v; rw [hnb0v]; exact Option.some.inj h.symm
  rw [hnb0_eq] at hnb0
  unfold sending6Tail
  rw [mem_cache_ref, Std.bind_ok, hnb0, Std.bind_ok]
  cases hrc : nbx.entry.reach with
  | Stale =>
    have hrec : { nbx.entry with reach := nd.Reach.Stale } = nbx.entry := by
      cases hne_e : nbx.entry; rw [hne_e] at hrc; dsimp only at hrc ⊢; subst hrc; rfl
    simp only [hrc, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, hrec, nud_step_send_stale nbx.entry hrc]
  | Incomplete | Reachable | Delay | Probe =>
    simp only [hrc, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]

/-- Core spec for `discovery.Link.sending6`: updates the destination cache (emitting an optional
silent `.collectDest` step BEFORE `Step.send6`); when the next-hop entry is `Reachable` and its
ReachableTime has run out (RFC 4861 7.3.3: the change to `Stale` may wait for the send, not past
it) first runs that entry's timer, the log's `.nud … .reachableTimeout`; and when the entry is
then `Stale`, advances it to `Delay` via `apply6_spec`. -/
theorem sending6_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address destination : U128)
    (haddr_nz : address ≠ 0#u128)
    (hstale_active : ∀ nb ∈ s.nd.cache.val, nb.address = address →
      (nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) →
      activeCount s.nd.cache.val + 1 < 8 ∧ address ≠ 1#u128) :
    ∃ s' es_pre q1 m es_post q',
      discovery.Link.sending6 Mem s s.now address destination = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre q1 ∧
      (∀ e ∈ es_pre, SilentAt c s.now.val e) ∧
      q1.arp.clock = q.arp.clock ∧
      Sending6Pre q q1 (ip6Of address) s.now.val ∧
      _root_.Link.Calls.missedAt c q1.nd s.now.val m ∧
      (let qt := { q1 with nd := { q1.nd with missedDeadline := m } }
       let q_d := if _root_.Link.Nd.isMulticast (ip6Of address) ||
           _root_.Link.Nd.isMulticast (ip6Of destination) ||
           _root_.Link.Nd.isUnspecified (ip6Of destination) then qt
         else { qt with nd := { qt.nd with dest := qt.nd.dest.sent (ip6Of destination) (ip6Of address) } }
       let q_send :=
         if _root_.Link.Nd.isMulticast (ip6Of address) then q_d
         else match q1.nd.cache (ip6Of address) with
           | some en =>
               if en.reach ≠ .incomplete then
                 let r := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
                 { q_d with nd := (q_d.nd.setEntry s.now.val (ip6Of address) r.1 false).act (ip6Of address) r.2 }
               else q_d
           | none => q_d
       Machines.Rfc.Runs (fun x => x = q_send) (_root_.Link.Calls.Step c) es_post q' ∧
       (∀ e ∈ es_post, SilentAt c s.now.val e) ∧
       StateInv c s' q') := by
  obtain ⟨hmc_a, _⟩ := is_multicast_spec address
  obtain ⟨hmc_d, _⟩ := is_multicast_spec destination
  obtain ⟨s1, es_pre, q1, m, q_d, d1, hs1_exec, hs1_eq, hruns_pre, hsil_pre, hq1_eq, hm1,
    hqd_def, hqd_cache, hmd_qd, hm_qd', hinv_qd, hinv1d, hqd_d1, hflag_d1⟩ :=
    sending6_dest_step inv address destination haddr_nz
  have hs1_cache : s1.nd.cache = s.nd.cache := by rw [hs1_eq]
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  obtain ⟨pl, hpl, hpl_le, hpl_hz, hpl_lt, hpl_ne⟩ := place_spec s1.nd address
  have hq1_cache : q1.nd.cache = q.nd.cache := by rw [hq1_eq]
  have hpre_same : (∀ e', q1.nd.cache (ip6Of address) = some e' → e'.reach = .reachable →
        s.now.val < q1.nd.since (ip6Of address) + q1.nd.vars.reachableTime) →
      Sending6Pre q q1 (ip6Of address) s.now.val := by
    intro hfresh
    refine ⟨by rw [hq1_eq], by rw [hq1_eq],
      fun e he => ⟨e, by rw [hq1_cache]; exact he, rfl, Iff.rfl⟩, hfresh⟩
  have hclk_same : q1.arp.clock = q.arp.clock := by rw [hq1_eq]
  by_cases hpl8 : pl = 8#usize
  · have hq1_none : q1.nd.cache (ip6Of address) = none := by
      rw [← hqd_cache]
      refine cache_none_of_absent hinv_qd address fun nb hnb => ?_
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
      have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
      exact hpl_ne haddr_nz j (by rw [hpl8]; exact hj8) _ (List.getElem?_eq_getElem hj)
    have hsend_exec : discovery.Link.sending6 Mem s s.now address destination = ok s1 := by
      unfold discovery.Link.sending6
      rw [hmc_a, Std.bind_ok, hmc_d, Std.bind_ok, hs1_exec, Std.bind_ok, hpl, Std.bind_ok, cache_len_eq, Std.bind_ok,
          ite_eq_left_of_eq_true _ _ (eq_true hpl8)]
    refine ⟨s1, es_pre, q1, m, [], q_d, hsend_exec, hruns_pre, hsil_pre, hclk_same,
      hpre_same (fun e' he' _ => by rw [hq1_none] at he'; cases he'), hm1, ?_⟩
    dsimp only; rw [← hqd_def, hq1_none]
    split_ifs <;> exact ⟨.nil rfl, by simp, hinv_qd⟩
  · have hpl_lt8 : pl.val < 8 := by
      have hne8 : pl.val ≠ 8 := fun e => hpl8 (UScalar.eq_of_val_eq (by simpa using e))
      omega
    obtain ⟨_, nb, hnb_get, hnb_addr⟩ := hpl_lt hpl_lt8
    have hnb_mem_s1 : nb ∈ s1.nd.cache.val := List.mem_of_getElem? hnb_get
    have hnb_mem_s : nb ∈ s.nd.cache.val := by rwa [← hs1_cache]
    have hnz_nb : nb.address ≠ 0#u128 := hnb_addr ▸ haddr_nz
    have haddr_nm : address.val / 2 ^ 120 ≠ 0xff :=
      hnb_addr ▸ hinv_qd.cache_nonmcast nb hnb_mem_s1 hnz_nb
    have hmc_f : _root_.Link.Nd.isMulticast (ip6Of address) = false := isMulticast_ip6Of_false address haddr_nm
    have hq1_view : q1.nd.cache (ip6Of address) = if nb.failed then none else some (readEntry nb.entry) := by
      rw [← hqd_cache, ← hnb_addr]; exact cache_of_mem hinv_qd hnb_mem_s1 hnz_nb
    have hq1_some : nb.failed = false → q1.nd.cache (ip6Of address) = some (readEntry nb.entry) :=
      fun h => by rw [hq1_view, h]; rfl
    have hnb_cf := hinv_qd.cache_fields nb hnb_mem_s1 hnz_nb
    have hwn_nb : nb.entry.reach = .Reachable → nb.want_ns = .Nothing := by
      intro hre
      by_contra hne
      rcases (hnb_cf.2.2.2.2.2.2.1 hne).2 with h | h <;> rw [hre] at h <;> cases h
    have hbody : discovery.Link.sending6 Mem s s.now address destination =
        (if nb.entry.reach = .Reachable then
          (do let self2 ← discovery.Link.neighbour_timer Mem s1 s.now nb
              sending6Tail s.now address pl self2)
         else sending6Tail s.now address pl s1) := by
      obtain ⟨nb0, hnb0, hnb0v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s1.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl_lt8))
      have hnb0_eq : nb0 = nb := by
        have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl_lt8 : pl.val < s1.nd.cache.val.length)
        rw [hnb_get] at h; simp only [Array.val_to_slice] at hnb0v; rw [hnb0v]; exact Option.some.inj h.symm
      rw [hnb0_eq] at hnb0
      unfold discovery.Link.sending6
      rw [hmc_a, Std.bind_ok, hmc_d, Std.bind_ok, hs1_exec, Std.bind_ok, hpl, Std.bind_ok, cache_len_eq, Std.bind_ok,
          ite_eq_right_of_eq_false _ _ (eq_false hpl8), mem_cache_ref, Std.bind_ok, hnb0, Std.bind_ok]
      exact sending6_timer_step s1 nb s.now hwn_nb (sending6Tail s.now address pl)
    have hreach_reachable : (readEntry nb.entry).reach = .reachable ↔ nb.entry.reach = .Reachable := by
      cases h : nb.entry.reach <;> simp [readEntry, readReach, h]
    by_cases haged : nb.entry.reach = .Reachable ∧ nb.since.val + s1.nd.reachable_ms.val ≤ s.now.val
    · -- RFC 4861 7.3.3: the entry's ReachableTime has run out. Its timer runs first.
      obtain ⟨hre, hel⟩ := haged
      have hel' : nb.since.val + s1.nd.reachable_ms.val ≤ s1.now.val := by rwa [hs1_now]
      obtain ⟨s2, es_nt, q2s, nb2, hnt_exec, hruns_nt, hsil_nt, hshape_nt, hs2_eq, -, hcache2, hnb2_addr,
          hnb2_entry, hinv2⟩ :=
        neighbour_timer_aged_spec hinv1d pl hpl_lt8 nb hnb_get hnz_nb hre hel'
      have hs2_now : s2.now = s.now := by rw [hs2_eq, hs1_eq]
      have hsil_nt' : ∀ e ∈ es_nt, SilentAt c s.now.val e := fun e he => hs1_now ▸ hsil_nt e he
      have hnt_exec' : discovery.Link.neighbour_timer Mem s1 s.now nb = ok s2 := by
        rw [← hs1_now]; exact hnt_exec
      have hdest_nt : q2s.nd.dest = d1 := runs_dest_eq hshape_nt hruns_nt
      obtain ⟨X, hX⟩ : ∃ X : _root_.Link.Calls.State, X = withDest q2s q1.nd.dest := ⟨_, rfl⟩
      have hruns_q1 : Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es_nt X := by
        have h := runs_withDest (q := withDest q1 d1) q1.nd.dest hshape_nt hruns_nt
        rw [hX]; exact h
      have hrc2 : nb2.entry.reach = .Stale := by rw [hnb2_entry]
      have hn2 : s2.nd.cache.val[pl.val]? = some nb2 := by
        rw [hcache2]; exact List.getElem?_set_self (by rw [cache_len_8]; exact hpl_lt8)
      have hnz2 : nb2.address ≠ 0#u128 := hnb2_addr ▸ hnz_nb
      have hq2c : q2s.nd.cache (ip6Of address) = some (readEntry nb2.entry) := by
        have h := neighbour_cache_read hinv2 pl hpl_lt8 nb2 hn2 hnz2
          (live_of_not_incomplete hinv2 (List.mem_of_getElem? hn2) hnz2 (by rw [hrc2]; decide))
        rw [hnb2_addr, hnb_addr] at h
        exact h
      have hq2cX : X.nd.cache (ip6Of address) = some (readEntry nb2.entry) := by rw [hX]; exact hq2c
      have hq_hop : q.nd.cache (ip6Of address) = some (readEntry nb.entry) := by
        have h := neighbour_cache_read inv pl hpl_lt8 nb (by rw [← hs1_cache]; exact hnb_get) hnz_nb
          (live_of_not_incomplete inv hnb_mem_s hnz_nb (by rw [hre]; decide))
        rw [hnb_addr] at h
        exact h
      have hact_s2 : activeCount s2.nd.cache.val = activeCount s.nd.cache.val := by
        rw [hcache2, ← hs1_cache]
        have h1 := activeCount_set s1.nd.cache.val pl.val nb2 (by rw [cache_len_8]; exact hpl_lt8)
        have hnb_el : s1.nd.cache.val[pl.val]'(by rw [cache_len_8]; exact hpl_lt8) = nb := by
          have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl_lt8 : pl.val < s1.nd.cache.val.length)
          rw [hnb_get] at h; exact Option.some.inj h.symm
        rw [hnb_el] at h1
        dsimp only at h1
        simp only [hre, hnb2_entry] at h1
        simp at h1
        omega
      obtain ⟨hact_b, haddr_ne1⟩ := hstale_active nb hnb_mem_s hnb_addr (Or.inr hre)
      obtain ⟨m2, hm2⟩ := _root_.Link.Calls.exists_missedAt c X.nd s.now.val
      have hm2s : _root_.Link.Calls.missedAt c q2s.nd s.now.val m2 := by
        rw [hX] at hm2; exact hm2
      let q_dD : _root_.Link.Calls.State :=
        { q2s with nd := { q2s.nd with missedDeadline := m2 } }
      have hinv_qdD : StateInv c s2 q_dD := hinv2.with_missedDeadline m2 (fun h => hm2s.mpr (Or.inl h))
      have hm_qdD : _root_.Link.Calls.missedAt c q_dD.nd s2.now.val m2 := by
        rw [hs2_now]; exact ⟨fun h => Or.inl h, fun h => h.elim id (fun hov => hm2s.mpr (Or.inr hov))⟩
      obtain ⟨s', es_post, q', happly, hrest⟩ :=
        sending6_stale_helper hinv_qdD address nb2 m2 haddr_nz haddr_nm haddr_ne1
          (by rw [hact_s2]; exact hact_b) ⟨List.mem_of_getElem? hn2, hnb2_addr.trans hnb_addr⟩ hrc2 rfl hm_qdD
      have hsend_exec : discovery.Link.sending6 Mem s s.now address destination = ok s' := by
        rw [hbody, ite_eq_left hre, hnt_exec', Std.bind_ok,
          sending6_tail s2 pl hpl_lt8 nb2 s.now address hn2, ite_eq_left hrc2]
        rwa [hs2_now] at happly
      have hvars_s2 : s2.nd.link_mtu = s.nd.link_mtu ∧ s2.nd.cur_hop_limit = s.nd.cur_hop_limit ∧
          s2.nd.base_reachable_ms = s.nd.base_reachable_ms ∧ s2.nd.reachable_ms = s.nd.reachable_ms ∧
          s2.nd.retrans_ms = s.nd.retrans_ms := by
        rw [hs2_eq, hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hqd_spec : (if _root_.Link.Nd.isMulticast (ip6Of address) ||
              _root_.Link.Nd.isMulticast (ip6Of destination) ||
              _root_.Link.Nd.isUnspecified (ip6Of destination) then
            { X with nd := { X.nd with missedDeadline := m2 } }
          else
            { { X with nd := { X.nd with missedDeadline := m2 } } with
              nd := { { X with nd := { X.nd with missedDeadline := m2 } }.nd with
                dest := { X with nd := { X.nd with missedDeadline := m2 } }.nd.dest.sent
                  (ip6Of destination) (ip6Of address) } }) =
          q_dD := by
        have hd := congrArg (fun x => x.nd.dest) hflag_d1
        rw [hX]
        cases hfl : (_root_.Link.Nd.isMulticast (ip6Of address) ||
            _root_.Link.Nd.isMulticast (ip6Of destination) ||
            _root_.Link.Nd.isUnspecified (ip6Of destination))
        · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hd ⊢
          dsimp only [q_dD, withDest] at hd ⊢
          rw [hd, ← hdest_nt]
        · simp only [hfl, ↓reduceIte] at hd ⊢
          dsimp only [q_dD, withDest] at hd ⊢
          rw [hd, ← hdest_nt]
      refine ⟨s', es_pre ++ es_nt, X, m2, es_post, q', hsend_exec,
        runs_append hruns_pre hruns_q1, silentAt_append hsil_pre hsil_nt', ?_, ?_, hm2, ?_⟩
      · rw [hX]
        show q2s.arp.clock = q.arp.clock
        rw [hinv2.clock_eq, inv.clock_eq, hs2_now]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hX]
          show q2s.nd.vars = q.nd.vars
          rw [hinv2.vars_eq, inv.vars_eq, hvars_s2.1, hvars_s2.2.1, hvars_s2.2.2.1, hvars_s2.2.2.2.1,
            hvars_s2.2.2.2.2]
        · rw [hX]
          show q2s.nd.ipv6Disabled = q.nd.ipv6Disabled
          rw [hinv2.ipv6_enabled, inv.ipv6_enabled]
        · intro e he
          rw [hq_hop] at he; cases he
          refine ⟨readEntry nb2.entry, hq2cX, ?_, ?_⟩
          · simp [readEntry, hnb2_entry, hre]
          · simp [readEntry, readReach, hnb2_entry, hre]
        · intro e' he' hre'
          rw [hq2cX] at he'; cases he'
          simp [readEntry, readReach, hnb2_entry] at hre'
      · dsimp only
        rw [hqd_spec]
        have hne_inc : (readEntry nb2.entry).reach ≠ .incomplete := by simp [readEntry, readReach, hrc2]
        simp only [hmc_f, Bool.false_eq_true, ↓reduceIte, hq2cX]
        rw [ite_eq_left hne_inc]
        simpa only [hs2_now] using hrest
    · -- The send finds the entry as it is: no timer runs, or it has not run out.
      have hidle : ∀ {α : Type} (K : ArrayLink → Result α),
          (if nb.entry.reach = .Reachable then
            (do let self2 ← discovery.Link.neighbour_timer Mem s1 s.now nb; K self2)
           else K s1) = K s1 := by
        intro α K
        by_cases hr : nb.entry.reach = .Reachable
        · have hel : ¬ (nb.since.val + s1.nd.reachable_ms.val ≤ s1.now.val) := by
            rw [hs1_now]; exact fun h => haged ⟨hr, h⟩
          have h := neighbour_timer_reachable_idle s1 nb
            (live_of_not_incomplete hinv_qd hnb_mem_s1 hnz_nb (by rw [hr]; decide)) hr hel
          rw [hs1_now] at h
          rw [ite_eq_left hr, h, Std.bind_ok]
        · rw [ite_eq_right hr]
      have hbody' := hbody
      have hfresh : ∀ e', q1.nd.cache (ip6Of address) = some e' → e'.reach = .reachable →
          s.now.val < q1.nd.since (ip6Of address) + q1.nd.vars.reachableTime := by
        intro e' he' hre'
        have hlive : nb.failed = false := by
          cases hbf : nb.failed
          · rfl
          · rw [hq1_view, hbf] at he'; simp at he'
        rw [hq1_some hlive] at he'; cases he'
        have hre := hreach_reachable.mp hre'
        have hnot : ¬ nb.since.val + s1.nd.reachable_ms.val ≤ s.now.val := fun h => haged ⟨hre, h⟩
        have hsince : nb.since.val = q1.nd.since (ip6Of address) := by
          have h := hnb_cf.1 hlive
          rw [hqd_d1] at h
          rw [hnb_addr] at h
          exact h
        have hvars1 : q1.nd.vars = ⟨s1.nd.link_mtu.val, s1.nd.cur_hop_limit.val,
            s1.nd.base_reachable_ms.val, s1.nd.reachable_ms.val, s1.nd.retrans_ms.val⟩ := by
          have h := hinv_qd.vars_eq
          rw [hqd_d1] at h
          exact h
        rw [← hsince, hvars1]
        simp only
        omega
      have hpre := hpre_same hfresh
      cases hrc : nb.entry.reach with
      | Stale =>
        obtain ⟨hact_b, haddr_ne1⟩ := hstale_active nb hnb_mem_s hnb_addr (Or.inl hrc)
        obtain ⟨s', es_post, q', happly, hrest⟩ :=
          sending6_stale_helper hinv_qd address nb m haddr_nz haddr_nm haddr_ne1
            (by rw [hs1_cache]; exact hact_b) ⟨hnb_mem_s1, hnb_addr⟩ hrc hmd_qd hm_qd'
        have hsend_exec : discovery.Link.sending6 Mem s s.now address destination = ok s' := by
          rw [hbody, hidle, sending6_tail s1 pl hpl_lt8 nb s.now address hnb_get, ite_eq_left hrc]
          rwa [hs1_now] at happly
        refine ⟨s', es_pre, q1, m, es_post, q', hsend_exec, hruns_pre, hsil_pre, hclk_same, hpre, hm1, ?_⟩
        dsimp only; rw [← hqd_def]
        have hne_inc : (readEntry nb.entry).reach ≠ .incomplete := by simp [readEntry, readReach, hrc]
        simp only [hmc_f, Bool.false_eq_true, ↓reduceIte,
          hq1_some (live_of_not_incomplete hinv_qd hnb_mem_s1 hnz_nb (by rw [hrc]; decide))]
        rw [ite_eq_left hne_inc]
        simpa only [hs1_now] using hrest
      | Incomplete | Reachable | Delay | Probe =>
        have hsend_exec : discovery.Link.sending6 Mem s s.now address destination = ok s1 := by
          rw [hbody, hidle, sending6_tail s1 pl hpl_lt8 nb s.now address hnb_get, ite_eq_right (by simp [hrc])]
        refine ⟨s1, es_pre, q1, m, [], q_d, hsend_exec, hruns_pre, hsil_pre, hclk_same, hpre, hm1, ?_⟩
        dsimp only; rw [← hqd_def]
        by_cases hbf : nb.failed = true
        · simp only [hmc_f, Bool.false_eq_true, ↓reduceIte, hq1_view, hbf]
          exact ⟨.nil rfl, by simp, hinv_qd⟩
        have hlive : nb.failed = false := by simpa using hbf
        simp only [hmc_f, Bool.false_eq_true, ↓reduceIte, hq1_some hlive]
        split_ifs with hne_inc
        · have hrc_en : (readEntry nb.entry).reach = .reachable ∨ (readEntry nb.entry).reach = .delay ∨ (readEntry nb.entry).reach = .probe := by
            simp [readEntry, readReach, hrc] at hne_inc ⊢
          rw [sending6_set_same hinv_qd address s.now.val (readEntry nb.entry) haddr_nz (by rw [hqd_cache]; exact hq1_some hlive) hrc_en]
          exact ⟨.nil rfl, by simp, hinv_qd⟩
        · exact ⟨.nil rfl, by simp, hinv_qd⟩

/-- Loop invariant for `Link.wrapping6_loop`: reads 16 big-endian bytes at `HEADER + 24 = 38`,
zero-padding any out-of-bounds indices. -/
theorem wrapping6_loop_spec (out : Slice U8) :
    ∀ (k : Nat) (i : Usize) (acc : U128),
      16 - i.val = k → i.val ≤ 16 → acc.val < 256 ^ i.val →
      ∃ r, Link.wrapping6_loop out acc i = ok r ∧
        r.val = acc.val * 256 ^ k +
          Wire.beNat ((List.range k).map fun j => out.val.getD (38 + i.val + j) 0#u8) := by
  intro k
  induction k with
  | zero =>
    intro i acc hk hi _
    have hi16 : i = 16#usize := UScalar.eq_of_val_eq (by have : (16#usize).val = 16 := rfl; omega)
    rw [hi16, Link.wrapping6_loop]; simp [Wire.beNat]
  | succ k ih =>
    intro i acc hk hi hacc
    have hilt : i < 16#usize := by scalar_tac
    have h14 : HEADER = 14#usize := by unfold HEADER; rfl
    have h38 : HEADER + 24#usize = ok 38#usize := by
      have hsp := Usize.add_spec (x := HEADER) (y := 24#usize) (by rw [h14]; scalar_tac)
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec hsp
      have : r = 38#usize := UScalar.eq_of_val_eq (by rw [hrv, h14]; rfl)
      rwa [this] at hr
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := 38#usize) (y := i) (by scalar_tac))
    have hat1v' : at1.val = 38 + i.val := by simpa using hat1v
    let bval := out.val.getD (38 + i.val) 0#u8
    have hbyte : (if at1 < Slice.len out then Slice.index_usize out at1 else ok 0#u8) = ok bval := by
      by_cases hlt : at1 < Slice.len out
      · have hlt_nat : 38 + i.val < out.val.length := by rw [← hat1v']; simpa [Slice.length] using hlt
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        obtain ⟨x, hx, hxv⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec out at1 (by simp [Slice.length]; rw [hat1v']; exact hlt_nat))
        rw [hx]; congr 1
        dsimp only [bval]; rw [LinkStationSend.getD_eq _ _ _ hlt_nat, hxv]; congr 1
      · have hge_nat : out.val.length ≤ 38 + i.val := by
          rw [← hat1v']; have h1 : ¬ (at1.val < out.val.length) := fun hc => hlt (by simpa [Slice.length] using hc); omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
        dsimp only [bval]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge_nat]
    have hshl : ∃ s1 : U128, acc <<< 8#i32 = ok s1 ∧ s1.val = acc.val * 256 := by
      obtain ⟨s1, hs1, hs1v, _⟩ := LinkStationSend.ok_of_spec
        (U128.ShiftLeft_IScalar_spec (x := acc) (y := 8#i32) (by decide) (by decide))
      refine ⟨s1, hs1, ?_⟩
      have hpow : acc.val * 256 < U128.size := by
        have h1 : 256 ^ i.val * 256 ≤ 256 ^ 16 := by
          have : i.val + 1 ≤ 16 := by omega
          calc 256 ^ i.val * 256 = 256 ^ (i.val + 1) := by rw [Nat.pow_succ]
            _ ≤ 256 ^ 16 := Nat.pow_le_pow_right (by omega) this
        have h2 : (256 : Nat) ^ 16 = U128.size := by
          simp [U128.size, UScalar.size, U128.numBits, UScalarTy.numBits]
        omega
      have hval : s1.val = (acc.val <<< 8) % U128.size := by
        simpa [U128.size, UScalar.size, UScalarTy.numBits] using hs1v
      rw [hval, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hpow]
    obtain ⟨s1, hs1, hs1v⟩ := hshl
    let b128 : U128 := UScalar.cast .U128 bval
    have hb128 : b128.val = bval.val := by
      rw [UScalar.cast_val_eq]
      have := bval.hBounds
      simp [U128.size, UScalar.size, UScalarTy.numBits] at this ⊢; omega
    have hor : (s1 ||| b128).val = acc.val * 256 + bval.val := by
      rw [UScalar.val_or, hs1v, hb128]
      have hlt : bval.val < 2 ^ 8 := bval.hBounds
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.shiftLeft_eq]
      exact (Nat.shiftLeft_add_eq_or_of_lt hlt acc.val).symm
    obtain ⟨i5, hi5, hi5v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi5v' : i5.val = i.val + 1 := by simpa using hi5v
    have hacc1 : (s1 ||| b128).val < 256 ^ i5.val := by
      rw [hor, hi5v', Nat.pow_succ]
      have hlt : bval.val < 256 := bval.hBounds
      have hmul : acc.val * 256 + 256 ≤ 256 ^ i.val * 256 := by
        have : acc.val + 1 ≤ 256 ^ i.val := by omega
        calc acc.val * 256 + 256 = (acc.val + 1) * 256 := by omega
          _ ≤ 256 ^ i.val * 256 := Nat.mul_le_mul_right 256 this
      omega
    obtain ⟨r, hr, hrv⟩ := ih i5 (s1 ||| b128) (by omega) (by omega) hacc1
    refine ⟨r, ?_, ?_⟩
    · rw [Link.wrapping6_loop]
      simp only [hilt, ↓reduceIte, h38, hat1, hbyte, hs1, lift, hi5, Std.bind_ok]
      exact hr
    · have hmap : ((List.range (k + 1)).map fun j => out.val.getD (38 + i.val + j) 0#u8) =
          bval :: ((List.range k).map fun j => out.val.getD (38 + i5.val + j) 0#u8) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons (by simp [bval]) ?_
        apply List.map_congr_left; intro j _
        simp only [Function.comp_apply, hi5v']; congr 1; omega
      rw [hmap, Wire.beNat_cons, hrv, hor, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ']
      rw [List.length_map, List.length_range, show k.succ = k + 1 from rfl]; omega

/-- `Link.wrapping6_loop out 0 0` extracts the IPv6 destination address at IPv6 header offset 24
(Ethernet frame offset 38), matching `ip6At ((out.val.drop 14).map ofWire) 24`. -/
theorem wrapping6_dst_spec (out : Slice U8) :
    ∃ dst, Link.wrapping6_loop out 0#u128 0#usize = ok dst ∧
      ip6Of dst = _root_.Link.Nd.ip6At ((out.val.drop 14).map _root_.Link.ofWire) 24 := by
  obtain ⟨r, hr, hrv⟩ := wrapping6_loop_spec out 16 0#usize 0#u128 rfl (by decide) (by decide)
  refine ⟨r, hr, ?_⟩
  simp only [show (0#u128).val = 0 from rfl, show (0#usize).val = 0 from rfl,
    Nat.zero_mul, Nat.zero_add, Nat.add_zero] at hrv
  let bs := (List.range 16).map fun j => out.val.getD (38 + j) 0#u8
  have hbytes : Wire.beBytes 16 r.val = bs := by
    rw [hrv]
    have h := Wire.beBytes_beNat bs
    have hl : bs.length = 16 := by simp [bs]
    rwa [hl] at h
  apply Vector.ext
  intro j hj
  have h1 : (ip6Of r)[j] = _root_.Link.ofWire (Wire.byte (r.val / 256 ^ (15 - j))) := by
    simpa [ip6Of, bytes16] using LinkNdHostRfc.addr_get r.val j hj
  rw [h1]
  have hget := Wire.beBytes_getElem? 16 r.val j hj
  rw [hbytes] at hget
  have hget2 : bs[j]? = some (out.val.getD (38 + j) 0#u8) := by
    simp only [bs, List.getElem?_map, List.getElem?_range hj, Option.map_some]
  rw [hget2] at hget
  have hbeq : Wire.byte (r.val / 256 ^ (15 - j)) = out.val.getD (38 + j) 0#u8 := Option.some.inj hget.symm
  rw [hbeq]
  simp only [_root_.Link.Nd.ip6At, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_drop, show 14 + (24 + j) = 38 + j by omega]
  cases out.val[38 + j]? with
  | none => rfl
  | some b => rfl

/-- Full spec for `Link.wrapping6`: advances the clock (emitting an optional silent `Step.tick`),
extracts the IPv6 destination address at frame offset 38, and invokes `sending6_spec`. -/
theorem wrapping6_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (now : U64) (hop : U128) (out : Slice U8)
    (hhop_nz : hop ≠ 0#u128)
    (hstale_active : ∀ nb ∈ s.nd.cache.val, nb.address = hop →
      (nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) →
      activeCount s.nd.cache.val + 1 < 8 ∧ hop ≠ 1#u128) :
    ∃ s' es_pre q1 m es_post q',
      Link.wrapping6 Mem s now hop out = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre q1 ∧
      (∀ e ∈ es_pre, SilentAt c (max s.now.val now.val) e) ∧
      q1.arp.clock = max s.now.val now.val ∧
      q1.nd.ipv6Disabled = false ∧
      Sending6Pre q q1 (ip6Of hop) (max s.now.val now.val) ∧
      _root_.Link.Calls.missedAt c q1.nd (max s.now.val now.val) m ∧
      (let dst := _root_.Link.Nd.ip6At ((out.val.drop 14).map _root_.Link.ofWire) 24
       let qt := { q1 with nd := { q1.nd with missedDeadline := m } }
       let q_d := if _root_.Link.Nd.isMulticast (ip6Of hop) ||
           _root_.Link.Nd.isMulticast dst || _root_.Link.Nd.isUnspecified dst then qt
         else { qt with nd := { qt.nd with dest := qt.nd.dest.sent dst (ip6Of hop) } }
       let q_send :=
         if _root_.Link.Nd.isMulticast (ip6Of hop) then q_d
         else match q1.nd.cache (ip6Of hop) with
           | some en =>
               if en.reach ≠ .incomplete then
                 let r := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
                 { q_d with nd := (q_d.nd.setEntry (max s.now.val now.val) (ip6Of hop) r.1 false).act (ip6Of hop) r.2 }
               else q_d
           | none => q_d
       Machines.Rfc.Runs (fun x => x = q_send) (_root_.Link.Calls.Step c) es_post q' ∧
       (∀ e ∈ es_post, SilentAt c (max s.now.val now.val) e) ∧
       StateInv c s' q') := by
  let s1 : ArrayLink := { s with now := if now > s.now then now else s.now }
  have hs1_adv : Link.advance Mem s now = ok s1 := advance_spec s now
  have hs1_now : s1.now.val = max s.now.val now.val := advance_now_val s now
  have htick : ∃ es_t q_t,
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_t q_t ∧
      (∀ e ∈ es_t, SilentAt c s1.now.val e) ∧
      q_t.arp.clock = s1.now.val ∧ q_t.nd.cache = q.nd.cache ∧ q_t.nd.vars = q.nd.vars ∧
      StateInv c s1 q_t := by
    by_cases hlt : now > s.now
    · obtain ⟨m0, hm0⟩ := _root_.Link.Calls.exists_missedAt c q.nd now.val
      have hle : q.arp.clock ≤ now.val := by rw [inv.clock_eq]; have : s.now.val < now.val := hlt; omega
      let q_t := { q.at now.val with nd := { q.nd with missedDeadline := m0 } }
      have hstep : _root_.Link.Calls.Step c q (.tick now.val) q_t := ⟨hle, m0, hm0, rfl⟩
      have hinv_t : StateInv c s1 q_t := by
        have hs1_eq : s1 = { s with now := now } := by dsimp only [s1]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        rw [hs1_eq]
        exact (inv.tick now (by have : s.now.val < now.val := hlt; omega)).with_missedDeadline m0
          (fun h => hm0.mpr (Or.inl h))
      have hs1_now' : s1.now.val = now.val := by
        have : s1.now = now := by dsimp only [s1]; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        rw [this]
      refine ⟨[.tick now.val], q_t, runs_single_step hstep, ?_, ?_, rfl, rfl, hinv_t⟩
      · intro e he; simp at he; subst he; exact ⟨rfl, rfl, rfl, rfl, Or.inr (congrArg some hs1_now'.symm)⟩
      · simp [q_t, _root_.Link.Calls.State.at, hs1_now']
    · have hs1_eq : s1 = s := by dsimp only [s1]; rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      exact ⟨[], q, .nil rfl, by simp, by rw [hs1_eq]; exact inv.clock_eq, rfl, rfl, hs1_eq ▸ inv⟩
  obtain ⟨es_t, q_t, hruns_t, hsil_t, hqt_clk, hqt_cache, hqt_vars, hinv_t⟩ := htick
  obtain ⟨dst, hdst_loop, hdst_eq⟩ := wrapping6_dst_spec out
  obtain ⟨s', es_pre, q1, m, es_post, q', hsend, hruns_pre, hsil_pre, hclk1, hpre1, hm1, hrest⟩ :=
    sending6_spec hinv_t hop dst hhop_nz hstale_active
  have hwrap : Link.wrapping6 Mem s now hop out = ok s' := by
    unfold Link.wrapping6
    rw [hs1_adv, Std.bind_ok, hdst_loop, Std.bind_ok]; exact hsend
  refine ⟨s', es_t ++ es_pre, q1, m, es_post, q', hwrap, runs_append hruns_t hruns_pre,
    fun e he => (List.mem_append.mp he).elim (fun h => hs1_now ▸ hsil_t e h) (fun h => hs1_now ▸ hsil_pre e h),
    hclk1.trans (hqt_clk.trans hs1_now),
    hpre1.2.1.trans hinv_t.ipv6_enabled,
    ⟨hpre1.1.trans hqt_vars, hpre1.2.1.trans (hinv_t.ipv6_enabled.trans inv.ipv6_enabled.symm),
      fun e he => hpre1.2.2.1 e (by rw [hqt_cache]; exact he), by rw [← hs1_now]; exact hpre1.2.2.2⟩,
    by rw [← hs1_now]; exact hm1, ?_⟩
  simpa only [hdst_eq, hs1_now] using hrest

/-- Loop invariant for `discovery.Link.withdraw_own_loop`: shifts `t[at+1 .. i)` left by 1 into
`t[at .. i-1)`, leaving indices `< at` and `≥ i` untouched. -/
theorem withdraw_own_loop_spec (t : Std.Array nd.Own 4#usize) (i : Usize) (hi : i.val ≤ 4) :
    ∀ (k : Nat) (at' : Usize) (cur : Std.Array nd.Own 4#usize),
      i.val - 1 - at'.val = k → at'.val < i.val →
      ∃ t', discovery.Link.withdraw_own_loop Mem cur i at' = ok t' ∧
        (∀ j < at'.val, t'.val[j]? = cur.val[j]?) ∧
        (∀ j, at'.val ≤ j → j + 1 < i.val → t'.val[j]? = cur.val[j + 1]?) ∧
        (∀ j, i.val ≤ j → j < 4 → t'.val[j]? = cur.val[j]?) := by
  intro k
  induction k with
  | zero =>
    intro at' cur hk hat
    have hi1 : at'.val + 1 = i.val := by omega
    obtain ⟨i1, hi1_eq, hi1_val⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hi1v : i1.val = at'.val + 1 := by simpa using hi1_val
    have hnlt : ¬ (i1 < i) := by
      intro hlt; have : i1.val < i.val := hlt; omega
    refine ⟨cur, ?_, fun _ _ => rfl, fun j hj1 hj2 => by omega, fun _ _ _ => rfl⟩
    rw [discovery.Link.withdraw_own_loop, hi1_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnlt)]
  | succ k ih =>
    intro at' cur hk hat
    have hi1_lt : at'.val + 1 < i.val := by omega
    obtain ⟨i1, hi1_eq, hi1_val⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hi1v : i1.val = at'.val + 1 := by simpa using hi1_val
    have hlt : i1 < i := by scalar_tac
    have hcur_len : cur.val.length = 4 := cur.property
    obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec cur.to_slice i1 (by simp [Slice.length, Array.val_to_slice, hcur_len]; omega))
    have hnxt_eq : cur.val[at'.val + 1]? = some nxt := by
      have h := List.getElem?_eq_getElem (by rw [hcur_len]; omega : at'.val + 1 < cur.val.length)
      simp only [Array.val_to_slice, hi1v] at hnxtv; rw [hnxtv]; exact h
    obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec cur.to_slice at' nxt (by simp [Slice.length, Array.val_to_slice, hcur_len]; omega))
    let cur1 : Std.Array nd.Own 4#usize := arrayMutBack cur sl2
    have hcur1_val : cur1.val = cur.val.set at'.val nxt := by
      have hb : sl2.val = cur.val.set at'.val nxt := by rw [hsl2v, slice_set_val, Array.val_to_slice]
      rw [arrayMutBack_val cur sl2 (by rw [hb, List.length_set, hcur_len]; rfl), hb]
    obtain ⟨t', ht', hpre, hmid, hpost⟩ := ih i1 cur1 (by omega) (by omega)
    refine ⟨t', ?_, ?_, ?_, ?_⟩
    · rw [discovery.Link.withdraw_own_loop, hi1_eq, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hlt),
          mem_own_ref, Std.bind_ok, hnxt, Std.bind_ok, mem_own_mut, array_as_mut_eq, Std.bind_ok]
      simp only [uncurry_apply_pair, hsl2, Std.bind_ok]; exact ht'
    · intro j hj
      rw [hpre j (by omega), hcur1_val, List.getElem?_set_ne (by omega)]
    · intro j hj1 hj2
      by_cases hjeq : j = at'.val
      · subst hjeq
        rw [hpre at'.val (by omega), hcur1_val, List.getElem?_set_self (by rw [hcur_len]; omega), hnxt_eq]
      · rw [hmid j (by omega) hj2, hcur1_val, List.getElem?_set_ne (by omega)]
    · intro j hj1 hj2
      rw [hpost j hj1 hj2, hcur1_val, List.getElem?_set_ne (by omega)]

/-- Helper: removing an element at `at < len` from a slice `l.take len` whose keys are `Nodup`
equals filtering out that key. -/
private theorem take_remove_at_eq_filter {α : Type} (key : α → U128) (l : List α)
    (len at_ : Nat) (a : U128) (hlen : len ≤ l.length) (hat : at_ < len)
    (hnodup : ((l.take len).map key).Nodup)
    (hget : l[at_]? = some (l[at_]'(by omega)))
    (hkey : key (l[at_]'(by omega)) = a) :
    l.take at_ ++ (l.take len).drop (at_ + 1) = (l.take len).filter (fun o => key o != a) := by
  have htl : (l.take len).length = len := by rw [List.length_take]; omega
  have hsplit : l.take len = l.take at_ ++ l[at_]'(by omega) :: (l.take len).drop (at_ + 1) := by
    have h1 : (l.take len).take at_ = l.take at_ := by rw [List.take_take, Nat.min_eq_left (by omega)]
    have h2 : (l.take len)[at_]'(by rw [htl]; exact hat) = l[at_]'(by omega) := List.getElem_take
    conv_lhs => rw [← List.take_append_drop at_ (l.take len), h1, List.drop_eq_getElem_cons (by rw [htl]; exact hat), h2]
  have hmap_nodup : ((l.take at_).map key ++ a :: ((l.take len).drop (at_ + 1)).map key).Nodup := by
    rw [← hkey, ← List.map_cons, ← List.map_append, ← hsplit]; exact hnodup
  have hnot_pre : ∀ x ∈ l.take at_, key x ≠ a := by
    intro x hx heq
    have hm := List.mem_map.mpr ⟨x, hx, heq⟩
    have hnd := (List.nodup_append.mp hmap_nodup).2.2 a hm a (List.mem_cons_self)
    exact hnd rfl
  have hnot_post : ∀ x ∈ (l.take len).drop (at_ + 1), key x ≠ a := by
    intro x hx heq
    have hm := List.mem_map.mpr ⟨x, hx, heq⟩
    have hnd := List.nodup_cons.mp (List.nodup_append.mp hmap_nodup).2.1
    exact hnd.1 hm
  conv_rhs => rw [hsplit, List.filter_append, List.filter_cons]
  have hf1 : (l.take at_).filter (fun o => key o != a) = l.take at_ :=
    List.filter_eq_self.mpr (fun x hx => by simp [hnot_pre x hx])
  have hf2 : ((l.take len).drop (at_ + 1)).filter (fun o => key o != a) = (l.take len).drop (at_ + 1) :=
    List.filter_eq_self.mpr (fun x hx => by simp [hnot_post x hx])
  simp [hf1, hf2, hkey]

/-- Pure spec for `discovery.Link.withdraw_own`: removes `address` from `s.nd.own` (if present),
recomputes `due := next_due`, and preserves `dueBound`. -/
theorem withdraw_own_pure (s : ArrayLink) (address : U128)
    (hlen : s.nd.own_len.val ≤ 4)
    (hnodup : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).Nodup) :
    ∃ s',
      discovery.Link.withdraw_own Mem s address = ok s' ∧
      s' = { s with
        nd := { s.nd with own := s'.nd.own, own_len := s'.nd.own_len, generation := s'.nd.generation }
        due := s'.due } ∧
      s'.nd.own_len.val = (if ∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some address
        then s.nd.own_len.val - 1 else s.nd.own_len.val) ∧
      s'.nd.own.val.take s'.nd.own_len.val = (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != address) ∧
      (dueBound s → dueBound s') := by
  obtain ⟨at0, hat0, hat0_le, hat0_ne, hat0_lt⟩ := own_place_spec s.nd address hlen
  have hown_len4 : s.nd.own.val.length = 4 := s.nd.own.property
  by_cases hat_eq : at0 = s.nd.own_len
  · have hnot_ex : ¬ ∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some address := by
      rintro ⟨i, hi, hget⟩
      exact hat0_ne i (by rw [hat_eq]; exact hi) hget
    have hfilt_id : (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != address) =
        s.nd.own.val.take s.nd.own_len.val := by
      rw [List.filter_eq_self]; intro o ho
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
      have hj_lt : j < s.nd.own_len.val := by rw [List.length_take] at hj; omega
      have hget : s.nd.own.val[j]? = some ((s.nd.own.val.take s.nd.own_len.val)[j]'hj) := by
        rw [← List.getElem?_take_of_lt hj_lt, List.getElem?_eq_getElem hj]
      have hne : ((s.nd.own.val.take s.nd.own_len.val)[j]'hj).address ≠ address := fun heq =>
        hat0_ne j (by rw [hat_eq]; exact hj_lt) (by rw [hget, Option.map_some, heq])
      exact bne_iff_ne.mpr hne
    refine ⟨s, ?_, rfl, by rw [ite_eq_right hnot_ex], hfilt_id.symm, id⟩
    unfold discovery.Link.withdraw_own
    rw [hat0, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hat_eq)]
  · have hat_lt : at0.val < s.nd.own_len.val := by
      have : at0.val ≠ s.nd.own_len.val := fun e => hat_eq (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨ofound, hof_get, hof_addr⟩ := hat0_lt hat_lt
    have hex : ∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some address :=
      ⟨at0.val, hat_lt, by rw [hof_get, Option.map_some, hof_addr]⟩
    obtain ⟨t, ht_exec, ht_pre, ht_mid, ht_post⟩ :=
      withdraw_own_loop_spec s.nd.own s.nd.own_len hlen (s.nd.own_len.val - 1 - at0.val) at0 s.nd.own rfl hat_lt
    obtain ⟨len1, hlen1, hlen1v⟩ := LinkStationSend.ok_of_spec
      (Usize.sub_spec (x := s.nd.own_len) (y := 1#usize) (by have h1 : (1#usize).val = 1 := rfl; omega))
    have hlen1v' : len1.val = s.nd.own_len.val - 1 := by
      have h1 : (1#usize).val = 1 := rfl; have := hlen1v.1; omega
    have ht_len4 : t.val.length = 4 := t.property
    obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec t.to_slice len1 nd.NO_OWN (by simp [Slice.length, Array.val_to_slice, ht_len4]; omega))
    let t1 : Std.Array nd.Own 4#usize := arrayMutBack t sl1
    have ht1_val : t1.val = t.val.set len1.val nd.NO_OWN := by
      have hb : sl1.val = t.val.set len1.val nd.NO_OWN := by rw [hsl1v, slice_set_val, Array.val_to_slice]
      rw [arrayMutBack_val t sl1 (by rw [hb, List.length_set, ht_len4]; rfl), hb]
    have ht1_take : t1.val.take len1.val = (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != address) := by
      have hlen_l : (t1.val.take len1.val).length = s.nd.own_len.val - 1 := by
        rw [List.length_take, ht1_val, List.length_set, ht_len4]; omega
      have hlen_r : (s.nd.own.val.take at0.val ++ (s.nd.own.val.take s.nd.own_len.val).drop (at0.val + 1)).length =
          s.nd.own_len.val - 1 := by
        rw [List.length_append, List.length_take, List.length_drop, List.length_take, hown_len4]; omega
      have h_eq_cat : t1.val.take len1.val = s.nd.own.val.take at0.val ++ (s.nd.own.val.take s.nd.own_len.val).drop (at0.val + 1) := by
        apply List.ext_getElem (by omega)
        intro j hj1 hj2
        have hjl : j < len1.val := by rw [hlen_l] at hj1; omega
        have hget_l : (t1.val.take len1.val)[j]? = t.val[j]? := by
          rw [List.getElem?_take_of_lt hjl, ht1_val, List.getElem?_set_ne (by omega)]
        by_cases hja : j < at0.val
        · have hget_r : (s.nd.own.val.take at0.val ++ (s.nd.own.val.take s.nd.own_len.val).drop (at0.val + 1))[j]? =
              s.nd.own.val[j]? := by
            have htk : (s.nd.own.val.take at0.val).length = at0.val := by rw [List.length_take, hown_len4]; omega
            rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hja]
          have heq_opt : (t1.val.take len1.val)[j]? =
              (s.nd.own.val.take at0.val ++ (s.nd.own.val.take s.nd.own_len.val).drop (at0.val + 1))[j]? := by
            rw [hget_l, ht_pre j hja, hget_r]
          rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at heq_opt
          exact Option.some.inj heq_opt
        · have hget_r : (s.nd.own.val.take at0.val ++ (s.nd.own.val.take s.nd.own_len.val).drop (at0.val + 1))[j]? =
              s.nd.own.val[j + 1]? := by
            have htk : (s.nd.own.val.take at0.val).length = at0.val := by rw [List.length_take, hown_len4]; omega
            rw [List.getElem?_append_right (by omega), htk, List.getElem?_drop,
                List.getElem?_take_of_lt (by omega), show at0.val + 1 + (j - at0.val) = j + 1 by omega]
          have heq_opt : (t1.val.take len1.val)[j]? =
              (s.nd.own.val.take at0.val ++ (s.nd.own.val.take s.nd.own_len.val).drop (at0.val + 1))[j]? := by
            rw [hget_l, ht_mid j (by omega) (by omega), hget_r]
          rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at heq_opt
          exact Option.some.inj heq_opt
      rw [h_eq_cat]
      have hget_at : s.nd.own.val[at0.val]? = some (s.nd.own.val[at0.val]'(by rw [hown_len4]; omega)) :=
        List.getElem?_eq_getElem (by rw [hown_len4]; omega)
      have hkey_at : (s.nd.own.val[at0.val]'(by rw [hown_len4]; omega)).address = address := by
        rw [hof_get] at hget_at; cases hget_at; exact hof_addr
      exact take_remove_at_eq_filter nd.Own.address s.nd.own.val s.nd.own_len.val at0.val address
        (by rw [hown_len4]; exact hlen) hat_lt hnodup hget_at hkey_at
    let gen1 := core.num.U64.wrapping_add s.nd.generation 1#u64
    let s2_pre : ArrayLink := { s with nd := { s.nd with own := t1, own_len := len1, generation := gen1 } }
    obtain ⟨d2, hd2, hd2_bound, _⟩ := next_due_spec s2_pre (by change len1.val ≤ 4; omega)
    let s' : ArrayLink := { s2_pre with due := d2 }
    refine ⟨s', ?_, rfl, by rw [ite_eq_left hex]; exact hlen1v', ht1_take, fun _ => hd2_bound⟩
    unfold discovery.Link.withdraw_own
    rw [hat0, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hat_eq),
        ht_exec, Std.bind_ok, hlen1, Std.bind_ok, mem_own_mut, array_as_mut_eq, Std.bind_ok]
    simp only [uncurry_apply_pair, hsl1, Std.bind_ok, lift]
    change (do let i2 ← discovery.Link.next_due Mem s2_pre; ok { s2_pre with due := i2 }) = ok s'
    rw [hd2, Std.bind_ok]

/-- Pure + `StateInv`-preserving core lemma for `discovery.Link.withdraw`: drops owed NAs for
`address`, removes `address` from `own` via `withdraw_own_pure`, and preserves `StateInv`. -/
private theorem withdraw_core {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m) :
    let own' := _root_.Link.Nd.Host.without q.nd.own (ip6Of address)
    let q_w : _root_.Link.Calls.State :=
      { q with
        dups := q.dups.filter (fun d => d.1.toList != bytes16 address)
        nd := { q.nd with
          own := own'
          owedNa := _root_.Link.Calls.filterAssignedNa own' q.nd.owedNa
          missedDeadline := m } }
    ∃ s',
      discovery.Link.withdraw Mem s address = ok s' ∧
      s' = { s with
        nd := { s.nd with own := s'.nd.own, own_len := s'.nd.own_len, generation := s'.nd.generation }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len, due := s'.due } ∧
      s'.nd.own_len.val = (if ∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some address
        then s.nd.own_len.val - 1 else s.nd.own_len.val) ∧
      s'.nd.own.val.take s'.nd.own_len.val = (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != address) ∧
      owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
        (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)).filter (fun out => out.source != address) ∧
      StateInv c s' q_w := by
  intro own' q_w
  obtain ⟨s1, hs1_exec, hs1_eq, hs1_ost, hs1_olen_le, hs1_ring⟩ :=
    drop_owed_na_spec s address inv.owed_start_lt inv.owed_len_le
  have hs1_olen : s1.owed_len.val ≤ 8 := by have := inv.owed_len_le; omega
  let keep_na_nd : ndwire.NdOut → Bool := fun out => match out.header with
    | .NeighborAdvertisement _ _ _ target => target != address
    | _ => true
  have hs1_arps : owedArps (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
      owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
    rw [hs1_ring]; exact owedArps_filter_nd_only _ keep_na_nd
  have hs1_nds : owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)).filter (fun out => out.source != address) := by
    rw [hs1_ring, owedNds_filter_nd_only _ keep_na_nd]
    obtain ⟨_, lv, _, _, hl⟩ := inv.owed_nd_rel
    have hcongr : ∀ (xs : List ndwire.NdOut) (ys : List _root_.Link.Calls.Solicited),
        List.Forall₂ (NdNaRel c q s.address) xs ys →
        xs.filter keep_na_nd =
        xs.filter (fun out => out.source != address) := by
      intro xs ys hxy
      induction hxy with
      | nil => rfl
      | @cons out sol _ _ hrel _ ih =>
        obtain ⟨_, ⟨tgt, _, hhdr, hsrc⟩, _⟩ := hrel
        simp only [List.filter_cons, keep_na_nd, hhdr, hsrc, ih]
    exact hcongr _ _ hl
  have hs1_nd : s1.nd = s.nd := by rw [hs1_eq]
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  obtain ⟨s', hs'_wo, hs'_wo_eq, hs'_len, hs'_take, hs'_due⟩ :=
    withdraw_own_pure s1 address (by rw [hs1_nd]; exact inv.own_len_le) (by rw [hs1_nd]; exact inv.own_nodup)
  have hw_exec : discovery.Link.withdraw Mem s address = ok s' := by
    unfold discovery.Link.withdraw; rw [hs1_exec, Std.bind_ok]; exact hs'_wo
  have hs'_eq_s : s' = { s with
      nd := { s.nd with own := s'.nd.own, own_len := s'.nd.own_len, generation := s'.nd.generation }
      owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len, due := s'.due } := by
    rw [hs'_wo_eq, hs1_eq]
  have hs'_nd : s'.nd = { s.nd with own := s'.nd.own, own_len := s'.nd.own_len, generation := s'.nd.generation } := by
    rw [hs'_wo_eq, hs1_nd]
  have hs'_keep : s'.medium = s.medium ∧ s'.address = s.address ∧ s'.addresses = s.addresses ∧
      s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧ s'.keep_ms = s.keep_ms ∧
      s'.owed = s1.owed ∧ s'.owed_start = s1.owed_start ∧ s'.owed_len = s1.owed_len ∧
      s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len ∧
      s'.now = s.now ∧ s'.unheld_since = s.unheld_since ∧ s'.arp_due = s.arp_due := by
    rw [hs'_wo_eq, hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hs1_nd] at hs'_len hs'_take
  have hown_filter_eq : own' =
      ((s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != address)).filterMap (fun o =>
        match o.state with
        | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩
        | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
        | .Duplicate => none) := by
    dsimp only [own', _root_.Link.Nd.Host.without]
    rw [inv.own_eq]
    induction (s.nd.own.val.take s.nd.own_len.val) with
    | nil => rfl
    | cons o os ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases ha : o.address = address
      · have hba : (o.address != address) = false := by simp [ha]
        have hbip : (ip6Of o.address != ip6Of address) = false := by simp [ha]
        rw [hba]; cases o.state <;> simp [hbip, ih]
      · have hba : (o.address != address) = true := by simp [ha]
        have hbip : (ip6Of o.address != ip6Of address) = true := by
          have : ip6Of o.address ≠ ip6Of address := fun e => ha (ip6Of_inj e)
          simp [this]
        rw [hba]; simp only [↓reduceIte, List.filterMap_cons]
        cases o.state <;> simp only [List.filter_cons, hbip, ↓reduceIte, ih]
  have howed_nd_w : ∃ dropped live, q_w.nd.owedNa.Perm (dropped ++ live) ∧
      (∀ x ∈ dropped, q_w.nd.missedDeadline = true ∨
        ((q_w.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q_w.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s.now.val)) ∧
      List.Forall₂ (NdNaRel c q_w s.address)
        (owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8)) live := by
    obtain ⟨dr, lv, hp, hd, hl⟩ := inv.owed_nd_rel
    let p_na : _root_.Link.Calls.Solicited → Bool := fun sol =>
      own'.any fun o => o.address == sol.target && match o.status with
        | .assigned _ => true | .tentative _ => false
    have hperm_f : q_w.nd.owedNa.Perm (dr.filter p_na ++ lv.filter p_na) := by
      dsimp only [q_w, _root_.Link.Calls.filterAssignedNa]
      rw [← List.filter_append]
      exact hp.filter p_na
    have hdrop_f : ∀ x ∈ dr.filter p_na, q_w.nd.missedDeadline = true ∨
        ((q_w.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q_w.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s.now.val) := by
      intro x hx
      obtain ⟨hx_dr, hx_p⟩ := List.mem_filter.mp hx
      rcases hd x hx_dr with hmd | ⟨hany, hsrc, hexp⟩
      · exact Or.inl (hm.mpr (Or.inl hmd))
      · right; refine ⟨?_, hsrc, hexp⟩
        obtain ⟨o, ho, hop⟩ := List.any_eq_true.mp hx_p
        have ho_a : o.address = x.target := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hop; exact hop.1
        have hne_addr : x.target ≠ ip6Of address := by
          dsimp only [own', _root_.Link.Nd.Host.without] at ho
          obtain ⟨_, ho_ne⟩ := List.mem_filter.mp ho
          rw [← ho_a]; simpa using ho_ne
        obtain ⟨o2, ho2, ho2p⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, beq_iff_eq] at ho2p
        refine List.any_eq_true.mpr ⟨o2, ?_, by simp [ho2p]⟩
        dsimp only [q_w, own', _root_.Link.Nd.Host.without]
        exact List.mem_filter.mpr ⟨ho2, by simp [ho2p.1, hne_addr]⟩
    have hl_f : List.Forall₂ (NdNaRel c q_w s.address)
        (owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8)) (lv.filter p_na) := by
      rw [hs1_nds]
      have hgen : ∀ (xs : List ndwire.NdOut) (ys : List _root_.Link.Calls.Solicited),
          List.Forall₂ (NdNaRel c q s.address) xs ys →
          List.Forall₂ (NdNaRel c q_w s.address) (xs.filter (fun out => out.source != address)) (ys.filter p_na) := by
        intro xs ys hxy
        induction hxy with
        | nil => exact .nil
        | @cons out sol xs' ys' hrel _ ih =>
          simp only [List.filter_cons]
          obtain ⟨r1, ⟨tgt, htgt_ip, hhdr, hsrc_eq⟩, r3, r4, r5, r6, hass, rrest⟩ := hrel
          by_cases heq : out.source = address
          · have htarget : sol.target = ip6Of address := by rw [← htgt_ip, ← hsrc_eq, heq]
            have hfalse : p_na sol = false := by
              dsimp only [p_na, own', _root_.Link.Nd.Host.without]
              rw [List.any_eq_false]; intro o ho
              obtain ⟨_, hne⟩ := List.mem_filter.mp ho
              have hne' : o.address ≠ ip6Of address := by simpa using hne
              simp [htarget, hne']
            simp [heq, hfalse]; exact ih
          · have hne_ip : sol.target ≠ ip6Of address := fun e => heq (by rw [hsrc_eq]; exact ip6Of_inj (htgt_ip.trans e))
            have htrue : p_na sol = true := by
              dsimp only [p_na, own', _root_.Link.Nd.Host.without]
              unfold _root_.Link.Calls.NdState.assigned at hass
              obtain ⟨o, ho, hop⟩ := List.any_eq_true.mp hass
              simp only [Bool.and_eq_true, beq_iff_eq] at hop
              refine List.any_eq_true.mpr ⟨o, List.mem_filter.mpr ⟨ho, by simp [hop.1, hne_ip]⟩, ?_⟩
              simp only [Bool.and_eq_true, beq_iff_eq]; exact hop
            have hany_eq : (q_w.nd.own.any fun o => o.address == sol.target && o.anycast) =
                (q.nd.own.any fun o => o.address == sol.target && o.anycast) := by
              rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
              constructor
              · rintro ⟨o, ho, h1, h2⟩
                dsimp only [q_w, own', _root_.Link.Nd.Host.without] at ho
                exact ⟨o, (List.mem_filter.mp ho).1, h1, h2⟩
              · rintro ⟨o, ho, h1, h2⟩
                refine ⟨o, ?_, h1, h2⟩
                dsimp only [q_w, own', _root_.Link.Nd.Host.without]
                exact List.mem_filter.mpr ⟨ho, by simp [h1, hne_ip]⟩
            have hba : (out.source != address) = true := by simp [heq]
            rw [hba, htrue]; simp only [↓reduceIte]
            refine .cons ?_ ih
            refine ⟨r1, ⟨tgt, htgt_ip, ?_, hsrc_eq⟩, ?_, ?_, ?_, ?_, ?_, rrest⟩
            · dsimp only [q_w]; rw [hany_eq]; exact hhdr
            · dsimp only [q_w]; rw [hany_eq]; exact r3
            · dsimp only [q_w]; rw [hany_eq]; exact r4
            · dsimp only [q_w]; rw [hany_eq]; exact r5
            · dsimp only [q_w]; rw [hany_eq]; exact r6
            · unfold _root_.Link.Calls.NdState.assigned; exact htrue
      exact hgen _ _ hl
    exact ⟨dr.filter p_na, lv.filter p_na, hperm_f, hdrop_f, hl_f⟩
  have hdups_w : ∀ a : _root_.Link.Nd.Ip6, (∃ d, (a, d) ∈ q_w.dups) ↔
      ∃ o ∈ s'.nd.own.val.take s'.nd.own_len.val, o.state = .Duplicate ∧ ip6Of o.address = a := by
    intro a; dsimp only [q_w]; rw [hs'_take]
    constructor
    · rintro ⟨d, hd⟩
      obtain ⟨hd_in, hd_ne⟩ := List.mem_filter.mp hd
      obtain ⟨o, ho, hst, hip⟩ := (inv.dups_mem a).mp ⟨d, hd_in⟩
      refine ⟨o, List.mem_filter.mpr ⟨ho, ?_⟩, hst, hip⟩
      have hne_list : a.toList ≠ bytes16 address := by simpa using hd_ne
      have hne_u : o.address ≠ address := fun e => hne_list (by rw [← hip, e]; exact ip6Of_toList address)
      simp [hne_u]
    · rintro ⟨o, ho, hst, hip⟩
      obtain ⟨ho_in, ho_ne⟩ := List.mem_filter.mp ho
      obtain ⟨d, hd⟩ := (inv.dups_mem a).mpr ⟨o, ho_in, hst, hip⟩
      refine ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩⟩
      have hne_u : o.address ≠ address := by simpa using ho_ne
      have hne_list : a.toList ≠ bytes16 address := fun e => by
        have ha_eq : a = ip6Of address := by
          apply Vector.ext; intro j hj
          have h1 := congrArg (·[j]?) (e.trans (ip6Of_toList address).symm)
          have h2 : a.toList[j]? = some a[j] := by
            rw [List.getElem?_eq_getElem (by simp; exact hj), Vector.getElem_toList]
          have h3 : (ip6Of address).toList[j]? = some (ip6Of address)[j] := by
            rw [List.getElem?_eq_getElem (by simp; exact hj), Vector.getElem_toList]
          rw [h2, h3] at h1; exact Option.some.inj h1
        exact hne_u (ip6Of_inj (hip.trans ha_eq))
      simp [hne_list]
  have hmem_s' : ∀ j < s'.nd.own_len.val, ∀ o, s'.nd.own.val[j]? = some o →
      ∃ j' < s.nd.own_len.val, s.nd.own.val[j']? = some o := by
    intro j hj o hget
    have hmem : o ∈ s'.nd.own.val.take s'.nd.own_len.val := by
      have h : (s'.nd.own.val.take s'.nd.own_len.val)[j]? = some o := by rw [List.getElem?_take_of_lt hj]; exact hget
      exact List.mem_of_getElem? h
    rw [hs'_take] at hmem
    have hmem_s := (List.mem_filter.mp hmem).1
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hmem_s
    have hj'_lt : j' < s.nd.own_len.val := by rw [List.length_take] at hj'; omega
    exact ⟨j', hj'_lt, by rw [← List.getElem?_take_of_lt hj'_lt, List.getElem?_eq_getElem hj']⟩
  have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
  have hs1_due_b : dueBound s1 := by
    have hd := inv.due_bound; unfold dueBound at hd ⊢; rw [hs1_nd]
    have hs1_d : s1.due = s.due := by rw [hs1_eq]
    rw [hs1_d]; exact hd
  refine ⟨s', hw_exec, hs'_eq_s, hs'_len, hs'_take,
    by rw [hs'_keep.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.1]; exact hs1_nds, ?_⟩
  exact
    { hinv_m with
      medium := by rw [hs'_keep.1]; exact inv.medium
      station_hw := by rw [hs'_keep.2.1]; exact inv.station_hw
      station_mac := by rw [hs'_keep.2.1]; exact inv.station_mac
      station_timeout := by rw [hs'_keep.2.2.2.2.2.1]; exact inv.station_timeout
      station_broadcasts := by rw [hs'_wo_eq, hs1_eq]; exact inv.station_broadcasts
      nb_arp_unresolved_wanted := by rw [hs'_wo_eq, hs1_eq]; exact inv.nb_arp_unresolved_wanted
      nb_arp_attempts := by rw [hs'_wo_eq, hs1_eq]; exact inv.nb_arp_attempts
      nb_arp_waiting := by rw [hs'_wo_eq, hs1_eq]; exact inv.nb_arp_waiting
      nb_arp_cooldown := by rw [hs'_wo_eq, hs1_eq]; exact inv.nb_arp_cooldown
      keep_ms_eq := by rw [hs'_keep.2.2.2.2.2.1]; exact inv.keep_ms_eq
      transmits_eq := by rw [hs'_nd]; exact inv.transmits_eq
      dad_one := by rw [hs'_nd]; exact inv.dad_one
      loopback_s := by rw [hs'_nd]; exact inv.loopback_s
      clock_eq := by rw [hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.clock_eq
      addrs4_len := by rw [hs'_keep.2.2.2.1]; exact inv.addrs4_len
      addrs4_nodup := by rw [hs'_keep.2.2.1, hs'_keep.2.2.2.1]; exact inv.addrs4_nodup
      addrs4_eq := by rw [hs'_keep.2.2.1, hs'_keep.2.2.2.1]; exact inv.addrs4_eq
      nb_nodup := by rw [hs'_keep.2.2.2.2.1]; exact inv.nb_nodup
      nb_resolved_in_table := by rw [hs'_keep.2.2.2.2.1, hs'_keep.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_resolved_in_table
      table_in_nb := by rw [hs'_keep.2.2.2.2.1, hs'_keep.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_in_nb
      table_pro := by rw [hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_pro
      asked_bound := by rw [hs'_keep.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.asked_bound
      nb_asked_le := by rw [hs'_keep.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_asked_le
      unheld_le := by rw [hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.unheld_le
      arp_due_bound := by rw [hs'_keep.2.2.2.1, hs'_keep.2.2.2.2.1, hs'_keep.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact inv.arp_due_bound
      nb_want_unicast := by rw [hs'_keep.2.2.2.2.1]; exact inv.nb_want_unicast
      owed_start_lt := by rw [hs'_keep.2.2.2.2.2.2.2.1]; exact hs1_ost
      owed_len_le := by rw [hs'_keep.2.2.2.2.2.2.2.2.1]; exact hs1_olen
      owed_arp_rel := by rw [hs'_keep.2.1, hs'_keep.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.1, hs1_arps]; exact inv.owed_arp_rel
      owed_nd_rel := by rw [hs'_keep.2.1, hs'_keep.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact howed_nd_w
      owed_up_start_lt := by rw [hs'_keep.2.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_start_lt
      owed_up_len_le := by rw [hs'_keep.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_len_le
      owed_up_eq := by rw [hs'_keep.2.2.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_eq
      own_len_le := by rw [hs'_len]; have := inv.own_len_le; split_ifs <;> omega
      own_nonzero := fun j hj o hget => let ⟨j', hj', hget'⟩ := hmem_s' j hj o hget; inv.own_nonzero j' hj' o hget'
      own_nodup := by rw [hs'_take]; exact inv.own_nodup.sublist (List.Sublist.map nd.Own.address List.filter_sublist)
      own_eq := by dsimp only [q_w]; rw [hs'_take]; exact hown_filter_eq
      dups_mem := hdups_w
      dups_false := fun p hp => inv.dups_false p (List.mem_filter.mp hp).1
      own_dad_inv := fun j hj o hget hst => by
        rw [hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.1]
        have hret : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_nd]
        rw [hret]
        obtain ⟨j', hj', hget'⟩ := hmem_s' j hj o hget
        exact inv.own_dad_inv j' hj' o hget' hst
      own_refused_inv := fun j hj o hget hst => by
        rw [hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.1]
        obtain ⟨j', hj', hget'⟩ := hmem_s' j hj o hget
        exact inv.own_refused_inv j' hj' o hget' hst
      active_count_lt := by rw [hs'_nd]; exact inv.active_count_lt
      cache_nodup := by rw [hs'_nd]; exact inv.cache_nodup
      cache_nonmcast := by rw [hs'_nd]; exact inv.cache_nonmcast
      cache_eq := by rw [hs'_nd]; exact inv.cache_eq
      cache_fields := by
        intro n hn hnz; rw [hs'_nd] at hn
        have hdl : cacheDeadline s'.nd n = cacheDeadline s.nd n := by unfold cacheDeadline; rw [hs'_nd]
        rw [hdl, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.cache_fields n hn hnz
      cache_failed := by rw [hs'_nd]; exact inv.cache_failed
      nd_cooldown := by rw [hs'_nd, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nd_cooldown
      owedNs_perm := by rw [hs'_nd]; exact inv.owedNs_perm
      nsTimes_bound := by rw [hs'_nd]; exact inv.nsTimes_bound
      ns_unheld_le := by rw [hs'_nd, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.ns_unheld_le
      cache_spaced_le_since := by rw [hs'_nd]; exact inv.cache_spaced_le_since
      retransChangedAt_le := by rw [hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.retransChangedAt_le
      routers_nodup := by rw [hs'_nd]; exact inv.routers_nodup
      routers_eq := by rw [hs'_nd]; exact inv.routers_eq
      routers_fields := by rw [hs'_nd, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.routers_fields
      dests_nodup := by rw [hs'_nd]; exact inv.dests_nodup
      dests_nonmcast := by rw [hs'_nd]; exact inv.dests_nonmcast
      dest_next_lt := by rw [hs'_nd]; exact inv.dest_next_lt
      dests_eq := by rw [hs'_nd]; exact inv.dests_eq
      vars_eq := by rw [hs'_nd]; exact inv.vars_eq
      mtu_bounds := by rw [hs'_nd]; exact inv.mtu_bounds
      retrans_bounds := by rw [hs'_nd]; exact inv.retrans_bounds
      reachable_bounds := by rw [hs'_nd]; exact inv.reachable_bounds
      enabled_eq := by rw [hs'_nd]; exact inv.enabled_eq
      enabled_inv := by rw [hs'_nd, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.enabled_inv
      rs_len := by rw [hs'_nd, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_len
      rs_last := by rw [hs'_nd, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_last
      rs_solicit_at := by rw [hs'_nd]; exact inv.rs_solicit_at
      due_bound := hs'_due hs1_due_b }

/-- Full spec for `discovery.Link.withdraw`: emits `Step.request` for `.withdraw` and preserves
`StateInv` and all 5 RS fields. -/
theorem withdraw_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) :
    ∃ s' q',
      discovery.Link.withdraw Mem s address = ok s' ∧
      _root_.Link.Calls.Step c q
        (.request s.now.val (.withdraw (bytes16 address))
          (_root_.Link.Nd.Host.without q.nd.own (ip6Of address)) []) q' ∧
      RsFieldsUnchangedOrCleared s s' ∧
      StateInv c s' q' := by
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  obtain ⟨s', hw_exec, hw_eq, _, _, _, hinv'⟩ := withdraw_core inv address m hm
  let own' := _root_.Link.Nd.Host.without q.nd.own (ip6Of address)
  let q_w : _root_.Link.Calls.State :=
    { q with
      dups := q.dups.filter (fun d => d.1.toList != bytes16 address)
      nd := { q.nd with
        own := own'
        owedNa := _root_.Link.Calls.filterAssignedNa own' q.nd.owedNa
        missedDeadline := m } }
  have hstep : _root_.Link.Calls.Step c q (.request s.now.val (.withdraw (bytes16 address)) own' []) q_w := by
    refine ⟨by rw [inv.clock_eq], m, hm, Or.inr ⟨Or.inl ⟨ip6Of address, ip6Of_toList address, rfl, rfl⟩, trivial, ?_⟩⟩
    dsimp only [q_w]
    rw [state_at_self q s.now.val inv.clock_eq]
    by_cases hc : c.maxOwedUp.any (· ≤ q.nd.owedUp.length) <;> simp [hc]
  exact ⟨s', q_w, hw_exec, hstep,
    ⟨by rw [hw_eq], by rw [hw_eq], by rw [hw_eq], by rw [hw_eq], Or.inl (by rw [hw_eq])⟩, hinv'⟩

/-- Spec for `discovery.Link.new_own` on an Ethernet link. -/
theorem new_own_spec (s : ArrayLink) (hmed : s.medium = .Ethernet) (address : U128) (anycast : Bool) :
    ∃ own s',
      discovery.Link.new_own Mem s s.now address anycast = ok (own, s') ∧
      if _root_.Link.Nd.Host.NeedsDad s.nd.dad_transmits.val anycast then
        ∃ dl : U64, dl.val = activeAt s.now.val ∧
          own = { nd.NO_OWN with address := address, anycast := anycast, state := .Tentative, deadline := dl } ∧
          s' = { s with due := if dl < s.due then dl else s.due }
      else
        own = { nd.NO_OWN with address := address, anycast := anycast, state := .Assigned } ∧
        s' = s := by
  obtain ⟨b, hb_exec, hb_eq⟩ := LinkStationSend.ok_of_spec
    (LinkNdHostRfc.needs_dad_rfc s.nd.dad_transmits anycast)
  have hmed_eq : { s with medium := Medium.Ethernet } = s := by cases s; simp at hmed; subst hmed; rfl
  cases hnd : _root_.Link.Nd.Host.NeedsDad s.nd.dad_transmits.val anycast with
  | true =>
    rw [hnd] at hb_eq; subst hb_eq
    obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val s.now
    have hsch := schedule_spec s dl
    refine ⟨{ nd.NO_OWN with address := address, anycast := anycast, state := .Tentative, deadline := dl },
      { s with due := if dl < s.due then dl else s.due }, ?_, ?_⟩
    · unfold discovery.Link.new_own
      rw [hmed]; simp only [Std.bind_ok, uncurry_apply_pair, hb_exec, Bool.true_and, ↓reduceIte, hdl]
      rw [hmed_eq, hsch]; simp only [Std.bind_ok, hmed]
    · simp only [hnd, ↓reduceIte]; exact ⟨dl, hdlv, rfl, rfl⟩
  | false =>
    rw [hnd] at hb_eq; subst hb_eq
    refine ⟨{ nd.NO_OWN with address := address, anycast := anycast, state := .Assigned }, s, ?_, ?_⟩
    · unfold discovery.Link.new_own
      rw [hmed]; simp only [Std.bind_ok, uncurry_apply_pair, hb_exec, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hmed_eq]
    · simp [hnd]

private theorem nodup_eraseDupsBy_loop {α : Type} [BEq α] [LawfulBEq α]
    (l acc : List α) (hacc : acc.Nodup) :
    (List.eraseDupsBy.loop (· == ·) l acc).Nodup := by
  induction l generalizing acc with
  | nil => simpa [List.eraseDupsBy.loop] using List.nodup_reverse.mpr hacc
  | cons x xs ih =>
    unfold List.eraseDupsBy.loop; split
    · exact ih acc hacc
    · rename_i h
      apply ih (x :: acc)
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, hacc⟩
      rw [List.any_eq_true.mpr ⟨x, hmem, beq_self_eq_true x⟩] at h
      cases h

private theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup :=
  nodup_eraseDupsBy_loop l [] List.nodup_nil

/-- Exact count of occupied IPv6 address slots in `s.nd.own`: live entries in
`q.nd.own` plus distinct duplicate addresses in `q.dups`. -/
private theorem own_dups_count_eq {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    q.nd.own.length + (q.dups.map Prod.fst).eraseDups.length = s.nd.own_len.val := by
  let l := s.nd.own.val.take s.nd.own_len.val
  have hl_len : l.length = s.nd.own_len.val := by
    simp [l, List.length_take, s.nd.own.property]; exact inv.own_len_le
  let dupsInL : List _root_.Link.Nd.Ip6 :=
    (l.filter (fun o => decide (o.state = .Duplicate))).map (fun o => ip6Of o.address)
  have hsum : q.nd.own.length + dupsInL.length = l.length := by
    rw [inv.own_eq]
    dsimp only [dupsInL, l]
    rw [List.length_map]
    generalize s.nd.own.val.take s.nd.own_len.val = xs
    induction xs with
    | nil => simp
    | cons o os ih =>
      cases hst : o.state <;> simp [hst] <;> omega
  have hnod_L : dupsInL.Nodup := by
    have hsub : (l.filter (fun o => decide (o.state = .Duplicate))).map nd.Own.address |>.Nodup :=
      inv.own_nodup.sublist (List.Sublist.map nd.Own.address List.filter_sublist)
    have hmap : dupsInL = ((l.filter (fun o => decide (o.state = .Duplicate))).map nd.Own.address).map ip6Of := by
      simp [dupsInL, List.map_map, Function.comp]
    rw [hmap]
    exact hsub.map (fun _ _ h => ip6Of_inj h)
  have hnod_Q : (q.dups.map Prod.fst).eraseDups.Nodup := nodup_eraseDups _
  have hperm : (q.dups.map Prod.fst).eraseDups.Perm dupsInL := by
    rw [List.perm_ext_iff_of_nodup hnod_Q hnod_L]
    intro a
    rw [List.mem_eraseDups, List.mem_map]
    constructor
    · rintro ⟨⟨a', d⟩, hmem, rfl⟩
      obtain ⟨o, ho, hst, hip⟩ := (inv.dups_mem a').mp ⟨d, hmem⟩
      exact List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨ho, by simp [hst]⟩, hip⟩
    · intro hm
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hm
      obtain ⟨ho_l, hst⟩ := List.mem_filter.mp ho
      obtain ⟨d, hd⟩ := (inv.dups_mem (ip6Of o.address)).mpr ⟨o, ho_l, of_decide_eq_true hst, rfl⟩
      exact ⟨(ip6Of o.address, d), hd, rfl⟩
  rw [hperm.length_eq, hsum, hl_len]

/-- Spec for `discovery.Link.install` on a valid IPv6 address when either
already present or below the 4-slot table capacity. -/
theorem install_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (anycast : Bool)
    (hvalid : address ≠ 0#u128 ∧ address ≠ 1#u128 ∧ address.val / 2 ^ 120 ≠ 0xff ∧
      ((∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some address) ∨
        s.nd.own_len.val < 4)) :
    ∃ s' own' reports q',
      discovery.Link.install Mem s s.now address anycast = ok s' ∧
      _root_.Link.Calls.Step c q
        (.request s.now.val (.install (bytes16 address) anycast none none) own' reports) q' ∧
      (RsFieldsUnchangedOrCleared s s' ∨
        (s'.nd.solicitations = 0#u8 ∧
          s'.nd.solicit_at.val = activeAt (s'.nd.enabled_at.val + s'.nd.rs_delay.val))) ∧
      StateInv c s' q' := by
  obtain ⟨haddr_nz, haddr_ne1, haddr_nm, hcap⟩ := hvalid
  obtain ⟨hmc_exec, hmc_eq⟩ := is_multicast_spec address
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hown_len4 : s.nd.own.val.length = 4 := s.nd.own.property
  -- Step 1a: compute `prev` and `keep_na`
  obtain ⟨prev, hprev, hprev_le, hprev_ne, hprev_lt⟩ := own_place_spec s.nd address inv.own_len_le
  have hkeep_step : ∃ keep_na : Bool,
      (∀ {α : Type} (K : Bool → Result α),
        (do
          let keep_na' ←
            if prev < s.nd.own_len then do
              let sl ← Mem.coreconvertAsRefSelf_OwnSliceOwnInst.as_ref s.nd.own
              let old ← Slice.index_usize sl prev
              let b1 ← match old.state with | .Tentative => ok false | .Assigned => ok true | .Duplicate => ok false
              ok ((b1 && old.anycast) && anycast)
            else ok false
          K keep_na') = K keep_na) ∧
      (keep_na = true ↔ anycast = true ∧
        ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.address = address ∧ o.state = .Assigned ∧ o.anycast = true) := by
    by_cases hlt : prev < s.nd.own_len
    · have hlt_nat : prev.val < s.nd.own_len.val := hlt
      have hprev4 : prev.val < 4 := by have := inv.own_len_le; omega
      obtain ⟨old, hold, holdv⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.nd.own.to_slice prev (by simp [Slice.length, Array.val_to_slice, hown_len4]; exact hprev4))
      obtain ⟨old0, hold0_get, hold0_addr⟩ := hprev_lt hlt_nat
      have hold_eq : old = old0 := by
        have h := List.getElem?_eq_getElem (by rw [hown_len4]; exact hprev4 : prev.val < s.nd.own.val.length)
        rw [hold0_get] at h; simp only [Array.val_to_slice] at holdv; rw [holdv]; exact Option.some.inj h.symm
      rw [hold_eq] at hold
      have hold0_mem : old0 ∈ s.nd.own.val.take s.nd.own_len.val :=
        List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hlt_nat]; exact hold0_get)
      have hold0_uniq : ∀ o ∈ s.nd.own.val.take s.nd.own_len.val, o.address = address → o = old0 := by
        intro o ho hoa
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
        have hj_lt : j < s.nd.own_len.val := by rw [List.length_take] at hj; omega
        have hj_eq : j = prev.val := by
          by_contra hne
          have hnd := inv.own_nodup
          have hmap : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address)[j]'(by simp [List.length_take, hown_len4]; have := inv.own_len_le; omega) =
              ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address)[prev.val]'(by simp [List.length_take, hown_len4]; have := inv.own_len_le; omega) := by
            simp only [List.getElem_map, List.getElem_take]
            have hp : s.nd.own.val[prev.val]'(by rw [hown_len4]; exact hprev4) = old0 := by
              have h := List.getElem?_eq_getElem (by rw [hown_len4]; exact hprev4 : prev.val < s.nd.own.val.length)
              rw [hold0_get] at h; exact Option.some.inj h.symm
            rw [hp, hold0_addr]; simpa [List.getElem_take] using hoa
          exact hne ((List.Nodup.getElem_inj_iff hnd).mp hmap)
        subst hj_eq
        have h := List.getElem?_eq_getElem (by rw [hown_len4]; exact hprev4 : prev.val < s.nd.own.val.length)
        rw [hold0_get] at h; simp only [List.getElem_take]; exact Option.some.inj h.symm
      let b1 : Bool := match old0.state with | .Assigned => true | _ => false
      refine ⟨(b1 && old0.anycast) && anycast, fun K => ?_, ?_⟩
      · rw [ite_eq_left hlt, mem_own_ref, Std.bind_ok, hold, Std.bind_ok]
        cases hst : old0.state <;> simp [b1, hst, Std.bind_ok]
      · constructor
        · intro hk
          simp only [Bool.and_eq_true] at hk
          have hst : old0.state = .Assigned := by cases h : old0.state <;> simp [b1, h] at hk; rfl
          exact ⟨hk.2, old0, hold0_mem, hold0_addr, hst, hk.1.2⟩
        · rintro ⟨hany, o, ho, hoa, hst, ho_any⟩
          rw [hold0_uniq o ho hoa] at hst ho_any
          simp [b1, hst, ho_any, hany]
    · have hnot : ¬ ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.address = address := by
        rintro ⟨o, ho, hoa⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
        have hj_lt : j < s.nd.own_len.val := by rw [List.length_take] at hj; omega
        have hp_eq : prev.val = s.nd.own_len.val := by have : ¬ (prev.val < s.nd.own_len.val) := hlt; omega
        have hget : s.nd.own.val[j]? = some ((s.nd.own.val.take s.nd.own_len.val)[j]'hj) := by
          rw [← List.getElem?_take_of_lt hj_lt, List.getElem?_eq_getElem hj]
        exact hprev_ne j (by omega) (by rw [hget, Option.map_some, hoa])
      refine ⟨false, fun K => by rw [ite_eq_right hlt, Std.bind_ok],
        ⟨(fun h => by cases h), (fun ⟨_, o, ho, hoa, _⟩ => False.elim (hnot ⟨o, ho, hoa⟩))⟩⟩
  obtain ⟨keep_na, hkeep_exec, hkeep_iff⟩ := hkeep_step
  -- Equivalence between `keep_na` and `q.nd.own` having an assigned entry for `ip6Of address` with `anycast = true`
  have hkeep_q_iff : keep_na = true ↔ anycast = true ∧
      (q.nd.own.any fun o => o.address == ip6Of address && o.anycast == anycast &&
        match o.status with | .assigned _ => true | .tentative _ => false) = true := by
    rw [hkeep_iff]
    constructor
    · rintro ⟨hany, o, ho, hoa, hst, ho_any⟩
      refine ⟨hany, List.any_eq_true.mpr ⟨⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩, ?_, by simp [hoa, ho_any, hany]⟩⟩
      rw [inv.own_eq]; exact List.mem_filterMap.mpr ⟨o, ho, by simp [hst]⟩
    · rintro ⟨hany, hq_any⟩
      obtain ⟨oq, hoq, hoqp⟩ := List.any_eq_true.mp hq_any
      rw [inv.own_eq] at hoq
      obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hoq
      simp only [Bool.and_eq_true, beq_iff_eq] at hoqp
      cases hst : o.state <;> simp [hst] at hfm
      · subst hfm; simp at hoqp
      · subst hfm; dsimp only at hoqp
        exact ⟨hany, o, ho, ip6Of_inj hoqp.1.1, hst, hoqp.1.2.trans hany⟩
  -- Step 1b: conditional `drop_owed_na` -> `s1_a`, then `withdraw_own` -> `s1`
  have hdrop_step : ∃ s1_a : ArrayLink,
      (if keep_na = true then ok s else discovery.Link.drop_owed_na Mem s address) = ok s1_a ∧
      s1_a = { s with owed := s1_a.owed, owed_start := s1_a.owed_start, owed_len := s1_a.owed_len } ∧
      s1_a.owed_start.val < 8 ∧ s1_a.owed_len.val ≤ 8 ∧
      owedArps (ringElems s1_a.owed.val s1_a.owed_start.val s1_a.owed_len.val 8) =
        owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) ∧
      owedNds (ringElems s1_a.owed.val s1_a.owed_start.val s1_a.owed_len.val 8) =
        (if keep_na = true then owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
         else (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)).filter (fun out => out.source != address)) := by
    cases hk : keep_na with
    | true =>
      exact ⟨s, by simp, rfl, inv.owed_start_lt, inv.owed_len_le, rfl, by simp⟩
    | false =>
      obtain ⟨s1_a, hs1a_exec, hs1a_eq, hs1a_ost, hs1a_olen_le, hs1a_ring⟩ :=
        drop_owed_na_spec s address inv.owed_start_lt inv.owed_len_le
      let keep_na_nd : ndwire.NdOut → Bool := fun out => match out.header with
        | .NeighborAdvertisement _ _ _ target => target != address
        | _ => true
      have hs1a_nds : owedNds (ringElems s1_a.owed.val s1_a.owed_start.val s1_a.owed_len.val 8) =
          (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)).filter (fun out => out.source != address) := by
        rw [hs1a_ring, owedNds_filter_nd_only _ keep_na_nd]
        obtain ⟨_, lv, _, _, hl⟩ := inv.owed_nd_rel
        have hcongr : ∀ (xs : List ndwire.NdOut) (ys : List _root_.Link.Calls.Solicited),
            List.Forall₂ (NdNaRel c q s.address) xs ys →
            xs.filter keep_na_nd = xs.filter (fun out => out.source != address) := by
          intro xs ys hxy
          induction hxy with
          | nil => rfl
          | @cons out sol _ _ hrel _ ih =>
            obtain ⟨_, ⟨tgt, _, hhdr, hsrc⟩, _⟩ := hrel
            simp only [List.filter_cons, keep_na_nd, hhdr, hsrc, ih]
        exact hcongr _ _ hl
      refine ⟨s1_a, by simp [hs1a_exec], hs1a_eq, hs1a_ost, by have := inv.owed_len_le; omega,
        by rw [hs1a_ring]; exact owedArps_filter_nd_only _ keep_na_nd, by simp [hs1a_nds]⟩
  obtain ⟨s1_a, hs1a_exec, hs1a_eq, hs1a_ost, hs1a_olen, hs1a_arps, hs1a_nds⟩ := hdrop_step
  have hs1a_nd : s1_a.nd = s.nd := by rw [hs1a_eq]
  obtain ⟨s1, hs1_wo, hs1_wo_eq, hs1_len, hs1_take, hs1_due⟩ :=
    withdraw_own_pure s1_a address (by rw [hs1a_nd]; exact inv.own_len_le) (by rw [hs1a_nd]; exact inv.own_nodup)
  rw [hs1a_nd] at hs1_len hs1_take
  have hs1_eq : s1 = { s with
      nd := { s.nd with own := s1.nd.own, own_len := s1.nd.own_len, generation := s1.nd.generation }
      owed := s1_a.owed, owed_start := s1_a.owed_start, owed_len := s1_a.owed_len, due := s1.due } := by
    rw [hs1_wo_eq, hs1a_eq]
  have hs1_nd_eq : s1.nd = { s.nd with own := s1.nd.own, own_len := s1.nd.own_len, generation := s1.nd.generation } := by
    rw [hs1_wo_eq, hs1a_nd]
  have hs1_due_b : dueBound s1 := hs1_due (by
    have hd := inv.due_bound; unfold dueBound at hd ⊢; rw [hs1a_nd]
    have hsd : s1_a.due = s.due := by rw [hs1a_eq]
    rw [hsd]; exact hd)
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  have hs1_med : s1.medium = .Ethernet := by rw [hs1_eq]; exact inv.medium
  have hs1_len_lt4 : s1.nd.own_len.val < 4 := by
    rw [hs1_len]
    split_ifs with hex
    · have := inv.own_len_le; omega
    · exact hcap.resolve_left hex
  have hs1_cap : nd.Nd.own_capacity Mem s1.nd = ok 4#usize := by
    unfold nd.Nd.own_capacity; rw [mem_own_ref, Std.bind_ok]
    have h4 : s1.nd.own.val.length = 4 := s1.nd.own.property
    exact congrArg ok (UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, h4]))
  have hs1_len_ne4 : s1.nd.own_len ≠ 4#usize := fun e => by
    have : s1.nd.own_len.val = 4 := by rw [e]; rfl
    omega
  have hmem_s1 : ∀ j < s1.nd.own_len.val, ∀ o, s1.nd.own.val[j]? = some o →
      ∃ j' < s.nd.own_len.val, s.nd.own.val[j']? = some o := by
    intro j hj o hget
    have hmem : o ∈ s1.nd.own.val.take s1.nd.own_len.val :=
      List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj]; exact hget)
    rw [hs1_take] at hmem
    have hmem_s := (List.mem_filter.mp hmem).1
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hmem_s
    have hj'_lt : j' < s.nd.own_len.val := by rw [List.length_take] at hj'; omega
    exact ⟨j', hj'_lt, by rw [← List.getElem?_take_of_lt hj'_lt, List.getElem?_eq_getElem hj']⟩
  -- Step 2: optional IPv6 enablement (`enabled = .No` -> `.Yes`, with `1 ≤ rs_delay ≤ 1000`)
  have henable_step : ∃ s2 : ArrayLink,
      (∀ {α : Type} (K : ArrayLink → Result α),
        (do
          let (m_, ethernet) ← match s1.medium with | .Ethernet => ok (Medium.Ethernet, true) | .Ip => ok (Medium.Ip, false)
          let (e_, b1) ← match s1.nd.enabled with | .No => ok (nd.Enabled.No, true) | .Yes => ok (nd.Enabled.Yes, false)
          let self2 ← if ethernet && b1 then do
              let i1 ← nd.MAX_RTR_SOLICITATION_DELAY_MS - 1#u64
              let (i2, n) ← nd.Nd.draw Mem { s1.nd with enabled := .Yes, enabled_at := s.now } i1
              let delay ← 1#u64 + i2
              let i3 ← lift (core.num.U64.saturating_add s.now delay)
              let i4 ← discovery.active_at i3
              Link.schedule Mem { s1 with medium := m_, nd := { n with solicitations := 0#u8, solicit_at := i4, rs_delay := delay, last_rs := When.Never } } i4
            else ok { s1 with medium := m_, nd := { s1.nd with enabled := e_ } }
          K self2) = K s2) ∧
      s2 = { s1 with
        nd := { s1.nd with
          enabled := .Yes, enabled_at := s2.nd.enabled_at, seed := s2.nd.seed,
          solicitations := s2.nd.solicitations, solicit_at := s2.nd.solicit_at,
          rs_delay := s2.nd.rs_delay, last_rs := s2.nd.last_rs }
        due := s2.due } ∧
      (match s1.nd.enabled with
       | .No => s2.nd.enabled_at = s.now ∧ s2.nd.solicitations = 0#u8 ∧
                1 ≤ s2.nd.rs_delay.val ∧ s2.nd.rs_delay.val ≤ 1000 ∧ s2.nd.last_rs = .Never
       | .Yes => s2.nd.enabled_at = s1.nd.enabled_at ∧ s2.nd.solicitations = s1.nd.solicitations ∧
                 s2.nd.solicit_at = s1.nd.solicit_at ∧ s2.nd.rs_delay = s1.nd.rs_delay ∧ s2.nd.last_rs = s1.nd.last_rs) ∧
      s2.due.val ≤ s1.due.val ∧ s2.due.val ≤ s2.nd.solicit_at.val ∧
      (s1.nd.enabled = .No → s2.nd.solicit_at.val = activeAt (s2.nd.enabled_at.val + s2.nd.rs_delay.val)) := by
    cases hen : s1.nd.enabled with
    | No =>
      have h999 : nd.MAX_RTR_SOLICITATION_DELAY_MS - 1#u64 = ok 999#u64 := by
        simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; rfl
      obtain ⟨i2, seed', hdraw, hi2le⟩ := draw_from_spec s1.nd.seed 999#u64
      have hdraw_nd : nd.Nd.draw Mem { s1.nd with enabled := .Yes, enabled_at := s.now } 999#u64 =
          ok (i2, { s1.nd with enabled := .Yes, enabled_at := s.now, seed := seed' }) := by
        unfold nd.Nd.draw; rw [hdraw, Std.bind_ok]; simp [uncurry_apply_pair]
      have hi2_le999 : i2.val ≤ 999 := by simpa using hi2le
      obtain ⟨delay, hdelay, hdelayv⟩ := LinkStationSend.ok_of_spec
        (U64.add_spec (x := 1#u64) (y := i2) (by have := u64_max_nat; have h1 : (1#u64).val = 1 := rfl; omega))
      have hdelay_val : delay.val = 1 + i2.val := by simpa using hdelayv
      obtain ⟨sol_at, hsol_at, hsol_atv, _⟩ := active_at_val (core.num.U64.saturating_add s.now delay)
      have hsol_act : sol_at.val = activeAt (s.now.val + delay.val) := by
        rw [hsol_atv, u64_saturating_add_val]; unfold activeAt; have := u64_max_nat; omega
      let nd2 : ArrayNd := { s1.nd with
        enabled := .Yes, enabled_at := s.now, seed := seed',
        solicitations := 0#u8, solicit_at := sol_at, rs_delay := delay, last_rs := When.Never }
      let s2_pre : ArrayLink := { s1 with medium := .Ethernet, nd := nd2 }
      have hsch := schedule_spec s2_pre sol_at
      let s2 : ArrayLink := { s2_pre with due := if sol_at < s2_pre.due then sol_at else s2_pre.due }
      have hs2_due : s2.due.val = min s1.due.val sol_at.val := by
        change (if sol_at < s1.due then sol_at else s1.due).val = _
        by_cases h : sol_at < s1.due
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; have : sol_at.val < s1.due.val := h; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; have : s1.due.val ≤ sol_at.val := Nat.not_lt.mp h; omega
      refine ⟨s2, fun K => ?_, ?_, ⟨rfl, rfl, by dsimp only [s2, s2_pre, nd2]; omega, by dsimp only [s2, s2_pre, nd2]; omega, rfl⟩,
        by omega, by change s2.due.val ≤ sol_at.val; omega, fun _ => hsol_act⟩
      · rw [hs1_med]; simp only [Std.bind_ok, uncurry_apply_pair, Bool.true_and, ↓reduceIte, h999, hdraw_nd, hdelay, lift, hsol_at]
        exact (congrArg (fun r => r >>= K) hsch).trans (by simp [Std.bind_ok, s2, s2_pre, nd2])
      · dsimp only [s2, s2_pre]; cases s1; simp at hs1_med; subst hs1_med; rfl
    | Yes =>
      have hs1_self : { s1 with medium := Medium.Ethernet, nd := { s1.nd with enabled := nd.Enabled.Yes } } = s1 := by
        rcases s1 with ⟨med, a, addrs, al, bc, nb, km, nds, ow, os, ol, ou, ous, oul, nw, du, uh, ad⟩
        simp only at hs1_med hen; subst hs1_med
        cases nds; simp only at hen; subst hen; rfl
      refine ⟨s1, fun K => ?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, le_refl _, hs1_due_b.1, fun h => by cases h⟩
      · rw [hs1_med]; simp only [Std.bind_ok, uncurry_apply_pair, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hs1_self]
      · rw [← hen]
  obtain ⟨s2, hs2_exec, hs2_eq, hs2_en, hs2_due_le, hs2_due_sol, hs2_sol_act⟩ := henable_step
  have hs2_now : s2.now = s.now := by rw [hs2_eq]; exact hs1_now
  have hs2_med : s2.medium = .Ethernet := by rw [hs2_eq]; exact hs1_med
  have hs2_nd_keep : s2.nd.own = s1.nd.own ∧ s2.nd.own_len = s1.nd.own_len ∧ s2.nd.dad_transmits = s.nd.dad_transmits ∧
      s2.nd.cache = s.nd.cache ∧ s2.nd.routers = s.nd.routers ∧ s2.nd.dests = s.nd.dests ∧
      s2.nd.retrans_ms = s.nd.retrans_ms ∧ s2.nd.reachable_ms = s.nd.reachable_ms ∧ s2.nd.ns_unheld = s.nd.ns_unheld := by
    rw [hs2_eq]; dsimp only
    exact ⟨rfl, rfl, by rw [hs1_eq], by rw [hs1_eq], by rw [hs1_eq], by rw [hs1_eq], by rw [hs1_eq], by rw [hs1_eq], by rw [hs1_eq]⟩
  -- Step 3: `new_own`
  obtain ⟨own_new, s3, hnew_exec, hnew_spec⟩ := new_own_spec s2 hs2_med address anycast
  rw [hs2_now] at hnew_exec hnew_spec
  have hnd_eq : _root_.Link.Nd.Host.NeedsDad s2.nd.dad_transmits.val anycast =
      _root_.Link.Nd.Host.NeedsDad c.transmits anycast := by
    rw [hs2_nd_keep.2.2.1, inv.transmits_eq]
  have hs3_eq_due : s3 = { s2 with due := s3.due } ∧ s3.due.val ≤ s2.due.val ∧
      (own_new.state = .Tentative → s3.due.val ≤ own_new.deadline.val) := by
    by_cases hnd : _root_.Link.Nd.Host.NeedsDad s2.nd.dad_transmits.val anycast = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hnd)] at hnew_spec
      obtain ⟨dl, _, hown_eq, hs3_eq⟩ := hnew_spec
      have hdue_le : s3.due.val ≤ s2.due.val ∧ s3.due.val ≤ dl.val := by
        rw [hs3_eq]; dsimp only
        by_cases h : dl < s2.due
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; have : dl.val < s2.due.val := h; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; have : s2.due.val ≤ dl.val := Nat.not_lt.mp h; omega
      exact ⟨by rw [hs3_eq, hs2_now], hdue_le.1, fun _ => by rw [hown_eq]; exact hdue_le.2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hnd)] at hnew_spec
      obtain ⟨hown_eq, hs3_eq⟩ := hnew_spec
      exact ⟨by subst hs3_eq; rfl, by rw [hs3_eq], fun hst => by rw [hown_eq] at hst; cases hst⟩
  have hs3_own_len : s3.nd.own_len = s1.nd.own_len := by rw [hs3_eq_due.1, hs2_nd_keep.2.1]
  have hs3_own : s3.nd.own = s1.nd.own := by rw [hs3_eq_due.1, hs2_nd_keep.1]
  have hs3_own_len4 : s3.nd.own.val.length = 4 := s3.nd.own.property
  obtain ⟨⟨o_old, ho_back⟩, ho_mut, _, ho_back_val⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s3.nd.own.to_slice s3.nd.own_len
      (by simp [Slice.length, Array.val_to_slice, hs3_own_len4, hs3_own_len]; exact hs1_len_lt4))
  obtain ⟨len2, hlen2, hlen2v⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := s3.nd.own_len) (y := 1#usize)
      (usize_add1_bound (by rw [hs3_own_len]; omega)))
  have hlen2v' : len2.val = s1.nd.own_len.val + 1 := by
    have : len2.val = s3.nd.own_len.val + 1 := by simpa using hlen2v
    rw [this, hs3_own_len]
  let gen2 := core.num.U64.wrapping_add s3.nd.generation 1#u64
  let sl_own : Slice nd.Own := ho_back own_new
  let t_own : Std.Array nd.Own 4#usize := arrayMutBack s3.nd.own sl_own
  have ht_own_val : t_own.val = s1.nd.own.val.set s1.nd.own_len.val own_new := by
    have hb : sl_own.val = s1.nd.own.val.set s1.nd.own_len.val own_new := by
      rw [show sl_own = s3.nd.own.to_slice.set s3.nd.own_len own_new from congrFun ho_back_val own_new,
          slice_set_val, Array.val_to_slice, hs3_own, hs3_own_len]
    exact (arrayMutBack_val s3.nd.own sl_own (by rw [hb, List.length_set, s1.nd.own.property])).trans hb
  have ht_own_take : t_own.val.take len2.val = s1.nd.own.val.take s1.nd.own_len.val ++ [own_new] := by
    rw [ht_own_val, hlen2v']
    have h4 : s1.nd.own.val.length = 4 := s1.nd.own.property
    have hlt : s1.nd.own_len.val < s1.nd.own.val.length := by omega
    rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hlt),
        List.take_set_of_le (le_refl _), List.getElem_set_self]
  let s4_pre : ArrayLink := { s3 with nd := { s3.nd with own := t_own, own_len := len2, generation := gen2 } }
  -- Step 4: optional `owe_up` if `assigned_now`
  have hown_props : own_new.address = address ∧ own_new.anycast = anycast ∧
      (own_new.state = .Tentative ∨ own_new.state = .Assigned) ∧
      (own_new.state = .Tentative ↔ _root_.Link.Nd.Host.NeedsDad c.transmits anycast = true) ∧
      (own_new.state = .Assigned ↔ _root_.Link.Nd.Host.NeedsDad c.transmits anycast = false) ∧
      (own_new.state = .Tentative → own_new.dad = ⟨0#u32, 0#u32⟩ ∧ own_new.deadline.val = activeAt s.now.val ∧
        own_new.refused = .Never) := by
    by_cases hnd : _root_.Link.Nd.Host.NeedsDad s2.nd.dad_transmits.val anycast = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hnd)] at hnew_spec
      obtain ⟨dl, hdlv, hown_eq, _⟩ := hnew_spec
      rw [hown_eq]; simp [nd.NO_OWN, hnd_eq ▸ hnd, hdlv]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hnd)] at hnew_spec
      obtain ⟨hown_eq, _⟩ := hnew_spec
      have hnd_f : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = false := by
        rw [← hnd_eq]
        cases h : _root_.Link.Nd.Host.NeedsDad s2.nd.dad_transmits.val anycast
        · rfl
        · exact absurd h hnd
      rw [hown_eq]; simp [nd.NO_OWN, hnd_f]
  let entry_q : _root_.Link.Nd.Host.OwnStatus → _root_.Link.Nd.Host.OwnAddress := fun st =>
    ⟨ip6Of address, anycast, st, none, none⟩
  let own' : List _root_.Link.Nd.Host.OwnAddress :=
    if _root_.Link.Nd.Host.NeedsDad c.transmits anycast then
      _root_.Link.Nd.Host.without q.nd.own (ip6Of address) ++ [entry_q (.tentative ⟨0, 0⟩)]
    else
      _root_.Link.Nd.Host.without q.nd.own (ip6Of address) ++ [entry_q (.assigned false)]
  let reports : List StackBoundary.AddressReport :=
    if _root_.Link.Nd.Host.NeedsDad c.transmits anycast then [] else [.assigned (bytes16 address)]
  have howe_step : ∃ s' : ArrayLink,
      (do
        let (os, assigned_now) ← match own_new.state with
          | .Tentative => ok (nd.OwnState.Tentative, false)
          | .Assigned => ok (nd.OwnState.Assigned, true)
          | .Duplicate => ok (nd.OwnState.Duplicate, false)
        let (s_, as_mut_back) ← Mem.coreconvertAsMutSelf_OwnSliceOwnInst.as_mut s3.nd.own
        let (_, index_mut_back) ← Slice.index_mut_usize s_ s3.nd.own_len
        let i1 ← s3.nd.own_len + 1#usize
        let i2 ← lift (core.num.U64.wrapping_add s3.nd.generation 1#u64)
        if assigned_now then do
          let s1_ := index_mut_back { own_new with state := os }
          let t := as_mut_back s1_
          let (_, self4) ← Link.owe_up Mem { s3 with nd := { s3.nd with own := t, own_len := i1, generation := i2 } }
            (OwedUp.Address (fictionet_interface_packets.AddressReport.Assigned address))
          ok self4
        else
          let s1_ := index_mut_back { own_new with state := os }
          let t := as_mut_back s1_
          ok { s3 with nd := { s3.nd with own := t, own_len := i1, generation := i2 } }) = ok s' ∧
      s' = { s4_pre with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } ∧
      s'.owed_up_start.val < 16 ∧ s'.owed_up_len.val ≤ 16 ∧
      (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 16).map readOwedUp =
        if c.maxOwedUp.any (· ≤ q.nd.owedUp.length) then q.nd.owedUp
        else q.nd.owedUp ++ reports.map _root_.Link.Calls.Up.report := by
    have hs4_ust : s4_pre.owed_up_start = s.owed_up_start := by
      dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]
    have hs4_ulen : s4_pre.owed_up_len = s.owed_up_len := by
      dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]
    have hs4_up : s4_pre.owed_up = s.owed_up := by
      dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]
    have hqup_len : q.nd.owedUp.length = s.owed_up_len.val := by
      rw [inv.owed_up_eq, List.length_map]; simp [ringElems]
    rcases hown_props.2.2.1 with hst | hst
    · have hnd_t : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = true := hown_props.2.2.2.1.mp hst
      have hrec : { own_new with state := nd.OwnState.Tentative } = own_new := by
        cases own_new; simp at hst; subst hst; rfl
      refine ⟨s4_pre, ?_, rfl, by rw [hs4_ust]; exact inv.owed_up_start_lt, by rw [hs4_ulen]; exact inv.owed_up_len_le, ?_⟩
      · rw [hst]; simp only [Std.bind_ok, uncurry_apply_pair, mem_own_mut, array_as_mut_eq, ho_mut, hlen2, lift,
          Bool.false_eq_true, ↓reduceIte, hrec]
        rfl
      · simp only [reports, hnd_t, ↓reduceIte, List.map_nil, List.append_nil, ite_self]
        rw [hs4_up, hs4_ust, hs4_ulen]; exact inv.owed_up_eq.symm
    · have hnd_f : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = false := hown_props.2.2.2.2.1.mp hst
      have hrec : { own_new with state := nd.OwnState.Assigned } = own_new := by
        cases own_new; simp at hst; subst hst; rfl
      by_cases hulen_lt16 : s4_pre.owed_up_len.val < 16
      · obtain ⟨s', howe_exec, hs'_ust', hs'_len, hs'_eq, hs'_ring⟩ := owe_up_spec s4_pre
          (OwedUp.Address (fictionet_interface_packets.AddressReport.Assigned address))
          (by rw [hs4_ust]; exact inv.owed_up_start_lt) hulen_lt16
        have hcap_up : c.maxOwedUp.any (· ≤ q.nd.owedUp.length) = false := by
          rw [inv.maxOwedUp_eq, hqup_len]; rw [hs4_ulen] at hulen_lt16; simp; omega
        refine ⟨s', ?_, hs'_eq, by rw [hs'_ust', hs4_ust]; exact inv.owed_up_start_lt, by omega, ?_⟩
        · rw [hst]; simp only [Std.bind_ok, uncurry_apply_pair, mem_own_mut, array_as_mut_eq, ho_mut, hlen2, lift,
            ↓reduceIte, hrec]
          change (do let (_, self4) ← Link.owe_up Mem s4_pre _; ok self4) = ok s'
          rw [howe_exec, Std.bind_ok]; simp only [uncurry_apply_pair]
        · simp only [hcap_up, Bool.false_eq_true, ↓reduceIte, reports, hnd_f, List.map_cons, List.map_nil]
          rw [hs'_ring, List.map_append, List.map_singleton, hs4_up, hs4_ust, hs4_ulen, ← inv.owed_up_eq]
          rfl
      · have hnot_lt : ¬ (s4_pre.owed_up_len < OWED_UP) := by
          have h16 : (OWED_UP : Usize).val = 16 := by simp [OWED_UP]
          intro h
          have hlt : s4_pre.owed_up_len.val < OWED_UP.val := h
          omega
        have howe_noop : Link.owe_up Mem s4_pre
            (OwedUp.Address (fictionet_interface_packets.AddressReport.Assigned address)) = ok (false, s4_pre) := by
          unfold Link.owe_up; rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_lt)]
        have hcap_up : c.maxOwedUp.any (· ≤ q.nd.owedUp.length) = true := by
          rw [inv.maxOwedUp_eq, hqup_len]; rw [hs4_ulen] at hulen_lt16; simp; omega
        refine ⟨s4_pre, ?_, rfl, by rw [hs4_ust]; exact inv.owed_up_start_lt, by rw [hs4_ulen]; exact inv.owed_up_len_le, ?_⟩
        · rw [hst]; simp only [Std.bind_ok, uncurry_apply_pair, mem_own_mut, array_as_mut_eq, ho_mut, hlen2, lift,
            ↓reduceIte, hrec]
          change (do let (_, self4) ← Link.owe_up Mem s4_pre _; ok self4) = ok s4_pre
          rw [howe_noop, Std.bind_ok]; simp only [uncurry_apply_pair]
        · simp only [hcap_up, ↓reduceIte]
          rw [hs4_up, hs4_ust, hs4_ulen]; exact inv.owed_up_eq.symm
  obtain ⟨s', hs'_step4, hs'_eq4, hs'_ust, hs'_ulen, hs'_upeq⟩ := howe_step
  -- Full execution of `install`
  have hcond_f : ¬ (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff)) = true) := by
    rw [decide_eq_false haddr_nz, decide_eq_false haddr_ne1, decide_eq_false haddr_nm]; decide
  have hinst_exec : discovery.Link.install Mem s s.now address anycast = ok s' := by
    unfold discovery.Link.install
    rw [hmc_exec, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hcond_f), hprev, Std.bind_ok]
    refine (hkeep_exec _).trans ?_
    rw [hs1a_exec, Std.bind_ok, hs1_wo, Std.bind_ok, hs1_cap, Std.bind_ok,
        ite_eq_right_of_eq_false _ _ (eq_false hs1_len_ne4)]
    refine (hs2_exec _).trans ?_
    rw [hnew_exec, Std.bind_ok]; simp only [uncurry_apply_pair]; exact hs'_step4
  -- Construct RFC post-state `q'` for `Step.request`
  let p_inner : _root_.Link.Calls.Solicited → Bool := fun sol =>
    if sol.target.toList == bytes16 address then
      q.nd.own.any fun o => o.address == sol.target && o.anycast == anycast &&
        match o.status with | .assigned _ => true | .tentative _ => false
    else true
  let q' : _root_.Link.Calls.State :=
    { q with
      dups := q.dups.filter (fun d => d.1.toList != bytes16 address)
      nd := { q.nd with
        own := own'
        owedNa := _root_.Link.Calls.filterAssignedNa own' (q.nd.owedNa.filter p_inner)
        owedUp := if c.maxOwedUp.any (· ≤ q.nd.owedUp.length) then q.nd.owedUp
          else q.nd.owedUp ++ reports.map _root_.Link.Calls.Up.report
        started := fun x => if x.toList = bytes16 address then s.now.val else q.nd.started x
        dadTimes := fun x => if x.toList = bytes16 address then [] else q.nd.dadTimes x
        dadRefused := fun x => if x.toList = bytes16 address then none else q.nd.dadRefused x
        enabled := match q.nd.enabled with | none => some s.now.val | some e => some e
        missedDeadline := m } }
  have hstep : _root_.Link.Calls.Step c q
      (.request s.now.val (.install (bytes16 address) anycast none none) own' reports) q' := by
    have hu_f : _root_.Link.Nd.isUnspecified (ip6Of address) = false := by
      cases h : _root_.Link.Nd.isUnspecified (ip6Of address)
      · rfl
      · exact absurd ((isUnspecified_ip6Of_iff address).mp h) haddr_nz
    have hlb_f : _root_.Link.Nd.isLoopback (ip6Of address) = false := by
      cases h : _root_.Link.Nd.isLoopback (ip6Of address)
      · rfl
      · exact absurd ((isLoopback_ip6Of_iff address).mp h) haddr_ne1
    have hmc_f : _root_.Link.Nd.isMulticast (ip6Of address) = false := isMulticast_ip6Of_false address haddr_nm
    have hall : _root_.Link.Nd.Host.AddressRequestAllowed c.transmits s.now.val q.nd.own
        (.install (bytes16 address) anycast none none) own' reports := by
      left
      refine ⟨ip6Of address, ip6Of_toList address, hu_f, hlb_f, hmc_f, ?_⟩
      dsimp only [own', reports, entry_q]
      cases _root_.Link.Nd.Host.NeedsDad c.transmits anycast <;>
        simp [_root_.Link.Nd.Host.lifetimeOf, _root_.Link.Nd.expiration, _root_.Link.Nd.Host.AddressRequestAllowed]
    have hguard : (c.maxAddrs6.any (· ≤ q.nd.own.length + (q.dups.map Prod.fst).eraseDups.length) = false ∨
        (q.nd.own.any fun o => o.address.toList == bytes16 address) = true ∨
        (q.dups.any fun d => d.1.toList == bytes16 address) = true) := by
      rcases hcap with ⟨i, hi, hget⟩ | hlt4
      · right
        cases hgi : s.nd.own.val[i]? with
        | none => rw [hgi] at hget; cases hget
        | some o =>
          rw [hgi] at hget; simp only [Option.map_some, Option.some.injEq] at hget
          have ho_mem : o ∈ s.nd.own.val.take s.nd.own_len.val :=
            List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hi]; exact hgi)
          cases hst : o.state with
          | Duplicate =>
            right
            obtain ⟨d, hd⟩ := (inv.dups_mem (ip6Of o.address)).mpr ⟨o, ho_mem, hst, rfl⟩
            exact List.any_eq_true.mpr ⟨(ip6Of o.address, d), hd, by rw [hget, ip6Of_toList]; simp⟩
          | Tentative =>
            left
            have hm_q : ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩ ∈ q.nd.own := by
              rw [inv.own_eq]; exact List.mem_filterMap.mpr ⟨o, ho_mem, by simp [hst]⟩
            exact List.any_eq_true.mpr ⟨_, hm_q, by rw [hget, ip6Of_toList]; simp⟩
          | Assigned =>
            left
            have hm_q : ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩ ∈ q.nd.own := by
              rw [inv.own_eq]; exact List.mem_filterMap.mpr ⟨o, ho_mem, by simp [hst]⟩
            exact List.any_eq_true.mpr ⟨_, hm_q, by rw [hget, ip6Of_toList]; simp⟩
      · left
        rw [own_dups_count_eq inv, inv.maxAddrs6_eq]; simp; omega
    refine ⟨by rw [inv.clock_eq], m, hm, Or.inr ⟨hall,
      ⟨⟨ip6Of address, ip6Of_toList address, hu_f, hlb_f, hmc_f⟩, Or.inr ⟨rfl, rfl⟩, hguard⟩, ?_⟩⟩
    dsimp only [q', p_inner]
    rw [state_at_self q s.now.val inv.clock_eq, inv.bareIp_false]
    cases q.nd.enabled <;> rfl
  -- Prove `StateInv c s' q'` from `inv`!
  have hs'_nd : s'.nd = { s.nd with
      own := t_own, own_len := len2, generation := gen2,
      enabled := .Yes, enabled_at := s2.nd.enabled_at, seed := s2.nd.seed,
      solicitations := s2.nd.solicitations, solicit_at := s2.nd.solicit_at,
      rs_delay := s2.nd.rs_delay, last_rs := s2.nd.last_rs } := by
    rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]
  have hs'_keep : s'.medium = s.medium ∧ s'.address = s.address ∧ s'.addresses = s.addresses ∧
      s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧ s'.keep_ms = s.keep_ms ∧
      s'.owed = s1_a.owed ∧ s'.owed_start = s1_a.owed_start ∧ s'.owed_len = s1_a.owed_len ∧
      s'.now = s.now ∧ s'.due = s3.due ∧ s'.unheld_since = s.unheld_since ∧ s'.arp_due = s.arp_due := by
    rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hnot_in_s1 : ∀ o ∈ s1.nd.own.val.take s1.nd.own_len.val, o.address ≠ address := by
    intro o ho; rw [hs1_take] at ho
    have := (List.mem_filter.mp ho).2; simpa using this
  have hown_filter_eq : _root_.Link.Nd.Host.without q.nd.own (ip6Of address) =
      (s1.nd.own.val.take s1.nd.own_len.val).filterMap (fun o =>
        match o.state with
        | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩
        | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
        | .Duplicate => none) := by
    rw [hs1_take]; dsimp only [_root_.Link.Nd.Host.without]; rw [inv.own_eq]
    induction (s.nd.own.val.take s.nd.own_len.val) with
    | nil => rfl
    | cons o os ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases ha : o.address = address
      · have hba : (o.address != address) = false := by simp [ha]
        have hbip : (ip6Of o.address != ip6Of address) = false := by simp [ha]
        rw [hba]; cases o.state <;> simp [hbip, ih]
      · have hba : (o.address != address) = true := by simp [ha]
        have hbip : (ip6Of o.address != ip6Of address) = true := by
          have : ip6Of o.address ≠ ip6Of address := fun e => ha (ip6Of_inj e)
          simp [this]
        rw [hba]; simp only [↓reduceIte, List.filterMap_cons]
        cases o.state <;> simp only [List.filter_cons, hbip, ↓reduceIte, ih]
  have hown_eq' : q'.nd.own = (s'.nd.own.val.take s'.nd.own_len.val).filterMap (fun o =>
      match o.state with
      | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩
      | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
      | .Duplicate => none) := by
    rw [hs'_nd]; dsimp only [q']; rw [ht_own_take, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    dsimp only [own', entry_q]
    rcases hown_props.2.2.1 with hst | hst
    · have hnd_t := hown_props.2.2.2.1.mp hst
      obtain ⟨hdad, -, -⟩ := hown_props.2.2.2.2.2 hst
      simp only [hnd_t, ↓reduceIte, hst, hown_props.1, hown_props.2.1, hdad]
      rw [← hown_filter_eq]; rfl
    · have hnd_f := hown_props.2.2.2.2.1.mp hst
      simp only [hnd_f, Bool.false_eq_true, ↓reduceIte, hst, hown_props.1, hown_props.2.1]
      rw [← hown_filter_eq]
  have hbytes_eq_iff : ∀ a : _root_.Link.Nd.Ip6, a.toList = bytes16 address ↔ a = ip6Of address := by
    intro a; constructor
    · intro he
      apply Vector.ext; intro j hj
      have h1 := congrArg (·[j]?) (he.trans (ip6Of_toList address).symm)
      have h2 : a.toList[j]? = some a[j] := by rw [List.getElem?_eq_getElem (by simp; exact hj), Vector.getElem_toList]
      have h3 : (ip6Of address).toList[j]? = some (ip6Of address)[j] := by rw [List.getElem?_eq_getElem (by simp; exact hj), Vector.getElem_toList]
      rw [h2, h3] at h1; exact Option.some.inj h1
    · intro h; rw [h]; exact ip6Of_toList address
  -- `owed_nd_rel`: exact match between `keep_na` and `Step.request`'s two-stage NA filter!
  have howed_nd' : ∃ dropped live, q'.nd.owedNa.Perm (dropped ++ live) ∧
      (∀ x ∈ dropped, q'.nd.missedDeadline = true ∨
        ((q'.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q'.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s'.now.val)) ∧
      List.Forall₂ (NdNaRel c q' s'.address)
        (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live := by
    obtain ⟨dr, lv, hp, hd, hl⟩ := inv.owed_nd_rel
    let p_new : _root_.Link.Calls.Solicited → Bool := fun sol =>
      own'.any fun o => o.address == sol.target && match o.status with
        | .assigned _ => true | .tentative _ => false
    let p_comb : _root_.Link.Calls.Solicited → Bool := fun sol => p_inner sol && p_new sol
    have hperm_f : q'.nd.owedNa.Perm (dr.filter p_comb ++ lv.filter p_comb) := by
      dsimp only [q', _root_.Link.Calls.filterAssignedNa]
      rw [← List.filter_append, List.filter_filter]
      have h1 := (hp.filter p_inner).filter p_new
      rw [List.filter_filter, List.filter_filter] at h1
      have hcomm : (fun a => p_new a && p_inner a) = p_comb := by
        funext a; exact Bool.and_comm _ _
      rw [← hcomm]
      exact h1
    have hdrop_f : ∀ x ∈ dr.filter p_comb, q'.nd.missedDeadline = true ∨
        ((q'.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q'.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s'.now.val) := by
      intro x hx
      obtain ⟨hx_dr, hx_pc⟩ := List.mem_filter.mp hx
      have hx_p : p_new x = true := (Bool.and_eq_true _ _).mp hx_pc |>.2
      rcases hd x hx_dr with hmd | ⟨hany, hsrc, hexp⟩
      · exact Or.inl (hm.mpr (Or.inl hmd))
      · right; refine ⟨?_, hsrc, by rw [hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact hexp⟩
        by_cases hxa : x.target = ip6Of address
        · have hnd_f : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = false := by
            by_contra hnd_t
            have ht : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = true := by
              cases h : _root_.Link.Nd.Host.NeedsDad c.transmits anycast
              · exact absurd h hnd_t
              · rfl
            obtain ⟨o, ho, hop⟩ := List.any_eq_true.mp hx_p
            dsimp only [own'] at ho; simp only [ht, ↓reduceIte, List.mem_append, List.mem_singleton] at ho
            rcases ho with ho_w | rfl
            · obtain ⟨_, hne⟩ := List.mem_filter.mp ho_w
              simp only [Bool.and_eq_true, beq_iff_eq] at hop
              rw [hop.1, hxa] at hne; simp only [bne_self_eq_false, Bool.false_eq_true] at hne
            · simp only [entry_q, Bool.and_false, Bool.false_eq_true] at hop
          have hany_t : anycast = true := by
            unfold _root_.Link.Nd.Host.NeedsDad at hnd_f
            have ht1 : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
            rw [ht1] at hnd_f; cases anycast <;> simp only [bne_iff_ne, ne_eq, Nat.one_ne_zero, not_false_eq_true,
              decide_true, Bool.not_true, Bool.not_false, Bool.true_and, Bool.and_false, Bool.and_true] at hnd_f ⊢
            cases hnd_f
          refine List.any_eq_true.mpr ⟨entry_q (.assigned false), ?_, by simp only [entry_q, hxa, hany_t, beq_self_eq_true, Bool.and_self]⟩
          dsimp only [q', own']; simp only [hnd_f, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton, or_true]
        · obtain ⟨o, ho, hop⟩ := List.any_eq_true.mp hany
          simp only [Bool.and_eq_true, beq_iff_eq] at hop
          refine List.any_eq_true.mpr ⟨o, ?_, by simp [hop]⟩
          dsimp only [q', own']
          split_ifs <;> exact List.mem_append_left _ (List.mem_filter.mpr ⟨ho, by simp [hop.1, hxa]⟩)
    have hl_f : List.Forall₂ (NdNaRel c q' s'.address)
        (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) (lv.filter p_comb) := by
      rw [hs'_keep.2.1, hs'_keep.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.1, hs1a_nds]
      have hgen : ∀ (xs : List ndwire.NdOut) (ys : List _root_.Link.Calls.Solicited),
          List.Forall₂ (NdNaRel c q s.address) xs ys →
          List.Forall₂ (NdNaRel c q' s.address)
            (if keep_na = true then xs else xs.filter (fun out => out.source != address)) (ys.filter p_comb) := by
        intro xs ys hxy
        induction hxy with
        | nil => simp
        | @cons out sol xs' ys' hrel _ ih =>
          obtain ⟨r1, ⟨tgt, htgt_ip, hhdr, hsrc_eq⟩, r3, r4, r5, r6, hass, rrest⟩ := hrel
          by_cases heq : out.source = address
          · have htarget : sol.target = ip6Of address := by rw [← htgt_ip, ← hsrc_eq, heq]
            have hblist : (sol.target.toList == bytes16 address) = true := by
              simp [htarget, ip6Of_toList]
            cases hk : keep_na with
            | true =>
              obtain ⟨hany_t, hq_any⟩ := hkeep_q_iff.mp hk
              have hnd_f : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = false := by
                simp [_root_.Link.Nd.Host.NeedsDad, hany_t]
              have hp_in : p_inner sol = true := by
                dsimp only [p_inner]; rw [hblist, ite_eq_left rfl, htarget]; exact hq_any
              have hp_nw : p_new sol = true := by
                dsimp only [p_new, own']; simp only [hnd_f, Bool.false_eq_true, ↓reduceIte]
                exact List.any_eq_true.mpr ⟨entry_q (.assigned false), by simp, by simp [entry_q, htarget]⟩
              have hp_cb : p_comb sol = true := by simp [p_comb, hp_in, hp_nw]
              have hany_q' : (q'.nd.own.any fun o => o.address == sol.target && o.anycast) = true := by
                dsimp only [q', own']; simp only [hnd_f, Bool.false_eq_true, ↓reduceIte]
                exact List.any_eq_true.mpr ⟨entry_q (.assigned false), by simp, by simp [entry_q, htarget, hany_t]⟩
              have hany_q : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true := by
                obtain ⟨o, ho, hop⟩ := List.any_eq_true.mp hq_any
                simp only [Bool.and_eq_true, beq_iff_eq] at hop
                exact List.any_eq_true.mpr ⟨o, ho, by simp [htarget, hop.1.1, hop.1.2, hany_t]⟩
              have hany_eq : (q'.nd.own.any fun o => o.address == sol.target && o.anycast) =
                  (q.nd.own.any fun o => o.address == sol.target && o.anycast) := by rw [hany_q', hany_q]
              simp only [hk, List.filter_cons, hp_cb, ↓reduceIte] at ih ⊢
              refine .cons ?_ ih
              refine ⟨r1, ⟨tgt, htgt_ip, ?_, hsrc_eq⟩, ?_, ?_, ?_, ?_, ?_, rrest⟩
              · dsimp only [q']; rw [hany_eq]; exact hhdr
              · dsimp only [q']; rw [hany_eq]; exact r3
              · dsimp only [q']; rw [hany_eq]; exact r4
              · dsimp only [q']; rw [hany_eq]; exact r5
              · dsimp only [q']; rw [hany_eq]; exact r6
              · unfold _root_.Link.Calls.NdState.assigned; exact hp_nw
            | false =>
              have hp_cb : p_comb sol = false := by
                by_cases hany_t : anycast = true
                · have hq_any_f : (q.nd.own.any fun o => o.address == ip6Of address && o.anycast == anycast &&
                      match o.status with | .assigned _ => true | .tentative _ => false) = false := by
                    cases h : (q.nd.own.any fun o => o.address == ip6Of address && o.anycast == anycast &&
                        match o.status with | .assigned _ => true | .tentative _ => false)
                    · rfl
                    · have hk_t := hkeep_q_iff.mpr ⟨hany_t, h⟩; rw [hk] at hk_t; cases hk_t
                  have hp_in : p_inner sol = false := by
                    dsimp only [p_inner]; rw [hblist, ite_eq_left rfl, htarget]; exact hq_any_f
                  simp [p_comb, hp_in]
                · have hany_f : anycast = false := Bool.eq_false_iff.mpr hany_t
                  have hnd_t : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = true := by
                    unfold _root_.Link.Nd.Host.NeedsDad
                    have ht1 : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
                    rw [ht1, hany_f]; rfl
                  have hp_nw : p_new sol = false := by
                    dsimp only [p_new, own']
                    simp only [hnd_t, ↓reduceIte, List.any_eq_false, List.mem_append, List.mem_singleton]
                    intro o ho
                    rcases ho with ho_w | rfl
                    · obtain ⟨_, hne⟩ := List.mem_filter.mp ho_w
                      have hne' : o.address ≠ ip6Of address := by simpa using hne
                      simp [htarget, hne']
                    · simp [entry_q]
                  simp [p_comb, hp_nw]
              simp only [hk, List.filter_cons, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hp_cb] at ih ⊢
              exact ih
          · have hne_ip : sol.target ≠ ip6Of address := fun e => heq (by rw [hsrc_eq]; exact ip6Of_inj (htgt_ip.trans e))
            have hblist : (sol.target.toList == bytes16 address) = false := by
              rw [beq_eq_false_iff_ne]; intro e; exact hne_ip ((hbytes_eq_iff sol.target).mp e)
            have hp_in : p_inner sol = true := by dsimp only [p_inner]; rw [hblist]; rfl
            have hp_nw : p_new sol = true := by
              dsimp only [p_new, own']
              unfold _root_.Link.Calls.NdState.assigned at hass
              obtain ⟨o, ho, hop⟩ := List.any_eq_true.mp hass
              simp only [Bool.and_eq_true, beq_iff_eq] at hop
              refine List.any_eq_true.mpr ⟨o, ?_, by simp only [Bool.and_eq_true, beq_iff_eq]; exact hop⟩
              split_ifs <;> exact List.mem_append_left _ (List.mem_filter.mpr ⟨ho, by simp [hop.1, hne_ip]⟩)
            have hp_cb : p_comb sol = true := by simp [p_comb, hp_in, hp_nw]
            have hany_eq : (q'.nd.own.any fun o => o.address == sol.target && o.anycast) =
                (q.nd.own.any fun o => o.address == sol.target && o.anycast) := by
              rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
              constructor
              · rintro ⟨o, ho, h1, h2⟩
                dsimp only [q', own'] at ho
                split_ifs at ho
                all_goals
                  rcases List.mem_append.mp ho with ho_w | ho_s
                  · exact ⟨o, (List.mem_filter.mp ho_w).1, h1, h2⟩
                  · simp only [List.mem_singleton] at ho_s; subst ho_s; exact absurd h1.symm hne_ip
              · rintro ⟨o, ho, h1, h2⟩
                refine ⟨o, ?_, h1, h2⟩
                dsimp only [q', own']
                split_ifs <;> exact List.mem_append_left _ (List.mem_filter.mpr ⟨ho, by simp [h1, hne_ip]⟩)
            have hba : (out.source != address) = true := by simp [heq]
            have hrel' : NdNaRel c q' s.address out sol := by
              refine ⟨r1, ⟨tgt, htgt_ip, ?_, hsrc_eq⟩, ?_, ?_, ?_, ?_, ?_, rrest⟩
              · dsimp only [q']; rw [hany_eq]; exact hhdr
              · dsimp only [q']; rw [hany_eq]; exact r3
              · dsimp only [q']; rw [hany_eq]; exact r4
              · dsimp only [q']; rw [hany_eq]; exact r5
              · dsimp only [q']; rw [hany_eq]; exact r6
              · unfold _root_.Link.Calls.NdState.assigned; exact hp_nw
            cases hk : keep_na with
            | true =>
              simp only [hk, List.filter_cons, hp_cb, ↓reduceIte] at ih ⊢
              exact .cons hrel' ih
            | false =>
              simp only [hk, List.filter_cons, hba, hp_cb, Bool.false_eq_true, ↓reduceIte] at ih ⊢
              exact .cons hrel' ih
      exact hgen _ _ hl
    exact ⟨dr.filter p_comb, lv.filter p_comb, hperm_f, hdrop_f, hl_f⟩
  have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
  have hrs_post : RsFieldsUnchangedOrCleared s s' ∨
      (s'.nd.solicitations = 0#u8 ∧
        s'.nd.solicit_at.val = activeAt (s'.nd.enabled_at.val + s'.nd.rs_delay.val)) := by
    cases he : s1.nd.enabled with
    | No =>
      rw [he] at hs2_en
      right; rw [hs'_nd]
      exact ⟨hs2_en.2.1, hs2_sol_act he⟩
    | Yes =>
      rw [he] at hs2_en
      left; unfold RsFieldsUnchangedOrCleared; rw [hs'_nd]
      exact ⟨hs2_en.2.1.trans (by rw [hs1_nd_eq]), hs2_en.1.trans (by rw [hs1_nd_eq]),
        hs2_en.2.2.2.1.trans (by rw [hs1_nd_eq]), hs2_en.2.2.2.2.trans (by rw [hs1_nd_eq]),
        Or.inl (hs2_en.2.2.1.trans (by rw [hs1_nd_eq]))⟩
  refine ⟨s', own', reports, q', hinst_exec, hstep, hrs_post, ?_⟩
  exact
    { hinv_m with
      medium := by rw [hs'_keep.1]; exact inv.medium
      station_hw := by rw [hs'_keep.2.1]; exact inv.station_hw
      station_mac := by rw [hs'_keep.2.1]; exact inv.station_mac
      station_timeout := by rw [hs'_keep.2.2.2.2.2.1]; exact inv.station_timeout
      station_broadcasts := by rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]; exact inv.station_broadcasts
      nb_arp_unresolved_wanted := by rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]; exact inv.nb_arp_unresolved_wanted
      nb_arp_attempts := by rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]; exact inv.nb_arp_attempts
      nb_arp_waiting := by rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]; exact inv.nb_arp_waiting
      nb_arp_cooldown := by rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]; exact inv.nb_arp_cooldown
      keep_ms_eq := by rw [hs'_keep.2.2.2.2.2.1]; exact inv.keep_ms_eq
      transmits_eq := by rw [hs'_nd]; exact inv.transmits_eq
      dad_one := by rw [hs'_nd]; exact inv.dad_one
      loopback_s := by rw [hs'_nd]; exact inv.loopback_s
      clock_eq := by rw [hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.clock_eq
      addrs4_len := by rw [hs'_keep.2.2.2.1]; exact inv.addrs4_len
      addrs4_nodup := by rw [hs'_keep.2.2.1, hs'_keep.2.2.2.1]; exact inv.addrs4_nodup
      addrs4_eq := by rw [hs'_keep.2.2.1, hs'_keep.2.2.2.1]; exact inv.addrs4_eq
      nb_nodup := by rw [hs'_keep.2.2.2.2.1]; exact inv.nb_nodup
      nb_resolved_in_table := by rw [hs'_keep.2.2.2.2.1, hs'_keep.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_resolved_in_table
      table_in_nb := by rw [hs'_keep.2.2.2.2.1, hs'_keep.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_in_nb
      table_pro := by rw [hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.table_pro
      asked_bound := by rw [hs'_keep.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.asked_bound
      nb_asked_le := by rw [hs'_keep.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_asked_le
      unheld_le := by rw [hs'_keep.2.2.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.unheld_le
      arp_due_bound := by rw [hs'_keep.2.2.2.1, hs'_keep.2.2.2.2.1, hs'_keep.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.2.2.2.2]; exact inv.arp_due_bound
      nb_want_unicast := by rw [hs'_keep.2.2.2.2.1]; exact inv.nb_want_unicast
      owed_start_lt := by rw [hs'_keep.2.2.2.2.2.2.2.1]; exact hs1a_ost
      owed_len_le := by rw [hs'_keep.2.2.2.2.2.2.2.2.1]; exact hs1a_olen
      owed_arp_rel := by
        rw [hs'_keep.2.1, hs'_keep.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.1, hs'_keep.2.2.2.2.2.2.2.2.1, hs1a_arps]
        exact inv.owed_arp_rel
      owed_nd_rel := howed_nd'
      owed_up_start_lt := hs'_ust
      owed_up_len_le := hs'_ulen
      owed_up_eq := hs'_upeq.symm
      own_len_le := by rw [hs'_nd]; dsimp only; omega
      own_nonzero := by
        intro j hj o hget; rw [hs'_nd] at hj hget; dsimp only at hj hget
        rw [ht_own_val] at hget
        by_cases hje : j = s1.nd.own_len.val
        · subst hje; rw [List.getElem?_set_self (by rw [s1.nd.own.property]; exact hs1_len_lt4)] at hget
          cases hget; rw [hown_props.1]; exact ⟨haddr_nz, haddr_ne1, haddr_nm⟩
        · rw [List.getElem?_set_ne (Ne.symm hje)] at hget
          obtain ⟨j', hj', hget'⟩ := hmem_s1 j (by omega) o hget
          exact inv.own_nonzero j' hj' o hget'
      own_nodup := by
        rw [hs'_nd]; dsimp only; rw [ht_own_take, List.map_append, List.map_singleton, List.nodup_append]
        have hs1_nodup : ((s1.nd.own.val.take s1.nd.own_len.val).map nd.Own.address).Nodup := by
          rw [hs1_take]; exact inv.own_nodup.sublist (List.Sublist.map nd.Own.address List.filter_sublist)
        refine ⟨hs1_nodup, List.nodup_singleton _, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ha
        rw [hown_props.1]; exact hnot_in_s1 o ho
      own_eq := hown_eq'
      dups_mem := by
        intro a; rw [hs'_nd]; dsimp only [q']; rw [ht_own_take, hs1_take]
        constructor
        · rintro ⟨d, hd⟩
          obtain ⟨hd_in, hd_ne⟩ := List.mem_filter.mp hd
          obtain ⟨o, ho, hst, hip⟩ := (inv.dups_mem a).mp ⟨d, hd_in⟩
          refine ⟨o, List.mem_append_left _ (List.mem_filter.mpr ⟨ho, ?_⟩), hst, hip⟩
          have hne_list : a.toList ≠ bytes16 address := by simpa using hd_ne
          have hne_u : o.address ≠ address := fun e => hne_list (by rw [← hip, e]; exact ip6Of_toList address)
          simp [hne_u]
        · rintro ⟨o, ho, hst, hip⟩
          rcases List.mem_append.mp ho with ho1 | hos
          · obtain ⟨ho_in, ho_ne⟩ := List.mem_filter.mp ho1
            obtain ⟨d, hd⟩ := (inv.dups_mem a).mpr ⟨o, ho_in, hst, hip⟩
            refine ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩⟩
            have hne_u : o.address ≠ address := by simpa using ho_ne
            have hne_list : a.toList ≠ bytes16 address := fun e => hne_u (ip6Of_inj (hip.trans ((hbytes_eq_iff a).mp e)))
            simp [hne_list]
          · simp only [List.mem_singleton] at hos; subst hos
            rcases hown_props.2.2.1 with h | h <;> rw [h] at hst <;> cases hst
      dups_false := fun p hp => inv.dups_false p (List.mem_filter.mp hp).1
      own_dad_inv := by
        intro j hj o hget hst; rw [hs'_nd] at hj hget ⊢; dsimp only at hj hget ⊢
        rw [ht_own_val] at hget; rw [hs'_keep.2.2.2.2.2.2.2.2.2.1]
        by_cases hje : j = s1.nd.own_len.val
        · subst hje; rw [List.getElem?_set_self (by rw [s1.nd.own.property]; exact hs1_len_lt4)] at hget
          cases hget
          obtain ⟨hdad, hdlv, hnv⟩ := hown_props.2.2.2.2.2 hst
          have hip_list : (ip6Of own_new.address).toList = bytes16 address := by rw [hown_props.1]; exact ip6Of_toList address
          refine ⟨by rw [hdad]; decide, by rw [hdad], by dsimp only [q']; simp [hip_list],
            fun _ => ⟨by dsimp only [q']; simp [hip_list], by dsimp only [q']; simp [hip_list, hdlv, ownRetryAt, hnv]⟩,
            fun h1 => by rw [hdad] at h1; cases h1⟩
        · rw [List.getElem?_set_ne (Ne.symm hje)] at hget
          have hj_lt1 : j < s1.nd.own_len.val := by omega
          have ho_mem : o ∈ s1.nd.own.val.take s1.nd.own_len.val :=
            List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj_lt1]; exact hget)
          have hne_addr : o.address ≠ address := hnot_in_s1 o ho_mem
          have hne_list : (ip6Of o.address).toList ≠ bytes16 address := fun e =>
            hne_addr (ip6Of_inj ((hbytes_eq_iff (ip6Of o.address)).mp e))
          obtain ⟨j', hj', hget'⟩ := hmem_s1 j hj_lt1 o hget
          simpa [q', hne_list] using inv.own_dad_inv j' hj' o hget' hst
      own_refused_inv := by
        intro j hj o hget hst; rw [hs'_nd] at hj hget; dsimp only at hj hget ⊢
        rw [ht_own_val] at hget; rw [hs'_keep.2.2.2.2.2.2.2.2.2.1]
        by_cases hje : j = s1.nd.own_len.val
        · subst hje; rw [List.getElem?_set_self (by rw [s1.nd.own.property]; exact hs1_len_lt4)] at hget
          cases hget
          obtain ⟨-, -, hnv⟩ := hown_props.2.2.2.2.2 hst
          have hip_list : (ip6Of own_new.address).toList = bytes16 address := by
            rw [hown_props.1]; exact ip6Of_toList address
          refine ⟨by dsimp only [q']; simp [hip_list, hnv], fun t ht => by rw [hnv] at ht; cases ht⟩
        · rw [List.getElem?_set_ne (Ne.symm hje)] at hget
          have hj_lt1 : j < s1.nd.own_len.val := by omega
          have ho_mem : o ∈ s1.nd.own.val.take s1.nd.own_len.val :=
            List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj_lt1]; exact hget)
          have hne_addr : o.address ≠ address := hnot_in_s1 o ho_mem
          have hne_list : (ip6Of o.address).toList ≠ bytes16 address := fun e =>
            hne_addr (ip6Of_inj ((hbytes_eq_iff (ip6Of o.address)).mp e))
          obtain ⟨j', hj', hget'⟩ := hmem_s1 j hj_lt1 o hget
          simpa [q', hne_list] using inv.own_refused_inv j' hj' o hget' hst
      active_count_lt := by rw [hs'_nd]; exact inv.active_count_lt
      cache_nodup := by rw [hs'_nd]; exact inv.cache_nodup
      cache_nonmcast := by rw [hs'_nd]; exact inv.cache_nonmcast
      cache_eq := by rw [hs'_nd]; exact inv.cache_eq
      cache_fields := by
        intro n hn hnz; rw [hs'_nd] at hn
        have hdl : cacheDeadline s'.nd n = cacheDeadline s.nd n := by unfold cacheDeadline; rw [hs'_nd]
        rw [hdl, hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.cache_fields n hn hnz
      cache_failed := by rw [hs'_nd]; exact inv.cache_failed
      nd_cooldown := by rw [hs'_nd, hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.nd_cooldown
      owedNs_perm := by rw [hs'_nd]; exact inv.owedNs_perm
      nsTimes_bound := by rw [hs'_nd]; exact inv.nsTimes_bound
      ns_unheld_le := by rw [hs'_nd, hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.ns_unheld_le
      cache_spaced_le_since := by rw [hs'_nd]; exact inv.cache_spaced_le_since
      retransChangedAt_le := by rw [hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.retransChangedAt_le
      routers_nodup := by rw [hs'_nd]; exact inv.routers_nodup
      routers_eq := by rw [hs'_nd]; exact inv.routers_eq
      routers_fields := by rw [hs'_nd, hs'_keep.2.2.2.2.2.2.2.2.2.1]; exact inv.routers_fields
      dests_nodup := by rw [hs'_nd]; exact inv.dests_nodup
      dests_nonmcast := by rw [hs'_nd]; exact inv.dests_nonmcast
      dest_next_lt := by rw [hs'_nd]; exact inv.dest_next_lt
      dests_eq := by rw [hs'_nd]; exact inv.dests_eq
      vars_eq := by rw [hs'_nd]; exact inv.vars_eq
      mtu_bounds := by rw [hs'_nd]; exact inv.mtu_bounds
      retrans_bounds := by rw [hs'_nd]; exact inv.retrans_bounds
      reachable_bounds := by rw [hs'_nd]; exact inv.reachable_bounds
      enabled_eq := by
        rw [hs'_nd]; dsimp only [q']
        have hen_s1 : s1.nd.enabled = s.nd.enabled ∧ s1.nd.enabled_at = s.nd.enabled_at := by
          rw [hs1_nd_eq]; exact ⟨rfl, rfl⟩
        have hqen := inv.enabled_eq
        cases he : s.nd.enabled with
        | No =>
          rw [he] at hqen; rw [hqen]
          have h1 : s1.nd.enabled = .No := hen_s1.1.trans he
          rw [h1] at hs2_en; rw [hs2_en.1]
        | Yes =>
          rw [he] at hqen; rw [hqen]
          have h1 : s1.nd.enabled = .Yes := hen_s1.1.trans he
          rw [h1] at hs2_en; rw [hs2_en.1, hen_s1.2]
      enabled_inv := by
        rw [hs'_nd, hs'_keep.2.2.2.2.2.2.2.2.2.1]; dsimp only
        refine ⟨fun h => (nomatch h), fun _ => ?_⟩
        have hen_s1 : s1.nd.enabled = s.nd.enabled := by rw [hs1_nd_eq]
        cases he : s1.nd.enabled with
        | No => rw [he] at hs2_en; exact ⟨by rw [hs2_en.1], hs2_en.2.2.1, hs2_en.2.2.2.1⟩
        | Yes =>
          rw [he] at hs2_en
          have h1 := inv.enabled_inv.2 (hen_s1.symm.trans he)
          have hea : s1.nd.enabled_at = s.nd.enabled_at := by rw [hs1_nd_eq]
          have hrd : s1.nd.rs_delay = s.nd.rs_delay := by rw [hs1_nd_eq]
          exact ⟨by rw [hs2_en.1, hea]; exact h1.1, by rw [hs2_en.2.2.2.1, hrd]; exact h1.2.1, by rw [hs2_en.2.2.2.1, hrd]; exact h1.2.2⟩
      rs_len := by
        rw [hs'_nd, hs'_keep.2.2.2.2.2.2.2.2.2.1]; dsimp only [q']
        have hen_s1 : s1.nd.enabled = s.nd.enabled := by rw [hs1_nd_eq]
        cases he : s1.nd.enabled with
        | No =>
          rw [he] at hs2_en
          have h0 : s.nd.solicitations = 0#u8 := inv.enabled_inv.1 (hen_s1.symm.trans he)
          rw [hs2_en.2.1, ← h0]; exact inv.rs_len
        | Yes =>
          rw [he] at hs2_en
          have hsol : s1.nd.solicitations = s.nd.solicitations := by rw [hs1_nd_eq]
          rw [hs2_en.2.1, hsol]; exact inv.rs_len
      rs_last := by
        rw [hs'_nd, hs'_keep.2.2.2.2.2.2.2.2.2.1]; dsimp only [q']
        cases he : s1.nd.enabled with
        | No =>
          rw [he] at hs2_en
          exact ⟨fun _ => hs2_en.2.2.2.2, fun h => absurd hs2_en.2.1 h⟩
        | Yes =>
          rw [he] at hs2_en
          have hsol : s1.nd.solicitations = s.nd.solicitations := by rw [hs1_nd_eq]
          have hlrs : s1.nd.last_rs = s.nd.last_rs := by rw [hs1_nd_eq]
          rw [hs2_en.2.1, hsol, hs2_en.2.2.2.2, hlrs]; exact inv.rs_last
      rs_solicit_at := by
        rw [hs'_nd]; dsimp only [q']; intro hne
        have hen_s1 : s1.nd.enabled = s.nd.enabled := by rw [hs1_nd_eq]
        cases he : s1.nd.enabled with
        | No =>
          rw [he] at hs2_en
          have h0 : s.nd.solicitations = 0#u8 := inv.enabled_inv.1 (hen_s1.symm.trans he)
          have hrs_nil : q.nd.rs = [] := List.eq_nil_of_length_eq_zero (by have := inv.rs_len.1; rw [h0] at this; exact this)
          rw [hrs_nil, hs2_en.1]
          refine ⟨rfl, ⟨by simp, by simp, .nil, by simp⟩, fun a ha => ?_, by simp⟩
          have hle := inv.rs_len.2.2 a ha
          have h1 := hs2_en.2.2.1
          omega
        | Yes =>
          rw [he] at hs2_en
          have hea : s1.nd.enabled_at = s.nd.enabled_at := by rw [hs1_nd_eq]
          have hrd : s1.nd.rs_delay = s.nd.rs_delay := by rw [hs1_nd_eq]
          have hsa : s1.nd.solicit_at = s.nd.solicit_at := by rw [hs1_nd_eq]
          rw [hs2_en.1, hea, hs2_en.2.2.2.1, hrd]
          exact ⟨rfl, (inv.rs_solicit_at (by rw [← hsa, ← hs2_en.2.2.1]; exact hne)).2⟩
      due_bound := by
        unfold dueBound; rw [hs'_nd, hs'_keep.2.2.2.2.2.2.2.2.2.2.1]; dsimp only
        have hdb1 := hs1_due_b
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro j hj o hget hst
          rw [ht_own_val] at hget
          by_cases hje : j = s1.nd.own_len.val
          · subst hje; rw [List.getElem?_set_self (by rw [s1.nd.own.property]; exact hs1_len_lt4)] at hget
            cases hget; exact hs3_eq_due.2.2 hst
          · rw [List.getElem?_set_ne (Ne.symm hje)] at hget
            have := hdb1.2.1 j (by omega) o hget hst; omega
        · intro n hn hnz
          have h1 := hdb1.2.2.1 n (by rw [hs1_nd_eq]; exact hn) hnz
          have hns_eq : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_nd_eq]
          rw [hns_eq] at h1
          exact ⟨by omega, fun hwn => by have := h1.2 hwn; omega⟩
        · intro r hr hnz
          have := hdb1.2.2.2 r (by rw [hs1_nd_eq]; exact hr) hnz; omega }

/-- Unconditional full spec for `discovery.Link.request` (handles every
`AddressRequest`, including unsupported finite lifetimes, invalid addresses,
and full address tables as clean no-ops). -/
theorem request_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (rq : fictionet_interface_packets.AddressRequest) :
    ∃ s' own' reports q',
      discovery.Link.request Mem s s.now rq = ok s' ∧
      _root_.Link.Calls.Step c q
        (.request s.now.val (readAddressRequest rq) own' reports) q' ∧
      (RsFieldsUnchangedOrCleared s s' ∨
        (s'.nd.solicitations = 0#u8 ∧
          s'.nd.solicit_at.val = activeAt (s'.nd.enabled_at.val + s'.nd.rs_delay.val))) ∧
      StateInv c s' q' := by
  cases rq with
  | Install address anycast pref val =>
    obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
    let q_noop : _root_.Link.Calls.State := { q.at s.now.val with nd := { q.nd with missedDeadline := m } }
    have hinv_noop : StateInv c s q_noop := by
      have hq : q_noop = { q with nd := { q.nd with missedDeadline := m } } := by
        dsimp only [q_noop]; rw [state_at_self q s.now.val inv.clock_eq]
      rw [hq]; exact inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
    have hrs_self : RsFieldsUnchangedOrCleared s s := ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
    by_cases hlife : pref.isSome ∨ val.isSome
    · have hb_life : (pref.isSome || val.isSome) = true := by
        rcases hlife with h | h <;> simp [h]
      have hreq : discovery.Link.request Mem s s.now (.Install address anycast pref val) = ok s := by
        unfold discovery.Link.request
        simp [core.option.Option.is_some, hb_life]
      have hlife' : (pref.map (·.val)).isSome ∨ (val.map (·.val)).isSome := by
        rcases hlife with h | h <;> simp [h]
      refine ⟨s, q.nd.own, [], q_noop, hreq, ?_, Or.inl hrs_self, hinv_noop⟩
      exact ⟨by rw [inv.clock_eq], m, hm, Or.inl ⟨Or.inr (Or.inl ⟨inv.supportsLifetimes_eq, hlife'⟩), rfl, rfl, rfl⟩⟩
    · have hp : pref = none := by cases pref with | none => rfl | some _ => exfalso; exact hlife (Or.inl rfl)
      have hv : val = none := by cases val with | none => rfl | some _ => exfalso; exact hlife (Or.inr rfl)
      subst hp; subst hv
      have hreq_eq : discovery.Link.request Mem s s.now (.Install address anycast none none) =
          discovery.Link.install Mem s s.now address anycast := by
        unfold discovery.Link.request
        simp [core.option.Option.is_some]
      rw [hreq_eq]
      by_cases hbad : address = 0#u128 ∨ address = 1#u128 ∨ address.val / 2 ^ 120 = 0xff
      · obtain ⟨hmc_exec, hmc_eq⟩ := is_multicast_spec address
        have hcond_t : ((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff)) = true := by
          rcases hbad with rfl | rfl | hm'
          · simp
          · simp
          · simp only [hm', decide_true, Bool.or_true]
        have hinst : discovery.Link.install Mem s s.now address anycast = ok s := by
          unfold discovery.Link.install
          rw [hmc_exec, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hcond_t)]
        have hinv_a : ¬ ∃ addr : _root_.Link.Nd.Ip6, addr.toList = bytes16 address ∧
            _root_.Link.Nd.isUnspecified addr = false ∧ _root_.Link.Nd.isLoopback addr = false ∧
            _root_.Link.Nd.isMulticast addr = false := by
          rintro ⟨addr, hlist, hu, hlb, hmc⟩
          have heq : addr = ip6Of address := Vector.ext fun i hi => by
            have := congrArg (fun l => l[i]?) (hlist.trans (ip6Of_toList address).symm)
            simpa [hi] using this
          subst heq
          rcases hbad with rfl | rfl | hm'
          · exact absurd ((isUnspecified_ip6Of_iff 0#u128).mpr rfl) (by rw [hu]; decide)
          · exact absurd ((isLoopback_ip6Of_iff 1#u128).mpr rfl) (by rw [hlb]; decide)
          · have hmc_t : _root_.Link.Nd.isMulticast (ip6Of address) = true :=
              (isMulticast_ip6Of_iff address).mpr hm'
            rw [hmc_t] at hmc; cases hmc
        refine ⟨s, q.nd.own, [], q_noop, hinst, ?_, Or.inl hrs_self, hinv_noop⟩
        exact ⟨by rw [inv.clock_eq], m, hm, Or.inl ⟨Or.inl hinv_a, rfl, rfl, rfl⟩⟩
      · push Not at hbad
        obtain ⟨haddr_nz, haddr_ne1, haddr_nm⟩ := hbad
        by_cases hcap : (∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some address) ∨
            s.nd.own_len.val < 4
        · exact install_spec inv address anycast ⟨haddr_nz, haddr_ne1, haddr_nm, hcap⟩
        · push Not at hcap
          obtain ⟨hnot_in, hlen_ge4⟩ := hcap
          have hlen_eq4 : s.nd.own_len.val = 4 := Nat.le_antisymm inv.own_len_le hlen_ge4
          have hnot_mem : ∀ o ∈ s.nd.own.val.take s.nd.own_len.val, o.address ≠ address := by
            intro o ho heq
            obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ho
            have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
            rw [List.length_take, hown4, Nat.min_eq_left inv.own_len_le] at hi
            have hgi : s.nd.own.val[i]? = some o := by
              rw [← List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (by rw [List.length_take, hown4]; omega)]
              exact congrArg some hget
            exact hnot_in i hi (by simp [hgi, heq])
          obtain ⟨hmc_exec, _⟩ := is_multicast_spec address
          have hcond_f : ¬ (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff)) = true) := by
            rw [decide_eq_false haddr_nz, decide_eq_false haddr_ne1, decide_eq_false haddr_nm]; decide
          obtain ⟨prev, hprev, hprev_le, hprev_ne, hprev_lt⟩ := own_place_spec s.nd address inv.own_len_le
          have hprev_eq : prev = s.nd.own_len := by
            by_contra hne
            have hlt : prev.val < s.nd.own_len.val := by
              have : prev.val ≠ s.nd.own_len.val := fun e => hne (UScalar.eq_of_val_eq e); omega
            obtain ⟨o, ho, haddr_eq⟩ := hprev_lt hlt
            exact hnot_in prev.val hlt (by simp [ho, haddr_eq])
          have hprev_nlt : ¬ (prev < s.nd.own_len) := by rw [hprev_eq]; scalar_tac
          obtain ⟨s1, hd_exec, hs1_eq, hs1_ost, hs1_olen, hs1_ring⟩ :=
            drop_owed_na_spec s address inv.owed_start_lt inv.owed_len_le
          -- Every element in `s.owed` passes `keep` because `address` is not assigned in `q.nd.own`
          have hnot_ass : q.nd.assigned (ip6Of address) = false := by
            unfold _root_.Link.Calls.NdState.assigned
            rw [List.any_eq_false]
            intro o ho
            rw [inv.own_eq] at ho
            obtain ⟨x, hx, hfx⟩ := List.mem_filterMap.mp ho
            have hx_ne : x.address ≠ address := hnot_mem x hx
            cases hst : x.state <;> simp [hst] at hfx
            · subst hfx; simp
            · subst hfx
              have hne : ip6Of x.address ≠ ip6Of address := fun e => hx_ne (ip6Of_inj e)
              simp [hne]
          have hring_eq : ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8 =
              ringElems s.owed.val s.owed_start.val s.owed_len.val 8 := by
            rw [hs1_ring]
            apply List.filter_eq_self.mpr
            intro item hmem
            cases item with
            | Arp _ => rfl
            | Nd out =>
              obtain ⟨dropped, live, _, _, hlive⟩ := inv.owed_nd_rel
              have hout_mem : out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) :=
                List.mem_filterMap.mpr ⟨.Nd out, hmem, rfl⟩
              obtain ⟨sol, _, hrel⟩ := list_forall2_mem_left hlive hout_mem
              obtain ⟨target, htip, hhdr, _⟩ := hrel.2.1
              dsimp only
              rw [hhdr]
              have hne_t : target ≠ address := fun e => by
                have hass := hrel.2.2.2.2.2.2.1
                rw [← htip, e, hnot_ass] at hass; cases hass
              simp [hne_t]
          have hs1_wo : discovery.Link.withdraw_own Mem s1 address = ok s1 := by
            unfold discovery.Link.withdraw_own
            have hnd1 : s1.nd = s.nd := by rw [hs1_eq]
            rw [hnd1, hprev, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hprev_eq)]
          have hs1_cap : nd.Nd.own_capacity Mem s1.nd = ok 4#usize := by
            have hnd1 : s1.nd = s.nd := by rw [hs1_eq]
            rw [hnd1]; unfold nd.Nd.own_capacity
            simp only [mem_own_ref, array_as_ref_eq, Std.bind_ok]
            apply congrArg ok; apply UScalar.eq_of_val_eq
            simp [Slice.len, Slice.length, Array.val_to_slice, s.nd.own.property]
          have hs1_len_eq4 : s1.nd.own_len = 4#usize := by
            have hnd1 : s1.nd = s.nd := by rw [hs1_eq]
            rw [hnd1]; exact UScalar.eq_of_val_eq hlen_eq4
          have hinst : discovery.Link.install Mem s s.now address anycast = ok s1 := by
            unfold discovery.Link.install
            rw [hmc_exec, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hcond_f), hprev, Std.bind_ok,
                ite_eq_right_of_eq_false _ _ (eq_false hprev_nlt), Std.bind_ok]
            simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, hd_exec, Std.bind_ok]
            rw [hs1_wo, Std.bind_ok, hs1_cap, Std.bind_ok,
                ite_eq_left_of_eq_true _ _ (eq_true hs1_len_eq4)]
          have hno_own : (q.nd.own.any fun o => o.address.toList == bytes16 address) = false := by
            rw [List.any_eq_false]
            intro o ho; rw [inv.own_eq] at ho
            obtain ⟨x, hx, hfx⟩ := List.mem_filterMap.mp ho
            have hx_ne := hnot_mem x hx
            cases hst : x.state <;> simp [hst] at hfx
            · subst hfx; simp only [beq_iff_eq]; intro heq
              exact hx_ne (ip6Of_inj (Vector.ext fun i hi => by
                have := congrArg (fun l => l[i]?) (heq.trans (ip6Of_toList address).symm)
                simpa [hi] using this))
            · subst hfx; simp only [beq_iff_eq]; intro heq
              exact hx_ne (ip6Of_inj (Vector.ext fun i hi => by
                have := congrArg (fun l => l[i]?) (heq.trans (ip6Of_toList address).symm)
                simpa [hi] using this))
          have hno_dups : (q.dups.any fun d => d.1.toList == bytes16 address) = false := by
            rw [List.any_eq_false]
            rintro ⟨a, d⟩ hd; simp only [beq_iff_eq]; intro heq
            obtain ⟨x, hx, _, hip⟩ := (inv.dups_mem a).mp ⟨d, hd⟩
            exact hnot_mem x hx (ip6Of_inj (hip.trans (Vector.ext fun i hi => by
              have := congrArg (fun l => l[i]?) (heq.trans (ip6Of_toList address).symm)
              simpa [hi] using this)))
          have hcap_hit : c.maxAddrs6.any (· ≤ q.nd.own.length + (q.dups.map Prod.fst).eraseDups.length) = true := by
            rw [own_dups_count_eq inv, inv.maxAddrs6_eq, hlen_eq4]; simp
          have hinv1 : StateInv c s1 q_noop := by
            have hbase := hinv_noop
            have heq1 := hs1_eq
            have hlen_le : s1.owed_len.val ≤ 8 := Nat.le_trans hs1_olen inv.owed_len_le
            have hsame : StateInv c { s with owed := s1.owed, owed_start := s1.owed_start, owed_len := s1.owed_len } q_noop :=
              { hbase with
                owed_start_lt := hs1_ost
                owed_len_le := hlen_le
                owed_arp_rel := by rw [hring_eq]; exact hbase.owed_arp_rel
                owed_nd_rel := by rw [hring_eq]; exact hbase.owed_nd_rel }
            rwa [← heq1] at hsame
          refine ⟨s1, q.nd.own, [], q_noop, hinst, ?_, Or.inl ⟨by rw [hs1_eq], by rw [hs1_eq], by rw [hs1_eq], by rw [hs1_eq], Or.inl (by rw [hs1_eq])⟩, hinv1⟩
          exact ⟨by rw [inv.clock_eq], m, hm, Or.inl ⟨Or.inr (Or.inr ⟨hcap_hit, by simp [hno_own], by simp [hno_dups]⟩), rfl, rfl, rfl⟩⟩
  | Withdraw address =>
    obtain ⟨s', q', hw, hstep, hrs, hinv'⟩ := withdraw_spec inv address
    exact ⟨s', _root_.Link.Nd.Host.without q.nd.own (ip6Of address), [], q', hw, hstep, Or.inl hrs, hinv'⟩

/-! ## Part 4A: `dad_timer`, `neighbour_timer`, `timers_loop0/1/2`, and `timers` -/

/-- Helper: `FromU32U8.from 1#u8 = 1#u32`. -/
private theorem from_u32_u8_one : core.convert.num.FromU32U8.from 1#u8 = 1#u32 := by decide

/-- Helper: `StateInv` implies `q.nd.test (ip6Of o.address) = some ⟨o.dad.sent.val, o.dad.received.val⟩`
for any tentative `own[at']`. -/
private theorem own_test_some {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (at' : Nat) (hat : at' < s.nd.own_len.val)
    (o : nd.Own) (ho : s.nd.own.val[at']? = some o) (hst : o.state = .Tentative) :
    q.nd.test (ip6Of o.address) = some ⟨o.dad.sent.val, o.dad.received.val⟩ := by
  unfold _root_.Link.Calls.NdState.test
  rw [inv.own_eq]
  have hmem : o ∈ s.nd.own.val.take s.nd.own_len.val := by
    have h1 : (s.nd.own.val.take s.nd.own_len.val)[at']? = some o := by
      rw [List.getElem?_take_of_lt hat]; exact ho
    exact List.mem_of_getElem? h1
  have hnodup := inv.own_nodup
  let f : nd.Own → Option _root_.Link.Nd.Host.OwnAddress := fun x =>
    match x.state with
    | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
    | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
    | .Duplicate => none
  suffices h : ∀ l : List nd.Own, (l.map nd.Own.address).Nodup → o ∈ l →
      ((l.filterMap f).findSome? fun (x : _root_.Link.Nd.Host.OwnAddress) =>
          if x.address = ip6Of o.address then
            match x.status with | .tentative d => some d | .assigned _ => none
          else none) = some ⟨o.dad.sent.val, o.dad.received.val⟩ by
    exact h _ hnodup hmem
  intro l
  induction l with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    intro hnd hm
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | htail
    · simp [f, hst]
    · have hne : x.address ≠ o.address := fun e => hnd.1 (e ▸ List.mem_map_of_mem htail)
      have hne_ip : ip6Of x.address ≠ ip6Of o.address := fun e => hne (ip6Of_inj e)
      cases hx : x.state <;> simp [f, hx, hne_ip, ih hnd.2 htail]

/-- Helper: setting a single tentative `own[at']` to `.Assigned` matches `List.map` in `TestEnds`. -/
private theorem own_filterMap_set_assigned (l : List nd.Own) (k : Nat) (o : nd.Own) (dl : U64)
    (hk : k < l.length) (hget : l[k]? = some o) (hnd : (l.map nd.Own.address).Nodup)
    (hst : o.state = .Tentative) :
    let f : nd.Own → Option _root_.Link.Nd.Host.OwnAddress := fun x =>
      match x.state with
      | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
      | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
      | .Duplicate => none
    (l.set k { o with state := .Assigned, deadline := dl }).filterMap f =
      (l.filterMap f).map (fun x => if x.address = ip6Of o.address then { x with status := .assigned false } else x) := by
  intro f
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp only [List.set_cons_zero, List.filterMap_cons, f, hst, List.map_cons, ↓reduceIte]
      congr 1
      have hmap_id : ∀ ys : List _root_.Link.Nd.Host.OwnAddress,
          (∀ y ∈ ys, y.address ≠ ip6Of x.address) →
          ys.map (fun y => if y.address = ip6Of x.address then { y with status := .assigned false } else y) = ys := by
        intro ys hys
        induction ys with
        | nil => rfl
        | cons u us ihu =>
          have hu := hys u List.mem_cons_self
          simp only [List.map_cons, hu, ↓reduceIte, ihu (fun v hv => hys v (List.mem_cons_of_mem _ hv))]
      symm; refine hmap_id _ fun y hy => ?_
      obtain ⟨z, hz, hfz⟩ := List.mem_filterMap.mp hy
      have hne : z.address ≠ x.address := fun e => hnd.1 (e ▸ List.mem_map_of_mem hz)
      have hne_ip : ip6Of z.address ≠ ip6Of x.address := fun e => hne (ip6Of_inj e)
      cases hzs : z.state <;> simp only [f, hzs, Option.some.injEq] at hfz
      · subst hfz; exact hne_ip
      · subst hfz; exact hne_ip
      · cases hfz
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hget
      have hmem : o ∈ xs := List.mem_of_getElem? hget
      have hne : x.address ≠ o.address := fun e => hnd.1 (e ▸ List.mem_map_of_mem hmem)
      have hne_ip : ip6Of x.address ≠ ip6Of o.address := fun e => hne (ip6Of_inj e)
      simp only [List.set_cons_succ, List.filterMap_cons, f]
      cases hxs : x.state with
      | Tentative | Assigned =>
        simp only [List.map_cons, hne_ip, ↓reduceIte]
        congr 1; exact ih k' (by simpa using hk) hget hnd.2
      | Duplicate =>
        exact ih k' (by simpa using hk) hget hnd.2

/-- Full spec for `discovery.Link.dad_timer`: when DAD completes (unique) and `owed_up_len < 16`,
transitions `own[at']` to `.Assigned`, enqueues the report, emits silent `Step.dadEnd`, and
preserves `StateInv`. -/
theorem dad_timer_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (at' : Usize) (hat : at'.val < s.nd.own_len.val)
    (o : nd.Own) (ho : s.nd.own.val[at'.val]? = some o) (hst : o.state = .Tentative) :
    ∃ s' es q',
      discovery.Link.dad_timer Mem s s.now at' = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      s' = { s with
        nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } ∧
      (∀ j < s.nd.own_len.val, j ≠ at'.val → s'.nd.own.val[j]? = s.nd.own.val[j]?) ∧
      (∀ o', s'.nd.own.val[at'.val]? = some o' →
        o'.state = .Tentative →
        o'.dad.sent.val = 0 ∨ s.now.val < o'.last.val + s.nd.retrans_ms.val) ∧
      StateInv c s' q' := by
  have hat4 : at'.val < 4 := by have := inv.own_len_le; omega
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  obtain ⟨o0, ho0, ho0v⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
  have ho0_eq : o0 = o := by
    have h := List.getElem?_eq_getElem (by rw [hown4]; exact hat4 : at'.val < s.nd.own.val.length)
    rw [ho] at h; simp only [Array.val_to_slice] at ho0v; rw [ho0v]; exact Option.some.inj h.symm
  rw [ho0_eq] at ho0
  have htr : core.convert.num.FromU32U8.from s.nd.dad_transmits = 1#u32 := by
    rw [inv.dad_one]; exact from_u32_u8_one
  obtain ⟨v, hv_exec, hv_rfc⟩ := LinkStationSend.ok_of_spec
    (LinkNdHostRfc.dad_done_rfc 1#u32 s.nd.retrans_ms o.last s.now o.dad)
  obtain ⟨hsent_le1, _, hstarted_le, hsent0, hsent1⟩ := inv.own_dad_inv at'.val hat o ho hst
  have h1_u32 : (1#u32).val = 1 := rfl
  have hc_tr1 : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
  by_cases hv_u : v = .Unique
  · rw [hv_u] at hv_rfc
    have hdone : o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val := by
      dsimp only [_root_.Link.Nd.Host.dadDone] at hv_rfc
      rw [h1_u32] at hv_rfc
      split_ifs at hv_rfc with hcond
      exact hcond
    obtain ⟨hdad_times, _, _⟩ := hsent1 hdone.1
    obtain ⟨⟨o1, hb1⟩, hm1, ho1v, hb1v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_mut_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
    have ho1_eq : o1 = o := by
      have h := List.getElem?_eq_getElem (by rw [hown4]; exact hat4 : at'.val < s.nd.own.val.length)
      rw [ho] at h; simp only [Array.val_to_slice] at ho1v; rw [ho1v]; exact Option.some.inj h.symm
    let o_mid : nd.Own := { o with state := .Assigned }
    let t_mid : Std.Array nd.Own 4#usize := arrayMutBack s.nd.own (hb1 { o1 with state := .Assigned })
    have ht_mid_val : t_mid.val = s.nd.own.val.set at'.val o_mid := by
      have hb : (hb1 { o1 with state := .Assigned }).val = s.nd.own.val.set at'.val o_mid := by
        rw [show hb1 { o1 with state := .Assigned } = s.nd.own.to_slice.set at' { o1 with state := .Assigned } from
            congrFun hb1v _, slice_set_val, Array.val_to_slice, ho1_eq]
      exact (arrayMutBack_val s.nd.own _ (by rw [hb, List.length_set, hown4]; rfl)).trans hb
    obtain ⟨⟨o2, hb2⟩, hm2, ho2v, hb2v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_mut_usize_spec t_mid.to_slice at' (by simp [Slice.length, Array.val_to_slice, t_mid.property]; exact hat4))
    have ho2_eq : o2 = o_mid := by
      simp only [Array.val_to_slice] at ho2v
      rw [ho2v]; simp only [ht_mid_val, List.getElem_set_self]
    let o_new : nd.Own := { o with state := .Assigned, deadline := core.num.U64.MAX }
    let t1 : Std.Array nd.Own 4#usize := arrayMutBack t_mid (hb2 { o2 with deadline := core.num.U64.MAX })
    have ht1_val : t1.val = s.nd.own.val.set at'.val o_new := by
      have hb : (hb2 { o2 with deadline := core.num.U64.MAX }).val = s.nd.own.val.set at'.val o_new := by
        rw [show hb2 { o2 with deadline := core.num.U64.MAX } = t_mid.to_slice.set at' { o2 with deadline := core.num.U64.MAX } from
            congrFun hb2v _, slice_set_val, Array.val_to_slice, ht_mid_val, List.set_set, ho2_eq]
      exact (arrayMutBack_val t_mid _ (by rw [hb, List.length_set, hown4]; rfl)).trans hb
    let gen1 := core.num.U64.wrapping_add s.nd.generation 1#u64
    let s1_pre : ArrayLink := { s with nd := { s.nd with own := t1, generation := gen1 } }
    obtain ⟨b_up, s', howe, hs'_ust, hs'_ulen, _, hs'_eq, hs'_ring⟩ := owe_up_any_spec s1_pre
      (OwedUp.Address (.Assigned o.address)) inv.owed_up_start_lt inv.owed_up_len_le
    have hdad_exec : discovery.Link.dad_timer Mem s s.now at' = ok s' := by
      unfold discovery.Link.dad_timer
      simp only [mem_own_ref, array_as_ref_eq, Std.bind_ok, ho0, lift, htr, hv_exec, hv_u,
        ↓reduceIte, mem_own_mut, array_as_mut_eq, uncurry_apply_pair, hm1]
      change (do
        let (o2_, as_mut_back1) ← Slice.index_mut_usize t_mid.to_slice at'
        let (_, self1) ← Link.owe_up Mem { s with nd := { s.nd with
            own := arrayMutBack t_mid (as_mut_back1 { o2_ with deadline := core.num.U64.MAX }),
            generation := gen1 } } (OwedUp.Address (.Assigned o.address))
        ok self1) = ok s'
      rw [hm2]; simp only [Std.bind_ok, uncurry_apply_pair]
      change (do let (_, self1) ← Link.owe_up Mem s1_pre _; ok self1) = ok s'
      rw [howe, Std.bind_ok]; simp only [uncurry_apply_pair]
    -- Build RFC `Step.dadEnd`
    obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
    let own' : List _root_.Link.Nd.Host.OwnAddress := q.nd.own.map (fun x =>
      if x.address = ip6Of o.address then { x with status := .assigned false } else x)
    let n' : _root_.Link.Calls.NdState := { q.nd with
      own := own', owedUp := _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp [.report (.assigned (bytes16 o.address))] }
    let q' : _root_.Link.Calls.State := { q with
      nd := { n' with dadFinished := n'.dadFinished ++ [s.now.val], missedDeadline := m } }
    have hstep : _root_.Link.Calls.Step c q (.dadEnd s.now.val (ip6Of o.address)) q' := by
      have htest := own_test_some inv at'.val hat o ho hst
      have hdad_done : _root_.Link.Nd.Host.dadDone c.transmits q.nd.vars.retransTimer
          ((q.nd.dadTimes (ip6Of o.address)).getLast?.getD 0) s.now.val ⟨o.dad.sent.val, o.dad.received.val⟩ = .unique := by
        rw [hc_tr1, inv.vars_eq, hdad_times]
        simp only [List.getLast?_singleton, Option.getD_some, _root_.Link.Nd.Host.dadDone, hdone.1, hdone.2, and_self, ↓reduceIte]
      have hends : q.nd.Ends c (ip6Of o.address) .unique n' := by
        refine ⟨own', [.assigned (ip6Of o.address).toList], ⟨false, (fun h => by cases h), rfl, rfl⟩, ?_⟩
        dsimp only [n']
        rw [inv.ipv6_enabled, ip6Of_toList]; rfl
      have hmd_or : (n'.missedDeadline || m) = m := by
        have hmono : q.nd.missedDeadline = true → m = true := fun h => hm.mpr (Or.inl h)
        cases hm0 : q.nd.missedDeadline with
        | false => rfl
        | true => simp [n', hm0, hmono hm0]
      refine ⟨by rw [inv.clock_eq], ⟨o.dad.sent.val, o.dad.received.val⟩, htest, hdad_done, n', m, hends, hm, ?_⟩
      dsimp only [q']; rw [state_at_self q s.now.val inv.clock_eq, hmd_or]
    have hs'_nd : s'.nd = { s.nd with own := t1, generation := gen1 } := by rw [hs'_eq]
    have hs'_keep : s' = { s with
        nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } := by
      rw [hs'_eq]
    have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
    have hown_take' : t1.val.take s.nd.own_len.val = (s.nd.own.val.take s.nd.own_len.val).set at'.val o_new := by
      rw [ht1_val, List.take_set]
    have hown_eq' : q'.nd.own = (s'.nd.own.val.take s'.nd.own_len.val).filterMap (fun x =>
        match x.state with
        | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
        | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
        | .Duplicate => none) := by
      rw [hs'_nd]; dsimp only [q', n', own']; rw [hown_take', inv.own_eq]
      exact (own_filterMap_set_assigned (s.nd.own.val.take s.nd.own_len.val) at'.val o core.num.U64.MAX
        (by rw [List.length_take, hown4]; omega) (by rw [List.getElem?_take_of_lt hat]; exact ho) inv.own_nodup hst).symm
    have hany_eq : ∀ a : _root_.Link.Nd.Ip6,
        (q'.nd.own.any fun x => x.address == a && x.anycast) = (q.nd.own.any fun x => x.address == a && x.anycast) := by
      intro a; dsimp only [q', n', own']
      rw [List.any_map]; congr 1; funext x; dsimp only [Function.comp_def]; split_ifs <;> rfl
    have hass_mono : ∀ a : _root_.Link.Nd.Ip6, q.nd.assigned a = true → q'.nd.assigned a = true := by
      intro a ha; unfold _root_.Link.Calls.NdState.assigned at ha ⊢
      obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp ha
      dsimp only [q', n', own']
      refine List.any_eq_true.mpr ⟨if x.address = ip6Of o.address then { x with status := .assigned false } else x,
        List.mem_map_of_mem hx, ?_⟩
      split_ifs with heq
      · simp only [Bool.and_eq_true, beq_iff_eq] at hxp ⊢; exact ⟨hxp.1, trivial⟩
      · exact hxp
    refine ⟨s', [.dadEnd s.now.val (ip6Of o.address)], q', hdad_exec, runs_single_step hstep,
      fun e he => by simp at he; subst he; exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩,
      hs'_keep, ?_, ?_, ?_⟩
    · intro j hj hne; rw [hs'_nd]; dsimp only; rw [ht1_val, List.getElem?_set_ne (Ne.symm hne)]
    · intro o' ho' hst'; rw [hs'_nd] at ho'; dsimp only at ho'
      rw [ht1_val, List.getElem?_set_self (by rw [hown4]; exact hat4)] at ho'
      cases ho'; cases hst'
    · exact
        { hinv_m with
          medium := by rw [hs'_eq]; exact inv.medium
          station_hw := by rw [hs'_eq]; exact inv.station_hw
          station_mac := by rw [hs'_eq]; exact inv.station_mac
          station_timeout := by rw [hs'_eq]; exact inv.station_timeout
          station_broadcasts := by rw [hs'_eq]; exact inv.station_broadcasts
          nb_arp_unresolved_wanted := by rw [hs'_eq]; exact inv.nb_arp_unresolved_wanted
          nb_arp_attempts := by rw [hs'_eq]; exact inv.nb_arp_attempts
          nb_arp_waiting := by rw [hs'_eq]; exact inv.nb_arp_waiting
          nb_arp_cooldown := by rw [hs'_eq]; exact inv.nb_arp_cooldown
          keep_ms_eq := by rw [hs'_eq]; exact inv.keep_ms_eq
          transmits_eq := by rw [hs'_nd]; exact inv.transmits_eq
          dad_one := by rw [hs'_nd]; exact inv.dad_one
          loopback_s := by rw [hs'_nd]; exact inv.loopback_s
          clock_eq := by rw [hs'_eq]; exact inv.clock_eq
          addrs4_len := by rw [hs'_eq]; exact inv.addrs4_len
          addrs4_nodup := by rw [hs'_eq]; exact inv.addrs4_nodup
          addrs4_eq := by rw [hs'_eq]; exact inv.addrs4_eq
          nb_nodup := by rw [hs'_eq]; exact inv.nb_nodup
          nb_resolved_in_table := by rw [hs'_eq]; exact inv.nb_resolved_in_table
          table_in_nb := by rw [hs'_eq]; exact inv.table_in_nb
          table_pro := by rw [hs'_eq]; exact inv.table_pro
          asked_bound := by rw [hs'_eq]; exact inv.asked_bound
          nb_asked_le := by rw [hs'_eq]; exact inv.nb_asked_le
          unheld_le := by rw [hs'_eq]; exact inv.unheld_le
          arp_due_bound := by rw [hs'_eq]; exact inv.arp_due_bound
          nb_want_unicast := by rw [hs'_eq]; exact inv.nb_want_unicast
          owed_start_lt := by rw [hs'_eq]; exact inv.owed_start_lt
          owed_len_le := by rw [hs'_eq]; exact inv.owed_len_le
          owed_arp_rel := by rw [hs'_eq]; exact inv.owed_arp_rel
          owed_nd_rel := by
            obtain ⟨dr, lv, hp, hd, hl⟩ := inv.owed_nd_rel
            refine ⟨dr, lv, hp, fun x hx => ?_, ?_⟩
            · rcases hd x hx with hmd | ⟨ha, hb, hc⟩
              · exact Or.inl (hm.mpr (Or.inl hmd))
              · exact Or.inr ⟨by rw [hany_eq]; exact ha, hb, by rw [hs'_eq]; exact hc⟩
            · rw [hs'_eq]; dsimp only [s1_pre]
              refine hl.imp fun out sol hrel => ?_
              obtain ⟨r1, r2, r3, r4, r5, r6, hass, rrest⟩ := hrel
              refine ⟨r1, by simpa [hany_eq] using r2, by simpa [hany_eq] using r3,
                by simpa [hany_eq] using r4, by simpa [hany_eq] using r5,
                by simpa [hany_eq] using r6, hass_mono _ hass, rrest⟩
          owed_up_start_lt := by rw [hs'_ust]; exact inv.owed_up_start_lt
          owed_up_len_le := hs'_ulen
          owed_up_eq := by
            dsimp only [q', n']
            rw [hs'_ring]; dsimp only [s1_pre]
            rw [inv.maxOwedUp_eq, ← inv.owed_up_eq]; rfl
          own_len_le := by rw [hs'_nd]; exact inv.own_len_le
          own_nonzero := by
            intro j hj x hx; rw [hs'_nd] at hj hx; dsimp only at hj hx; rw [ht1_val] at hx
            by_cases hja : j = at'.val
            · subst hja; rw [List.getElem?_set_self (by rw [hown4]; exact hat4)] at hx; cases hx
              exact inv.own_nonzero at'.val hat o ho
            · rw [List.getElem?_set_ne (Ne.symm hja)] at hx; exact inv.own_nonzero j hj x hx
          own_nodup := by
            rw [hs'_nd]; dsimp only; rw [hown_take', List.map_set]
            have haddr_eq : (s.nd.own.val.take s.nd.own_len.val).map nd.Own.address =
                ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).set at'.val o_new.address := by
              refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
              by_cases hja : j = at'.val
              · subst hja; rw [List.getElem_set_self]
                have hget : (s.nd.own.val.take s.nd.own_len.val)[at'.val]? = some o := by
                  rw [List.getElem?_take_of_lt hat]; exact ho
                have hget2 := List.getElem?_eq_getElem (by rw [List.length_take, hown4]; omega : at'.val < (s.nd.own.val.take s.nd.own_len.val).length)
                rw [hget] at hget2; simp only [List.getElem_map, Option.some.injEq] at hget2 ⊢
                rw [← hget2]
              · rw [List.getElem_set_ne (Ne.symm hja)]
            rw [← haddr_eq]; exact inv.own_nodup
          own_eq := hown_eq'
          dups_mem := by
            intro a; rw [inv.dups_mem a, hs'_nd]; dsimp only; rw [hown_take']
            constructor
            · rintro ⟨x, hx, hxd, hxa⟩
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
              have hj_lt : j < s.nd.own_len.val := by rw [List.length_take] at hj; omega
              by_cases hja : j = at'.val
              · subst hja
                have hget := List.getElem?_eq_getElem hj
                rw [List.getElem?_take_of_lt hat, ho, Option.some.injEq] at hget
                rw [← hget, hst] at hxd; cases hxd
              · refine ⟨(s.nd.own.val.take s.nd.own_len.val)[j]'hj, ?_, hxd, hxa⟩
                have hms : ((s.nd.own.val.take s.nd.own_len.val).set at'.val o_new)[j]'(by rw [List.length_set]; exact hj) =
                    (s.nd.own.val.take s.nd.own_len.val)[j]'hj := List.getElem_set_ne (Ne.symm hja) _
                have hmem := List.getElem_mem (l := (s.nd.own.val.take s.nd.own_len.val).set at'.val o_new) (n := j) (by rw [List.length_set]; exact hj)
                rw [hms] at hmem; exact hmem
            · rintro ⟨x, hx, hxd, hxa⟩
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
              by_cases hja : j = at'.val
              · subst hja; rw [List.getElem_set_self] at hxd; cases hxd
              · rw [List.getElem_set_ne (Ne.symm hja)] at hxd hxa
                exact ⟨_, List.getElem_mem (by rw [List.length_set] at hj; exact hj), hxd, hxa⟩
          own_dad_inv := by
            intro j hj x hx hxs; rw [hs'_nd] at hj hx; dsimp only at hj hx; rw [ht1_val] at hx
            by_cases hja : j = at'.val
            · subst hja; rw [List.getElem?_set_self (by rw [hown4]; exact hat4)] at hx; cases hx; cases hxs
            · rw [List.getElem?_set_ne (Ne.symm hja)] at hx
              have hnow : s'.now = s.now := by rw [hs'_eq]
              have hrt : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_nd]
              rw [hnow, hrt]; exact inv.own_dad_inv j hj x hx hxs
          own_refused_inv := by
            intro j hj x hx hxs; rw [hs'_nd] at hj hx; dsimp only at hj hx; rw [ht1_val] at hx
            by_cases hja : j = at'.val
            · subst hja; rw [List.getElem?_set_self (by rw [hown4]; exact hat4)] at hx; cases hx; cases hxs
            · rw [List.getElem?_set_ne (Ne.symm hja)] at hx
              have hnow : s'.now = s.now := by rw [hs'_eq]
              rw [hnow]; exact inv.own_refused_inv j hj x hx hxs
          active_count_lt := by rw [hs'_nd]; exact inv.active_count_lt
          cache_nodup := by rw [hs'_nd]; exact inv.cache_nodup
          cache_nonmcast := by rw [hs'_nd]; exact inv.cache_nonmcast
          cache_eq := by rw [hs'_nd]; exact inv.cache_eq
          cache_fields := by
            intro n hn hnz; rw [hs'_nd] at hn
            have hdl : cacheDeadline s'.nd n = cacheDeadline s.nd n := by unfold cacheDeadline; rw [hs'_nd]
            have hnow : s'.now = s.now := by rw [hs'_eq]
            rw [hdl, hnow]; exact inv.cache_fields n hn hnz
          cache_failed := by rw [hs'_nd]; exact inv.cache_failed
          nd_cooldown := by
            have clock : s'.now = s.now := by rw [hs'_eq]
            rw [hs'_nd, clock]
            exact inv.nd_cooldown
          owedNs_perm := by rw [hs'_nd]; exact inv.owedNs_perm
          nsTimes_bound := by rw [hs'_nd]; exact inv.nsTimes_bound
          ns_unheld_le := by rw [hs'_nd, show s'.now = s.now by rw [hs'_eq]]; exact inv.ns_unheld_le
          cache_spaced_le_since := by rw [hs'_nd]; exact inv.cache_spaced_le_since
          retransChangedAt_le := by rw [show s'.now = s.now by rw [hs'_eq]]; exact inv.retransChangedAt_le
          routers_nodup := by rw [hs'_nd]; exact inv.routers_nodup
          routers_eq := by rw [hs'_nd]; exact inv.routers_eq
          routers_fields := by rw [hs'_nd, show s'.now = s.now by rw [hs'_eq]]; exact inv.routers_fields
          dests_nodup := by rw [hs'_nd]; exact inv.dests_nodup
          dests_nonmcast := by rw [hs'_nd]; exact inv.dests_nonmcast
          dest_next_lt := by rw [hs'_nd]; exact inv.dest_next_lt
          dests_eq := by rw [hs'_nd]; exact inv.dests_eq
          vars_eq := by rw [hs'_nd]; exact inv.vars_eq
          mtu_bounds := by rw [hs'_nd]; exact inv.mtu_bounds
          retrans_bounds := by rw [hs'_nd]; exact inv.retrans_bounds
          reachable_bounds := by rw [hs'_nd]; exact inv.reachable_bounds
          enabled_eq := by rw [hs'_nd]; exact inv.enabled_eq
          enabled_inv := by rw [hs'_nd, show s'.now = s.now by rw [hs'_eq]]; exact inv.enabled_inv
          rs_len := by rw [hs'_nd, show s'.now = s.now by rw [hs'_eq]]; exact inv.rs_len
          rs_last := by rw [hs'_nd, show s'.now = s.now by rw [hs'_eq]]; exact inv.rs_last
          rs_solicit_at := by rw [hs'_nd]; exact inv.rs_solicit_at
          due_bound := by
            obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
            have hdue_eq : s'.due = s.due := by rw [hs'_eq]
            refine ⟨by rw [hdue_eq, hs'_nd]; exact d1, ?_, by rw [hdue_eq, hs'_nd]; exact d3,
              by rw [hdue_eq, hs'_nd]; exact d4⟩
            intro j hj x hx hxs; rw [hs'_nd] at hj hx; dsimp only at hj hx; rw [ht1_val] at hx
            by_cases hja : j = at'.val
            · subst hja; rw [List.getElem?_set_self (by rw [hown4]; exact hat4)] at hx; cases hx; cases hxs
            · rw [List.getElem?_set_ne (Ne.symm hja)] at hx; rw [hdue_eq]; exact d2 j hj x hx hxs }
  · -- `verdict ≠ .Unique`: no-op!
    have hdad_exec : discovery.Link.dad_timer Mem s s.now at' = ok s := by
      unfold discovery.Link.dad_timer
      simp only [mem_own_ref, array_as_ref_eq, Std.bind_ok, ho0, lift, htr, hv_exec]
      cases hv : v with
      | Pending | Duplicate => simp [Std.bind_ok]
      | Unique => exact absurd hv hv_u
    refine ⟨s, [], q, hdad_exec, .nil rfl, by simp, rfl, fun _ _ _ => rfl, ?_, inv⟩
    intro o' ho' _
    rw [ho, Option.some.injEq] at ho'; subst ho'
    dsimp only [_root_.Link.Nd.Host.dadDone] at hv_rfc
    rw [h1_u32] at hv_rfc
    split_ifs at hv_rfc with hcond
    · cases hv : v <;> simp [hv] at hv_rfc hv_u
    · by_cases hs0 : o.dad.sent.val = 0
      · exact Or.inl hs0
      · right; have hs1 : o.dad.sent.val = 1 := by omega
        by_contra hle; exact hcond ⟨hs1, by omega⟩

/-- Loop invariant for `discovery.Link.timers_loop0`. -/
theorem timers_loop0_spec {c : _root_.Link.Calls.Config} :
    ∀ (k : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (at' : Usize),
      at'.val ≤ s.nd.own_len.val → s.nd.own_len.val - at'.val = k →
      ∃ s' es q',
        discovery.Link.timers_loop0 Mem s s.now at' = ok
          (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
           s'.neighbours, s'.keep_ms, s'.nd.own, s'.nd.own_len,
           s'.nd.cache, s'.nd.routers, s'.nd.base_reachable_ms,
           s'.nd.reachable_ms, s'.nd.retrans_ms, s'.nd.cur_hop_limit,
           s'.nd.link_mtu, s'.nd.dad_transmits, s'.nd.loopback,
           s'.nd.solicitations, s'.nd.solicit_at, s'.nd.seed,
           s'.nd.generation, s'.nd.dests, s'.nd.enabled, s'.nd.enabled_at,
           s'.nd.rs_delay, s'.nd.last_rs, s'.nd.ns_unheld, s'.nd.dest_next,
           s'.owed, s'.owed_start, s'.owed_len, s'.owed_up,
           s'.owed_up_start, s'.owed_up_len, s'.now, s'.due,
           s'.unheld_since, s'.arp_due) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e) ∧
        s' = { s with
          nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
          owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } ∧
        StateInv c s' q' := by
  intro k
  induction k with
  | zero =>
    intro s q inv at' hle hdiff
    have hge : ¬ (at' < s.nd.own_len) := fun h => by have : at'.val < s.nd.own_len.val := h; omega
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, inv⟩
    rw [discovery.Link.timers_loop0, ite_eq_right_of_eq_false _ _ (eq_false hge)]
  | succ k ih =>
    intro s q inv at' hle hdiff
    have hlt_nat : at'.val < s.nd.own_len.val := by omega
    have hlt : at' < s.nd.own_len := hlt_nat
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hat4 : at'.val < 4 := by have := inv.own_len_le; omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
    have ho_get : s.nd.own.val[at'.val]? = some o := by
      rw [List.getElem?_eq_getElem (by rw [hown4]; exact hat4)]; simp only [Array.val_to_slice] at hov; rw [hov]
    have hstep1 : ∃ s1 es1 q1,
        (do
          let b ← match o.state with | .Tentative => ok true | .Assigned => ok false | .Duplicate => ok false
          if b && (o.deadline <= s.now) then discovery.Link.dad_timer Mem s s.now at' else ok s) = ok s1 ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
        (∀ e ∈ es1, SilentAt c s.now.val e) ∧
        s1 = { s with
          nd := { s.nd with own := s1.nd.own, generation := s1.nd.generation }
          owed_up := s1.owed_up, owed_up_len := s1.owed_up_len } ∧
        StateInv c s1 q1 := by
      cases hst : o.state with
      | Tentative =>
        by_cases hdl : o.deadline ≤ s.now
        · obtain ⟨s1, es1, q1, hdad, hr1, hs1, h1eq, _, _, hinv1⟩ := dad_timer_spec inv at' hlt_nat o ho_get hst
          refine ⟨s1, es1, q1, ?_, hr1, hs1, h1eq, hinv1⟩
          have hd_dl : decide (o.deadline ≤ s.now) = true := decide_eq_true hdl
          simp only [Std.bind_ok, Bool.true_and, hd_dl, ↓reduceIte, hdad]
        · refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, inv⟩
          have hd_dl : decide (o.deadline ≤ s.now) = false := decide_eq_false hdl
          simp only [Std.bind_ok, Bool.true_and, hd_dl, Bool.false_eq_true, ↓reduceIte]
      | Assigned | Duplicate =>
        exact ⟨s, [], q, by simp [Std.bind_ok], .nil rfl, by simp, rfl, inv⟩
    obtain ⟨s1, es1, q1, hs1_exec, hruns1, hsil1, hs1_eq, hinv1⟩ := hstep1
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (usize_add1_bound (by omega)))
    have hs1_len : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
    have hs1_now : s1.now = s.now := by rw [hs1_eq]
    have hat1_val : at1.val = at'.val + 1 := by simpa using hat1v
    obtain ⟨s', es2, q', hloop2, hruns2, hsil2, hs'_eq, hinv'⟩ :=
      ih hinv1 at1 (by rw [hs1_len]; omega) (by rw [hs1_len]; omega)
    refine ⟨s', es1 ++ es2, q', ?_, runs_append hruns1 hruns2,
      fun e he => (List.mem_append.mp he).elim (hsil1 e) (fun h => hs1_now ▸ hsil2 e h),
      by rw [hs'_eq, hs1_eq], hinv'⟩
    rw [discovery.Link.timers_loop0, ite_eq_left hlt]
    simp only [mem_own_ref, array_as_ref_eq, Std.bind_ok, ho]
    cases hst : o.state <;> simp only [hst, Std.bind_ok, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hs1_exec ⊢
    · by_cases hdl : o.deadline ≤ s.now
      · have hd_dl : decide (o.deadline ≤ s.now) = true := decide_eq_true hdl
        simp only [hd_dl, ↓reduceIte] at hs1_exec ⊢
        rw [hs1_exec, Std.bind_ok, hat1, Std.bind_ok, ← hs1_now]; exact hloop2
      · have hd_dl : decide (o.deadline ≤ s.now) = false := decide_eq_false hdl
        simp only [hd_dl, Bool.false_eq_true, ↓reduceIte] at hs1_exec ⊢
        rw [ok.injEq] at hs1_exec; subst hs1_exec
        rw [Std.bind_ok, hat1, Std.bind_ok]; exact hloop2
    · rw [ok.injEq] at hs1_exec; subst hs1_exec
      rw [hat1, Std.bind_ok]; exact hloop2
    · rw [ok.injEq] at hs1_exec; subst hs1_exec
      rw [hat1, Std.bind_ok]; exact hloop2

/-- The timer of a failed row ran out: its cooldown ended and the row is
removed. The model's entry was already deleted at the failure, so only the
clock reading moves (`tick`). -/
private theorem neighbour_timer_failed {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (place : Usize) (hpl : place.val < 8) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hfl : n.failed = true) (hdue : n.deadline.val ≤ s.now.val) :
    ∃ s' es q',
      discovery.Link.neighbour_timer Mem s s.now n = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      s' = { s with
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
        due := s'.due } ∧
      s'.due.val ≤ s.due.val ∧
      StateInv c s' q' := by
  have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn
  have hn_nm := inv.cache_nonmcast n hn_mem hnz
  have hwn : n.want_ns = .Nothing := (inv.cache_failed n hn_mem hnz hfl).2.1
  have hq_none : q.nd.cache (ip6Of n.address) = none := by
    rw [cache_of_mem inv hn_mem hnz, hfl]; rfl
  have huniq : ∀ nb ∈ s.nd.cache.val, nb.address = n.address → nb = n := by
    intro nb hnb ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
    have hjp : j = place.val := by
      by_contra hne
      exact inv.cache_nodup j place.val hj8 hpl hne _ _ (List.getElem?_eq_getElem hj) hn (ha ▸ hnz) hnz ha
    subst hjp
    have h := List.getElem?_eq_getElem hj; rw [hn] at h; exact Option.some.inj h.symm
  have hq_not_ns : ∀ p ∈ q.nd.owedNs, p.1 ≠ ip6Of n.address := by
    intro p hp heq
    obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp (inv.owedNs_perm.mem_iff.mp hp)
    by_cases hz : (nb.address == 0#u128) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hfp; cases hfp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hfp
      cases hwn' : nb.want_ns <;> simp only [readSolicit, hwn', Option.map_none, Option.map_some] at hfp
      · cases hfp
      all_goals
        cases hfp
        have ha : nb.address = n.address := ip6Of_inj heq
        rw [huniq nb hnb ha, hwn] at hwn'; cases hwn'
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hno : readActions nd.NO_ACTIONS = [] := by simp [readActions, nd.NO_ACTIONS]
  have hqb : apply6QBase s q n.address none nd.NO_ACTIONS discovery.Confirmed.No m =
      { q.at s.now.val with nd := { q.nd with missedDeadline := m } } := by
    rw [state_at_self q s.now.val inv.clock_eq]
    dsimp only [apply6QBase]; rw [hno]
    dsimp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    simp only [Option.map_none, Option.any_none, Bool.and_false, List.contains_nil, List.filter_nil,
      List.map_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
    have hch : ¬ (q.nd.cache (ip6Of n.address)).map (·.reach) ≠ none := by simp [hq_none]
    have hch_f : decide ((q.nd.cache (ip6Of n.address)).map (·.reach) ≠ none) = false := decide_eq_false hch
    have hcf : (fun x => if x = ip6Of n.address then none else q.nd.cache x) = q.nd.cache := by
      funext x; split_ifs with hx
      · subst hx; exact hq_none.symm
      · rfl
    have hns : q.nd.owedNs.filter (fun p => if p.1 = ip6Of n.address then false else true) = q.nd.owedNs := by
      rw [List.filter_eq_self]; intro p hp; simp [hq_not_ns p hp]
    simp only [hch_f, Bool.or_false, Bool.false_eq_true, nd.NO_ACTIONS, ne_eq, not_true_eq_false, and_false,
      ↓reduceIte, hcf, hns, _root_.Link.Calls.pushOwedUp_nil]
  have hstep : _root_.Link.Calls.Step c q (.tick s.now.val)
      (apply6QBase s q n.address none nd.NO_ACTIONS discovery.Confirmed.No m) := by
    rw [hqb]; exact ⟨by rw [inv.clock_eq], m, hm, rfl⟩
  obtain ⟨s', es, q', happly, hs'_eq, hpost, hruns, hsil, hinv'⟩ :=
    apply6_spec inv n.address none nd.NO_ACTIONS discovery.Confirmed.No m hm hnz hn_nm
      (fun _ h => by cases h) ⟨by simp [nd.NO_ACTIONS], by simp [nd.NO_ACTIONS]⟩
      (fun _ h => by cases h) (by simp [nd.NO_ACTIONS]) (fun _ h => by cases h) (by simp [nd.NO_ACTIONS])
      (fun _ h => by cases h) false (fun _ => cacheRow_failure_due inv hn hnz (fun _ => hdue))
  have hnt : discovery.Link.neighbour_timer Mem s s.now n = ok s' := by
    unfold discovery.Link.neighbour_timer
    rw [ite_eq_left_of_eq_true _ _ (eq_true hfl)]
    exact happly
  exact ⟨s', .tick s.now.val :: es, q', hnt, runs_append (runs_single_step hstep) hruns,
    fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩)
      (fun h => (hsil e h).1),
    hs'_eq, hpost.1, hinv'⟩

/-- Full spec for `discovery.Link.neighbour_timer`: handles a failed row's cooldown end,
`ReachableTimeout`, `DelayTimeout`, and `RetransTimeout` (both `sent < 3`
re-solicitation and `sent = 3` deletion/unreachable). -/
theorem neighbour_timer_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (place : Usize) (hpl : place.val < 8) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hwn : n.want_ns = .Nothing)
    (hFailedDue : n.failed = true → n.deadline.val ≤ s.now.val) :
    ∃ s' es q',
      discovery.Link.neighbour_timer Mem s s.now n = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      s' = { s with
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
        due := s'.due } ∧
      s'.due.val ≤ s.due.val ∧
      StateInv c s' q' := by
  by_cases hfl : n.failed = true
  · exact neighbour_timer_failed inv place hpl n hn hnz hfl (hFailedDue hfl)
  have hlive : n.failed = false := by simpa using hfl
  have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn
  have hn_cf := inv.cache_fields n hn_mem hnz
  have hn_nm := inv.cache_nonmcast n hn_mem hnz
  have huniq : ∀ nb ∈ s.nd.cache.val, nb.address = n.address → nb = n := by
    intro nb hnb ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
    have hjp : j = place.val := by
      by_contra hne
      exact inv.cache_nodup j place.val hj8 hpl hne _ _ (List.getElem?_eq_getElem hj) hn (ha ▸ hnz) hnz ha
    subst hjp
    have h := List.getElem?_eq_getElem hj; rw [hn] at h; exact Option.some.inj h.symm
  have hq_cache_n : q.nd.cache (ip6Of n.address) = some (readEntry n.entry) :=
    neighbour_cache_read inv place hpl n hn hnz hlive
  have hnot_owed_ns : (ip6Of n.address, _root_.Link.Nd.Host.Action.multicastNs) ∉ q.nd.owedNs ∧
      (ip6Of n.address, _root_.Link.Nd.Host.Action.unicastNs) ∉ q.nd.owedNs := by
    constructor <;> intro hmem
    all_goals
      have h1 := inv.owedNs_perm.subset hmem
      obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp h1
      by_cases h0 : (nb.address == 0#u128) = true
      · simp [h0] at hfp
      · simp only [h0, ↓reduceIte] at hfp
        cases hnbw : nb.want_ns <;> simp [readSolicit, hnbw] at hfp
        all_goals
          have ha : nb.address = n.address := ip6Of_inj hfp
          have heq := huniq nb hnb ha
          rw [heq, hwn] at hnbw; cases hnbw
  cases hrc : n.entry.reach with
  | Stale =>
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, inv⟩
    unfold discovery.Link.neighbour_timer
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlive])), hrc]
  | Reachable =>
    by_cases hel : n.since.val + s.nd.reachable_ms.val ≤ s.now.val
    · obtain ⟨s', es, q', nb', hnt_exec, hruns, hsil, -, hs'_eq, hdue, -, -, -, hinv'⟩ :=
        neighbour_timer_aged_spec inv place hpl n hn hnz hrc hel
      exact ⟨s', es, q', hnt_exec, hruns, hsil, hs'_eq, hdue, hinv'⟩
    · have hel_f : elapsed s.now n.since s.nd.reachable_ms = ok false := by
        rw [elapsed_spec, decide_eq_false hel]
      refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, inv⟩
      unfold discovery.Link.neighbour_timer
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlive])), hrc, hel_f, Std.bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
  | Delay =>
    have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [nd.DELAY_FIRST_PROBE_TIME_MS]
    by_cases hel : n.since.val + 5000 ≤ s.now.val
    · have hel_t : elapsed s.now n.since nd.DELAY_FIRST_PROBE_TIME_MS = ok true := by
        rw [elapsed_spec, h5000, decide_eq_true hel]
      let after1 : Option nd.Entry := some { n.entry with reach := .Probe }
      let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Unicast }
      have hnud : nd.nud_step (some n.entry) nd.Event.DelayTimeout = ok (after1, acts) := by
        dsimp only [after1, acts]
        cases hne : n.entry with
        | mk rc lk rt =>
          rw [hne] at hrc; dsimp only at hrc; subst hrc
          unfold nd.nud_step nd.soliciting nd.in_state; simp [nd.NO_ACTIONS, Std.bind_ok]
      obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
      have hstep_nud : _root_.Link.Calls.Step c q (.nud s.now.val (ip6Of n.address) .delayTimeout)
          (apply6QBase s q n.address after1 acts discovery.Confirmed.No m) := by
        refine ⟨by rw [inv.clock_eq], Or.inr (Or.inl rfl), ?_, m, hm, ?_⟩
        · dsimp only [_root_.Link.Nd.Host.TimerAfter, _root_.Link.Nd.Host.delayFirstProbeTime]
          rw [← hn_cf.1 hlive]; exact hel
        · dsimp only [apply6QBase, readConfirmed, _root_.Link.Calls.NdState.applyNud]
          rw [state_at_self q s.now.val inv.clock_eq, hq_cache_n]
          have hnud_r : _root_.Link.Nd.Host.nudStep (some (readEntry n.entry)) .delayTimeout =
              (after1.map readEntry, readActions acts) := by
            dsimp only [after1, acts]
            cases hne : n.entry with
            | mk rc lk rt =>
              rw [hne] at hrc; dsimp only at hrc; subst hrc
              simp [readEntry, readReach, readActions, nd.NO_ACTIONS, _root_.Link.Nd.Host.nudStep]
          rw [hnud_r]
          have hnotFail : (readActions acts).contains .addressUnreachable = false := by
            rw [readActions_contains_unreach]; simp [acts, nd.NO_ACTIONS]
          simp only [Bool.false_and, hnotFail, Bool.false_eq_true, ↓reduceIte]
          have hsince_eq : (fun x => if x = ip6Of n.address ∧ acts.solicit ≠ .Nothing then s.now.val
              else ((q.nd.setEntry s.now.val (ip6Of n.address) (after1.map readEntry) false).act (ip6Of n.address) (readActions acts) c.maxOwedUp).since x) =
              ((q.nd.setEntry s.now.val (ip6Of n.address) (after1.map readEntry) false).act (ip6Of n.address) (readActions acts) c.maxOwedUp).since := by
            funext x; split_ifs with hx
            · rw [hx.1]; simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hq_cache_n, after1, readEntry, readReach, hrc]
            · rfl
          have hact_eq : (q.nd.setEntry s.now.val (ip6Of n.address) (after1.map readEntry) false).act (ip6Of n.address) (readActions acts) (if acts.queued = .Unreachable then some 16 else none) =
              (q.nd.setEntry s.now.val (ip6Of n.address) (after1.map readEntry) false).act (ip6Of n.address) (readActions acts) c.maxOwedUp := by
            simp [acts, nd.NO_ACTIONS, readActions, _root_.Link.Calls.NdState.act]
          rw [hact_eq]; simp only [hsince_eq]
      have hne1 : n.address ≠ 1#u128 := hn_cf.2.2.2.2.2.2.2.1 (Or.inr (Or.inl hrc))
      obtain ⟨s', es, q', happly, hs'_eq, hpost, hruns, hsil, hinv'⟩ :=
        apply6_spec inv n.address after1 acts discovery.Confirmed.No m hm
          hnz hn_nm
          (fun _ _ _ => hne1)
          ⟨by simp [acts], fun _ => ⟨{ n.entry with reach := .Probe }, rfl, rfl⟩⟩
          (fun _ _ _ _ => by simp [acts])
          (by simp [acts, nd.NO_ACTIONS])
          (fun _ _ _ hall => by
            have h := hall n hn_mem rfl; rw [hrc] at h
            rcases h with h | h | h <;> first | (rw [hlive] at h; cases h) | cases h)
          (fun _ nb hnb hna hsame => by rw [huniq nb hnb hna] at hsame; simp [after1, hrc] at hsame)
          (fun _ _ hall => absurd rfl (hall n hn_mem)) false
          (fun _ => cacheRow_failure_due inv hn hnz (by simp [hlive]))
      have hnt_exec : discovery.Link.neighbour_timer Mem s s.now n = ok s' := by
        unfold discovery.Link.neighbour_timer
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlive])), hrc, hel_t, Std.bind_ok]; simp only [↓reduceIte, hnud, Std.bind_ok, uncurry_apply_pair]
        exact happly
      exact ⟨s', .nud s.now.val (ip6Of n.address) .delayTimeout :: es, q', hnt_exec,
        runs_append (runs_single_step hstep_nud) hruns,
        fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩) (fun h => (hsil e h).1),
        hs'_eq, hpost.1, hinv'⟩
    · have hel_f : elapsed s.now n.since nd.DELAY_FIRST_PROBE_TIME_MS = ok false := by
        rw [elapsed_spec, h5000, decide_eq_false hel]
      refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, inv⟩
      unfold discovery.Link.neighbour_timer
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlive])), hrc, hel_f, Std.bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
  | Incomplete | Probe =>
    by_cases hel : n.since.val + s.nd.retrans_ms.val ≤ s.now.val
    · have hel_t : elapsed s.now n.since s.nd.retrans_ms = ok true := by
        rw [elapsed_spec, decide_eq_true hel]
      by_cases hlt3 : n.sent.val < 3
      · let sol : nd.Solicit := match n.entry.reach with | .Incomplete => .Multicast | _ => .Unicast
        let acts : nd.Actions := { nd.NO_ACTIONS with solicit := sol }
        have hsol_ne : acts.solicit ≠ .Nothing := by
          dsimp only [acts, sol]; rw [hrc]; intro h; cases h
        have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, acts) := by
          dsimp only [acts, sol]
          have hlt_u8 : n.sent < 3#u8 := hlt3
          rcases hne : n.entry with ⟨rc, lk, rt⟩
          rw [hne] at hrc; dsimp only at hrc ⊢; subst hrc
          unfold nd.nud_step nd.retrans_timeout nd.soliciting
          simp only [nd.NO_ACTIONS, nd.MAX_MULTICAST_SOLICIT, nd.MAX_UNICAST_SOLICIT, Std.bind_ok]
          rw [ite_eq_left hlt_u8]
        obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
        have hstep_nud : _root_.Link.Calls.Step c q (.nud s.now.val (ip6Of n.address) (.retransTimeout n.sent.val))
            (apply6QBase s q n.address (some n.entry) acts discovery.Confirmed.No m) := by
          have hqsent : q.nd.sent (ip6Of n.address) = n.sent.val := (hn_cf.2.2.1 hlive).symm
          refine ⟨by rw [inv.clock_eq], Or.inr (Or.inr ⟨by rw [hqsent], by rw [hq_cache_n]; simp [readEntry, readReach, hrc], hnot_owed_ns.1, hnot_owed_ns.2⟩), ?_, m, hm, ?_⟩
          · dsimp only [_root_.Link.Nd.Host.TimerAfter]; rw [inv.vars_eq, ← hn_cf.1 hlive]; exact hel
          · dsimp only [apply6QBase, readConfirmed, _root_.Link.Calls.NdState.applyNud]
            rw [state_at_self q s.now.val inv.clock_eq, hq_cache_n]
            have hnud_r : _root_.Link.Nd.Host.nudStep (some (readEntry n.entry)) (.retransTimeout n.sent.val) =
                ((some n.entry).map readEntry, readActions acts) := by
              dsimp only [acts, sol]
              rcases hne : n.entry with ⟨rc, lk, rt⟩
              rw [hne] at hrc; dsimp only at hrc ⊢; subst hrc
              simp [readEntry, readReach, readActions, nd.NO_ACTIONS, _root_.Link.Nd.Host.nudStep,
                _root_.Link.Nd.Host.maxMulticastSolicit, _root_.Link.Nd.Host.maxUnicastSolicit, hlt3]
            rw [hnud_r]
            have hnotFail : (readActions acts).contains .addressUnreachable = false := by
              rw [readActions_contains_unreach]; simp [acts, nd.NO_ACTIONS]
            simp only [Option.map_some, Bool.false_and, eq_true hsol_ne, and_true,
              hnotFail, Bool.false_eq_true, ↓reduceIte]
            have hact_eq : (q.nd.setEntry s.now.val (ip6Of n.address) (some (readEntry n.entry)) false).act (ip6Of n.address) (readActions acts) (if acts.queued = .Unreachable then some 16 else none) =
                (q.nd.setEntry s.now.val (ip6Of n.address) (some (readEntry n.entry)) false).act (ip6Of n.address) (readActions acts) c.maxOwedUp := by
              have hnu : (readActions acts).contains .addressUnreachable = false := by
                rw [readActions_contains_unreach]; simp [acts, nd.NO_ACTIONS]
              have hnu' : _root_.Link.Nd.Host.Action.addressUnreachable ∉ readActions acts := by
                simpa [List.contains_iff_mem] using hnu
              simp [_root_.Link.Calls.NdState.act, hnu']
            rw [hact_eq]
        have hne1 : n.address ≠ 1#u128 := by
          apply hn_cf.2.2.2.2.2.2.2.1; rw [hrc]; simp
        obtain ⟨s', es, q', happly, hs'_eq, hpost, hruns, hsil, hinv'⟩ :=
          apply6_spec inv n.address (some n.entry) acts discovery.Confirmed.No m hm
            hnz hn_nm
            (fun _ _ _ => hne1)
            ⟨fun h => ⟨n.entry, rfl, by simp [acts, sol, hrc] at h ⊢⟩,
             fun h => ⟨n.entry, rfl, by simp [acts, sol, hrc] at h ⊢⟩⟩
            (fun _ _ _ _ => hsol_ne)
            (by simp [acts, nd.NO_ACTIONS])
            (fun _ _ _ hall => by
            have h := hall n hn_mem rfl; rw [hrc] at h
            rcases h with h | h | h <;> first | (rw [hlive] at h; cases h) | cases h)
            (fun _ nb hnb hna _ => by rw [huniq nb hnb hna]; exact ⟨hwn, hlt3⟩)
            (fun _ _ hall => absurd rfl (hall n hn_mem)) false
            (fun _ => cacheRow_failure_due inv hn hnz (by simp [hlive]))
        have hnt_exec : discovery.Link.neighbour_timer Mem s s.now n = ok s' := by
          unfold discovery.Link.neighbour_timer
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlive])), hrc, hel_t, Std.bind_ok]; simp only [↓reduceIte, hnud, Std.bind_ok, uncurry_apply_pair]
          exact happly
        exact ⟨s', .nud s.now.val (ip6Of n.address) (.retransTimeout n.sent.val) :: es, q', hnt_exec,
          runs_append (runs_single_step hstep_nud) hruns,
          fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩) (fun h => (hsil e h).1),
          hs'_eq, hpost.1, hinv'⟩
      · have hsent3_val : n.sent.val = 3 := by have := hn_cf.2.2.2.1; omega
        have hsent3 : n.sent = 3#u8 := UScalar.eq_of_val_eq hsent3_val
        let acts : nd.Actions :=
          { routers := .Keep
            solicit := .Nothing
            queued := match n.entry.reach with | .Incomplete => .Unreachable | _ => .Keep }
        have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, acts) := by
          rw [hsent3]; dsimp only [acts]
          rcases hne : n.entry with ⟨rc, lk, rt⟩
          rw [hne] at hrc; dsimp only at hrc ⊢; subst hrc
          unfold nd.nud_step nd.retrans_timeout; simp [nd.NO_ACTIONS, nd.MAX_MULTICAST_SOLICIT, nd.MAX_UNICAST_SOLICIT, Std.bind_ok]
        obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
        let qNext :=
          if acts.queued = .Unreachable then apply6FailureQBase s q n.address m
          else apply6QBase s q n.address none acts discovery.Confirmed.No m
        have hstep_nud (hspace : acts.queued = .Unreachable → s.owed_up_len.val < 16) :
            _root_.Link.Calls.Step c q (.nud s.now.val (ip6Of n.address) (.retransTimeout 3)) qNext := by
          have hqsent : q.nd.sent (ip6Of n.address) = 3 := by rw [← hn_cf.2.2.1 hlive, hsent3_val]
          refine ⟨by rw [inv.clock_eq], Or.inr (Or.inr ⟨by rw [hqsent], by rw [hq_cache_n]; simp [readEntry, readReach, hrc], hnot_owed_ns.1, hnot_owed_ns.2⟩), ?_, m, hm, ?_⟩
          · dsimp only [_root_.Link.Nd.Host.TimerAfter]; rw [inv.vars_eq, ← hn_cf.1 hlive]; exact hel
          · rw [state_at_self q s.now.val inv.clock_eq]
            unfold _root_.Link.Calls.NdState.applyNud
            rw [hq_cache_n]
            have hnud_r : _root_.Link.Nd.Host.nudStep (some (readEntry n.entry)) (.retransTimeout 3) =
                (none, readActions acts) := by
              dsimp only [acts]
              rcases hne : n.entry with ⟨rc, lk, rt⟩
              rw [hne] at hrc; dsimp only at hrc ⊢; subst hrc
              simp [readEntry, readReach, readActions, _root_.Link.Nd.Host.nudStep,
                _root_.Link.Nd.Host.maxMulticastSolicit, _root_.Link.Nd.Host.maxUnicastSolicit]
            have hact_sol : acts.solicit = .Nothing := rfl
            rw [hnud_r]
            have hfail := readActions_contains_unreach acts
            have hnotBlocked : ((readActions acts).contains .addressUnreachable &&
                c.maxOwedUp.any (· ≤ q.nd.owedUp.length)) = false := by
              by_cases hf : acts.queued = .Unreachable
              · have hlen : q.nd.owedUp.length < 16 := by
                  rw [inv.owed_up_eq]
                  simpa [ringElems] using hspace hf
                rw [hfail]
                simp only [hf, decide_true, inv.maxOwedUp_eq, Option.any_some,
                  decide_eq_false (Nat.not_le.mpr hlen), Bool.and_false]
              · rw [hfail]
                simp only [hf, decide_false, Bool.false_and]
            simp only [hnotBlocked, Bool.false_eq_true, ↓reduceIte]
            have hact_eq : (q.nd.setEntry s.now.val (ip6Of n.address) none false).act (ip6Of n.address) (readActions acts) (if acts.queued = .Unreachable then some 16 else none) =
                (q.nd.setEntry s.now.val (ip6Of n.address) none false).act (ip6Of n.address) (readActions acts) c.maxOwedUp := by
              rw [inv.maxOwedUp_eq]
              cases hq_a : acts.queued
              · have hnu : (readActions acts).contains .addressUnreachable = false := by rw [readActions_contains_unreach, hq_a]; rfl
                have hnu' : _root_.Link.Nd.Host.Action.addressUnreachable ∉ readActions acts := by simpa [List.contains_iff_mem] using hnu
                simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.pushOwedUp_nil, hnu']
              · have hnu : (readActions acts).contains .addressUnreachable = false := by rw [readActions_contains_unreach, hq_a]; rfl
                have hnu' : _root_.Link.Nd.Host.Action.addressUnreachable ∉ readActions acts := by simpa [List.contains_iff_mem] using hnu
                simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.pushOwedUp_nil, hnu']
              · rfl
            have hsince_eq : (fun x => if x = ip6Of n.address then s.now.val
                else ((q.nd.setEntry s.now.val (ip6Of n.address) none false).act (ip6Of n.address) (readActions acts) c.maxOwedUp).since x) =
                ((q.nd.setEntry s.now.val (ip6Of n.address) none false).act (ip6Of n.address) (readActions acts) c.maxOwedUp).since := by
              funext x; split_ifs with hx
              · subst hx; simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hq_cache_n]
              · rfl
            let updated := (q.nd.setEntry s.now.val (ip6Of n.address) none false).act
              (ip6Of n.address) (readActions acts) (if acts.queued = .Unreachable then some 16 else none)
            rw [hsince_eq, ← hact_eq]
            simp only [hfail]
            by_cases hf : acts.queued = .Unreachable
            · have eqActs : acts = { routers := .Keep, solicit := .Nothing, queued := .Unreachable } := by
                cases actualReach : n.entry.reach <;> simp [acts, actualReach] at hf ⊢
              let hop := ip6Of n.address
              let expiry := min (2 ^ 64 - 2) (s.now.val + 3000)
              let cooled := { updated with
                missedDeadline := m
                failedUntil := fun a => if a = hop then some expiry else updated.failedUntil a }
              have exactFailure : apply6FailureQBase s q n.address m = { q with nd := cooled } := by
                simp only [cooled, updated, eqActs, apply6FailureQBase, apply6QBase, hop, expiry,
                  ↓reduceIte, Option.map_none, Option.any_none, Bool.and_false, Bool.false_eq_true,
                  readConfirmed, ne_eq, not_true_eq_false, and_false,
                  _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
              simp only [qNext, hf, decide_true, ↓reduceIte]
              simpa only [cooled, updated, hf, ↓reduceIte] using exactFailure
            · have exactQuiet : apply6QBase s q n.address none acts discovery.Confirmed.No m =
                  { q with nd := { updated with missedDeadline := m } } := by
                simp only [apply6QBase, updated, readConfirmed, Option.map_none, Option.any_none,
                  Bool.and_false, Bool.false_eq_true, hact_sol, ne_eq, not_true_eq_false, and_false,
                  ↓reduceIte]
              simp only [qNext, hf, decide_false, Bool.false_eq_true, ↓reduceIte]
              simpa only [updated, hf, ↓reduceIte] using exactQuiet
        have hnt_of : ∀ s'', discovery.Link.apply6 Mem s s.now n.address none acts discovery.Confirmed.No = ok s'' →
            discovery.Link.neighbour_timer Mem s s.now n = ok s'' := by
          intro s'' happly
          unfold discovery.Link.neighbour_timer
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlive])), hrc, hel_t, Std.bind_ok]
          simp only [↓reduceIte, hnud, Std.bind_ok, uncurry_apply_pair]
          exact happly
        by_cases hinc : n.entry.reach = .Incomplete
        · have hacts : acts = { routers := .Keep, solicit := .Nothing, queued := .Unreachable } := by
            simp [acts, hinc]
          obtain ⟨s', happly, hs'_eq, hdue, hres⟩ :=
            apply6_unreach_spec inv place hpl n hn hnz hlive hinc hwn m hm
          rw [← hacts] at happly
          rcases hres with ⟨hroom, hinv'⟩ | ⟨-, hss⟩
          · exact ⟨s', [.nud s.now.val (ip6Of n.address) (.retransTimeout 3)], _, hnt_of s' happly,
              runs_single_step (by simpa [qNext, hacts] using hstep_nud (fun _ => hroom)),
              fun e he => by simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩,
              hs'_eq, hdue, hinv'⟩
          · rw [hss] at happly
            exact ⟨s, [], q, hnt_of s happly, .nil rfl, by simp, rfl, le_refl _, inv⟩
        obtain ⟨s', es, q', happly, hs'_eq, hpost, hruns, hsil, hinv'⟩ :=
          apply6_spec inv n.address none acts discovery.Confirmed.No m hm
            hnz hn_nm
            (fun _ ha => by cases ha)
            ⟨by simp [acts], by simp [acts]⟩
            (fun _ ha => by cases ha)
            (by simp [acts, hinc])
            (fun _ ha => by cases ha)
            (by simp [acts])
            (fun _ ha => by cases ha) false (fun _ => cacheRow_failure_due inv hn hnz (by simp [hlive]))
        exact ⟨s', .nud s.now.val (ip6Of n.address) (.retransTimeout 3) :: es, q', hnt_of s' happly,
          runs_append (runs_single_step (by
            have hnotFail : acts.queued ≠ .Unreachable := by simp [acts, hinc]
            simpa [qNext, hnotFail] using hstep_nud (fun h => (hnotFail h).elim))) hruns,
          fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩) (fun h => (hsil e h).1),
          hs'_eq, hpost.1, hinv'⟩
    · have hel_f : elapsed s.now n.since s.nd.retrans_ms = ok false := by
        rw [elapsed_spec, decide_eq_false hel]
      refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, inv⟩
      unfold discovery.Link.neighbour_timer
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlive])), hrc, hel_f, Std.bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]

/-- Helper for the `nsUnsendable` branch inside `discovery.Link.timers_loop1`. -/
private theorem timers_loop1_ns_unsendable {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hdue_le : s.due.val ≤ s.now.val)
    (place : Usize) (hpl : place.val < 8) (n : nd.Neighbour6)
    (hn_get : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hwn_nz : n.want_ns ≠ .Nothing) (hno_ass : ¬ ∃ a, q.nd.assigned a = true) :
    let sent1 := core.num.U8.saturating_add n.sent 1#u8
    ∃ dl1 s' es q',
      discovery.active_at (core.num.U64.saturating_add s.now s.nd.retrans_ms) = ok dl1 ∧
      s' = { s with
        nd := { s.nd with
          cache := arrayMutBack s.nd.cache
            (s.nd.cache.to_slice.set place { n with since := s.now, deadline := dl1, sent := sent1, want_ns := .Nothing }) } } ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      StateInv c s' q' := by
  intro sent1
  have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn_get
  have hn_cf := inv.cache_fields n hn_mem hnz
  obtain ⟨hsent_lt3, hreach_ip⟩ := hn_cf.2.2.2.2.2.2.1 hwn_nz
  obtain ⟨act, hact_eq⟩ : ∃ act, readSolicit n.want_ns = some act := by
    cases h : n.want_ns <;> simp [h, readSolicit] at hwn_nz ⊢
  obtain ⟨dl1, hdl1, hdl1v, hdl1_lt⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.retrans_ms)
  have hdl1_val : dl1.val = activeAt (s.now.val + s.nd.retrans_ms.val) := by
    rw [hdl1v, u64_saturating_add_val]; unfold activeAt; simp only [u64_max_nat]; omega
  have hsent1_val : sent1.val = n.sent.val + 1 := by
    have h := UScalar.saturating_add_val_eq n.sent 1#u8
    change sent1.val = min (UScalar.max .U8) (n.sent.val + (1#u8).val) at h
    have hmax : (UScalar.max .U8 : Nat) = 255 := by simp [UScalar.max, U8.max, U8.numBits]
    have h1 : (1#u8).val = 1 := rfl
    omega
  let n1 : nd.Neighbour6 := { n with since := s.now, deadline := dl1, sent := sent1, want_ns := .Nothing }
  let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s.nd.cache (s.nd.cache.to_slice.set place n1)
  have hc_val : c_arr.val = s.nd.cache.val.set place.val n1 := by
    have hb : (s.nd.cache.to_slice.set place n1).val = s.nd.cache.val.set place.val n1 := by
      rw [slice_set_val, Array.val_to_slice]
    exact (arrayMutBack_val s.nd.cache _ (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
  let s' : ArrayLink := { s with nd := { s.nd with cache := c_arr } }
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  let q' : _root_.Link.Calls.State := { q with nd := { q.nd with
      owedNs := q.nd.owedNs.erase (ip6Of n.address, act),
      sent := fun x => if x = ip6Of n.address then q.nd.sent x + 1 else q.nd.sent x,
      since := fun x => if x = ip6Of n.address then s.now.val else q.nd.since x,
      missedDeadline := m } }
  have hmem_ns : (ip6Of n.address, act) ∈ q.nd.owedNs := by
    apply inv.owedNs_perm.symm.subset
    exact List.mem_filterMap.mpr ⟨n, hn_mem, by simp [hnz, hact_eq]⟩
  have hstep : _root_.Link.Calls.Step c q (.nsUnsendable s.now.val (ip6Of n.address) act) q' := by
    refine ⟨by rw [inv.clock_eq], inv.ipv6_enabled, hmem_ns, hno_ass, m, hm, ?_⟩
    dsimp only [q']; rw [state_at_self q s.now.val inv.clock_eq]
  have hn_el : s.nd.cache.val[place.val]'(by rw [cache_len_8]; exact hpl) = n := by
    have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl : place.val < s.nd.cache.val.length)
    rw [hn_get] at h; exact Option.some.inj h.symm
  have hother_ne : ∀ j < 8, j ≠ place.val → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ n.address := by
    intro j hj hne nb hnb heq
    exact inv.cache_nodup j place.val hj hpl hne _ _ hnb hn_get (heq ▸ hnz) hnz heq
  have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
  refine ⟨dl1, s', [.nsUnsendable s.now.val (ip6Of n.address) act], q', hdl1, rfl, runs_single_step hstep,
    fun e he => by simp at he; subst he; exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩, ?_⟩
  exact
    { hinv_m with
      active_count_lt := by
        change activeCount c_arr.val < 8; rw [hc_val]
        have h1 := activeCount_set s.nd.cache.val place.val n1 (by rw [cache_len_8]; exact hpl)
        rw [hn_el] at h1
        have : activeCount (s.nd.cache.val.set place.val n1) = activeCount s.nd.cache.val :=
          Nat.add_right_cancel h1
        rw [this]; exact inv.active_count_lt
      cache_failed := by
        change ∀ x ∈ c_arr.val, _
        rw [hc_val]
        exact cacheFailed_set _ _ _ inv.cache_failed (fun hz hf =>
          absurd (inv.cache_failed n (List.mem_of_getElem? hn_get) hz hf).2.1 hwn_nz)
      nd_cooldown := by
        change NdCooldownInv c_arr.val s.now.val q'.nd
        rw [hc_val]
        have live : n.failed = false := by
          cases failed : n.failed
          · rfl
          · exact (hwn_nz (inv.cache_failed n hn_mem hnz failed).2.1).elim
        refine inv.nd_cooldown.writeWithoutFailure hn_get (by simp [live]) ?_ rfl
        simp [n1, live]
      cache_nodup := by
        intro i j hi hj hij x y hx hy h1nz h2nz
        change c_arr.val[i]? = some x at hx; change c_arr.val[j]? = some y at hy; rw [hc_val] at hx hy
        by_cases hi0 : i = place.val
        · subst hi0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl)] at hx; cases hx
          rw [List.getElem?_set_ne hij] at hy
          exact Ne.symm (hother_ne j hj (Ne.symm hij) y hy)
        · rw [List.getElem?_set_ne (Ne.symm hi0)] at hx
          by_cases hj0 : j = place.val
          · subst hj0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl)] at hy; cases hy
            exact hother_ne i hi hi0 x hx
          · rw [List.getElem?_set_ne (Ne.symm hj0)] at hy
            exact inv.cache_nodup i j hi hj hij x y hx hy h1nz h2nz
      cache_nonmcast := by
        intro nb hnb hnbz; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        by_cases hjp : j = place.val
        · subst hjp; rw [List.getElem_set_self]; exact inv.cache_nonmcast n hn_mem hnz
        · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
          exact inv.cache_nonmcast _ (List.getElem_mem (by simpa using hj)) hnbz
      cache_eq := by
        intro a; dsimp only [q', s']; rw [hc_val]
        rw [inv.cache_eq a]
        have hfind := cache_find?_set_other s.nd.cache.val place.val n1 (by rw [cache_len_8]; exact hpl)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
          (fun _ j hj hne nb hnb => hother_ne j (by rw [cache_len_8] at hj; exact hj) hne nb hnb) a
        rw [hfind, hn_el]; dsimp only [n1]
        by_cases ha : a = ip6Of n.address
        · subst ha
          have hfd_s : s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of n.address)) = some n := by
            have hcf := cache_find_iff_place s.nd n.address place (by omega)
              (fun h => absurd h hnz) (fun _ => ⟨hnz, n, hn_get, rfl⟩)
              (fun _ j hj nb hnb => hother_ne j (by omega) (by omega) nb hnb)
            rw [ite_eq_left hpl, hn_get] at hcf; exact hcf
          rw [hfd_s]; simp [hnz]
        · simp [ha]
      cache_fields := by
        intro nb hnb hnbz; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
        by_cases hjp : j = place.val
        · subst hjp; rw [List.getElem_set_self]
          have hlive_n : n.failed = false := live_of_want inv (List.mem_of_getElem? hn_get) hnz hwn_nz
          refine ⟨fun _ => by simp [s', n1, q'], by simp [s', n1],
            fun _ => by simp [s', n1, q', hsent1_val, hn_cf.2.2.1 hlive_n], by simp [s', n1, hsent1_val]; omega,
            by simp [s', n1], by simp [s', n1], by simp [s', n1],
            fun h => hn_cf.2.2.2.2.2.2.2.1 h,
            fun _ => by dsimp only [s', n1, cacheDeadline]; rcases hreach_ip with hrc | hrc <;> simp [hrc, hdl1_val],
            hn_cf.2.2.2.2.2.2.2.2.2⟩
        · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
          have hne_a := hother_ne j hj8 hjp _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8))
          have hne_ip : ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ ip6Of n.address :=
            fun e => hne_a (ip6Of_inj e)
          have hcf := inv.cache_fields _ (List.getElem_mem (by rw [cache_len_8]; exact hj8)) hnbz
          have hdl_eq : cacheDeadline s'.nd (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) =
              cacheDeadline s.nd (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) := rfl
          simpa [q', hne_ip, hdl_eq] using hcf
      owedNs_perm := by
        let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
          fun x => if x.address == 0#u128 then none else (readSolicit x.want_ns).map (ip6Of x.address, ·)
        have hfm := filterMap_set_perm f s.nd.cache.val place.val n1 (by rw [cache_len_8]; exact hpl)
        have hf0 : (f (s.nd.cache.val[place.val]'(by rw [cache_len_8]; exact hpl))).toList = [(ip6Of n.address, act)] := by
          rw [hn_el]; simp [f, hnz, hact_eq]
        have hf1 : (f n1).toList = [] := by simp [f, n1, readSolicit]
        change (q.nd.owedNs.erase (ip6Of n.address, act)).Perm (c_arr.val.filterMap f)
        rw [hc_val, hfm.1, hf1, List.append_nil]
        have hop : q.nd.owedNs.Perm (s.nd.cache.val.filterMap f) := inv.owedNs_perm
        have hp1 := (hfm.2 ▸ hop).erase (ip6Of n.address, act)
        rw [hf0] at hp1
        have hrot : (((s.nd.cache.val.take place.val).filterMap f ++ [(ip6Of n.address, act)] ++
            (s.nd.cache.val.drop (place.val + 1)).filterMap f)).Perm
            ((ip6Of n.address, act) :: ((s.nd.cache.val.take place.val).filterMap f ++
              (s.nd.cache.val.drop (place.val + 1)).filterMap f)) := by
          simpa only [List.append_assoc, List.singleton_append] using (List.perm_middle (a := (ip6Of n.address, act))
            (l₁ := (s.nd.cache.val.take place.val).filterMap f)
            (l₂ := (s.nd.cache.val.drop (place.val + 1)).filterMap f))
        have hp2 := hp1.trans (hrot.erase (ip6Of n.address, act))
        simpa [List.erase_cons_head] using hp2
      nsTimes_bound := by
        intro a t ht
        rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | h2
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          by_cases hjp : j = place.val
          · subst hjp; rw [hn_el] at hnba hnl
            left; refine ⟨n1, ?_, hnz, hnba, l, hnl, htl⟩
            change n1 ∈ c_arr.val; rw [hc_val]
            have hms : (s.nd.cache.val.set place.val n1)[place.val]'(by rw [List.length_set]; exact hj) = n1 := List.getElem_set_self _
            have hmem := List.getElem_mem (l := s.nd.cache.val.set place.val n1) (n := place.val) (by rw [List.length_set]; exact hj)
            rw [hms] at hmem; exact hmem
          · left; refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba, l, hnl, htl⟩
            change _ ∈ c_arr.val; rw [hc_val]
            have hms : (s.nd.cache.val.set place.val n1)[j]'(by rw [List.length_set]; exact hj) = s.nd.cache.val[j]'hj := List.getElem_set_ne (Ne.symm hjp) _
            have hmem := List.getElem_mem (l := s.nd.cache.val.set place.val n1) (n := j) (by rw [List.length_set]; exact hj)
            rw [hms] at hmem; exact hmem
        · refine Or.inr ⟨fun nb hnb => uncached_set (i := place.val) (n' := n1) h2.1 (fun _ => h2.1 n hn_mem hnz) nb
            (by change nb ∈ c_arr.val at hnb; rwa [hc_val] at hnb), h2.2⟩
      cache_spaced_le_since := by
        intro nb hnb hnbz l hl; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        by_cases hjp : j = place.val
        · subst hjp; rw [List.getElem_set_self] at hl ⊢; exact hn_cf.2.2.2.2.2.2.2.2.2 l hl
        · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hl ⊢
          exact inv.cache_spaced_le_since _ (List.getElem_mem (by simpa using hj)) hnbz l hl
      due_bound := by
        obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
        refine ⟨d1, d2, ?_, d4⟩
        intro nb hnb hnbz; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        by_cases hjp : j = place.val
        · subst hjp; rw [List.getElem_set_self]
          refine ⟨?_, fun h => absurd rfl h⟩
          have hd_lt : s.due.val ≤ U64.max - 1 := by
            have := (d3 n hn_mem hnz).2 hwn_nz; unfold activeAt at this; omega
          dsimp only [s', n1]; rw [hdl1_val]; unfold activeAt; omega
        · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
          exact d3 _ (List.getElem_mem (by simpa using hj)) hnbz }

/-- Loop invariant for `discovery.Link.timers_loop1`. -/
theorem timers_loop1_spec {c : _root_.Link.Calls.Config} :
    ∀ (k : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (place : Usize),
      place.val ≤ 8 → 8 - place.val = k →
      s.due.val ≤ s.now.val →
      ∃ s' es q',
        discovery.Link.timers_loop1 Mem s s.now place = ok
          (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
           s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
           s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
           s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e) ∧
        s' = { s with
          nd := { s.nd with
            cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
            generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
          owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
          owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
          due := s'.due } ∧
        s'.due.val ≤ s.due.val ∧
        StateInv c s' q' := by
  intro k
  induction k with
  | zero =>
    intro s q inv place hpl hdiff _
    have hge : ¬ (place < 8#usize) := fun h => by have : place.val < 8 := h; omega
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, inv⟩
    rw [discovery.Link.timers_loop1, cache_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hge)]
  | succ k ih =>
    intro s q inv place hpl hdiff hdue_le
    have hpl8 : place.val < 8 := by omega
    have hlt : place < 8#usize := hpl8
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
    have hn_get : s.nd.cache.val[place.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    -- One iteration body of `timers_loop1`
    have hbody : ∃ s1 es1 q1,
        (if n.address != 0#u128 then do
            let (s1_, b) ← match n.want_ns with | .Nothing => ok (nd.Solicit.Nothing, true) | .Multicast => ok (nd.Solicit.Multicast, false) | .Unicast => ok (nd.Solicit.Unicast, false)
            let i1 ← nd.Nd.assigned_source Mem s.nd
            if (¬ b) && (i1 = 0#u128) then do
              let (s2, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut s.nd.cache
              let (entry, index_mut_back) ← Slice.index_mut_usize s2 place
              let i2 ← lift (core.num.U8.saturating_add entry.sent 1#u8)
              let b1 ← match n.entry.reach with | .Incomplete => ok true | .Reachable => ok false | .Stale => ok false | .Delay => ok false | .Probe => ok true
              let (i3, back) ← if b1 then do let i4 ← lift (core.num.U64.saturating_add s.now s.nd.retrans_ms); let i5 ← discovery.active_at i4; ok (i5, fun s3 => s3)
                else ok (entry.deadline, fun s3 => s3)
              let s3 := index_mut_back { entry with since := s.now, deadline := i3, sent := i2, want_ns := nd.Solicit.Nothing }
              let s4 := back s3
              let t := as_mut_back s4
              ok { s with nd := { s.nd with cache := t } }
            else
              let b1 ← match s1_ with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
              if b1 && (n.deadline <= s.now) then discovery.Link.neighbour_timer Mem s s.now { n with want_ns := s1_ } else ok s
          else ok s) = ok s1 ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
        (∀ e ∈ es1, SilentAt c s.now.val e) ∧
        s1 = { s with
          nd := { s.nd with
            cache := s1.nd.cache, routers := s1.nd.routers, dests := s1.nd.dests,
            generation := s1.nd.generation, ns_unheld := s1.nd.ns_unheld }
          owed := s1.owed, owed_start := s1.owed_start, owed_len := s1.owed_len
          owed_up := s1.owed_up, owed_up_len := s1.owed_up_len
          due := s1.due } ∧
        s1.due.val ≤ s.due.val ∧
        StateInv c s1 q1 := by
      by_cases hnz : n.address = 0#u128
      · refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, inv⟩
        simp [hnz]
      · have hnz_b : (n.address != 0#u128) = true := bne_iff_ne.mpr hnz
        obtain ⟨asrc, hasrc, _, hasrc_z⟩ := assigned_source_spec s.nd inv.own_len_le
          (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
        have hno_ass : asrc = 0#u128 → ¬ ∃ a, q.nd.assigned a = true := by
          intro haz; rintro ⟨a, ha⟩
          unfold _root_.Link.Calls.NdState.assigned at ha
          rw [inv.own_eq, List.any_eq_true] at ha
          obtain ⟨x, hx, hxp⟩ := ha
          obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hx
          cases hst : o.state <;> simp [hst] at hfm
          · subst hfm; simp at hxp
          · exact hasrc_z haz o ho hst
        cases hwn : n.want_ns with
        | Nothing =>
          have hrec_n : { n with want_ns := nd.Solicit.Nothing } = n := by cases n; simp at hwn; subst hwn; rfl
          have hd_nt : decide (¬ true = true) = false := by decide
          have hd_nT : decide (¬ True) = false := by decide
          by_cases hdl : n.deadline ≤ s.now
          · have hd_dl : decide (n.deadline ≤ s.now) = true := decide_eq_true hdl
            obtain ⟨s1, es1, q1, hnt, hr1, hs1, h1eq, hdue1, hinv1⟩ :=
              neighbour_timer_spec inv place hpl8 n hn_get hnz hwn (fun _ => hdl)
            refine ⟨s1, es1, q1, ?_, hr1, hs1, h1eq, hdue1, hinv1⟩
            simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nt, hd_nT, Bool.false_and,
              Bool.false_eq_true, Bool.true_and, hd_dl, hrec_n, hnt]
          · have hd_dl : decide (n.deadline ≤ s.now) = false := decide_eq_false hdl
            refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, inv⟩
            simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nt, hd_nT, Bool.false_and,
              Bool.false_eq_true, Bool.true_and, hd_dl]
        | Multicast | Unicast =>
          have hwn_nz : n.want_ns ≠ .Nothing := by simp [hwn]
          have hd_nf : decide (¬ false = true) = true := by decide
          have hd_nF : decide (¬ False) = true := by decide
          by_cases has0 : asrc = 0#u128
          · obtain ⟨dl1, s1, es1, q1, hdl1, hs1_def, hr1, hs1, hinv1⟩ :=
              timers_loop1_ns_unsendable inv hdue_le place hpl8 n hn_get hnz hwn_nz (hno_ass has0)
            obtain ⟨⟨en0, hb0⟩, hm0, hen0v, hb0v⟩ := LinkStationSend.ok_of_spec
              (Slice.index_mut_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
            have hen0_eq : en0 = n := by
              have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8 : place.val < s.nd.cache.val.length)
              rw [hn_get] at h; simp only [Array.val_to_slice] at hen0v; rw [hen0v]; exact Option.some.inj h.symm
            have hreach_ip := ((inv.cache_fields n (List.mem_of_getElem? hn_get) hnz).2.2.2.2.2.2.1 hwn_nz).2
            have hd_as0 : decide (asrc = 0#u128) = true := decide_eq_true has0
            refine ⟨s1, es1, q1, ?_, hr1, hs1, by rw [hs1_def], by rw [hs1_def], hinv1⟩
            simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nf, hd_nF, hd_as0, Bool.true_and,
              mem_cache_mut, array_as_mut_eq, hm0, lift]
            rcases hreach_ip with hrc | hrc <;>
              (simp only [hrc, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, hdl1];
               rw [hs1_def, hen0_eq, hb0v])
          · refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, inv⟩
            have hd_as0 : decide (asrc = 0#u128) = false := decide_eq_false has0
            simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nf, hd_nF, hd_as0,
              Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨s1, es1, q1, hs1_exec, hruns1, hsil1, hs1_eq, hdue1, hinv1⟩ := hbody
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := place) (y := 1#usize) (usize_add1_bound (by omega)))
    have hs1_now : s1.now = s.now := by rw [hs1_eq]
    have hpl1_val : pl1.val = place.val + 1 := by simpa using hpl1v
    obtain ⟨s', es2, q', hloop2, hruns2, hsil2, hs'_eq, hdue2, hinv'⟩ :=
      ih hinv1 pl1 (by omega) (by omega) (by rw [hs1_now]; omega)
    refine ⟨s', es1 ++ es2, q', ?_, runs_append hruns1 hruns2,
      fun e he => (List.mem_append.mp he).elim (hsil1 e) (fun h => hs1_now ▸ hsil2 e h),
      by rw [hs'_eq, hs1_eq], by omega, hinv'⟩
    rw [discovery.Link.timers_loop1, cache_len_eq, Std.bind_ok, ite_eq_left hlt]
    simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok, hn]
    exact (congrArg (fun r => Std.bind r (fun self1 => do let place1 ← place + 1#usize; discovery.Link.timers_loop1 Mem self1 s.now place1)) hs1_exec).trans
      (by rw [Std.bind_ok, hpl1, Std.bind_ok, ← hs1_now]; exact hloop2)

/-- Loop invariant for `discovery.Link.timers_loop2`: expires all routers whose lifetime has elapsed,
emits silent `Step.routerExpires` events, preserves `StateInv`, and leaves all remaining routers
strictly live (`s.now < r.since + r.lifetime_ms`). -/
theorem timers_loop2_spec {c : _root_.Link.Calls.Config} :
    ∀ (k : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (r : Usize),
      r.val ≤ 2 → 2 - r.val = k →
      ∃ n' es q',
        discovery.Link.timers_loop2 Mem s.nd s.now r = ok n' ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e) ∧
        n' = { s.nd with routers := n'.routers, dests := n'.dests, generation := n'.generation } ∧
        (∀ j < 2, r.val ≤ j → ∀ rt, n'.routers.val[j]? = some rt → rt.address ≠ 0#u128 →
          s.now.val < rt.since.val + rt.lifetime_ms.val) ∧
        (∀ j < r.val, n'.routers.val[j]? = s.nd.routers.val[j]?) ∧
        StateInv c { s with nd := n' } q' := by
  intro k
  induction k with
  | zero =>
    intro s q inv r hr hdiff
    have hge : ¬ (r < 2#usize) := fun h => by have : r.val < 2 := h; omega
    refine ⟨s.nd, [], q, ?_, .nil rfl, by simp, rfl, fun j hj hge' => by omega, fun _ _ => rfl, inv⟩
    rw [discovery.Link.timers_loop2, routers_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hge)]
  | succ k ih =>
    intro s q inv r hr hdiff
    have hr2 : r.val < 2 := by omega
    have hlt : r < 2#usize := hr2
    have hlen2 : s.nd.routers.val.length = 2 := s.nd.routers.property
    obtain ⟨rt, hrt, hrtv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.routers.to_slice r (by simp [Slice.length, Array.val_to_slice, hlen2]; omega))
    have hrt_get : s.nd.routers.val[r.val]? = some rt := by
      rw [List.getElem?_eq_getElem (by rw [hlen2]; exact hr2)]; simp only [Array.val_to_slice] at hrtv; rw [hrtv]
    have hel_eq : elapsed s.now rt.since rt.lifetime_ms = ok (decide (rt.since.val + rt.lifetime_ms.val ≤ s.now.val)) :=
      elapsed_spec s.now rt.since rt.lifetime_ms
    -- One step at router slot `r`
    have hstep1 : ∃ n1 es1 q1,
        (if (rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ s.now.val) then do
            let (s1, as_mut_back) ← Mem.coreconvertAsMutSelf_Routers6SliceRouter6Inst.as_mut s.nd.routers
            let s2 ← Slice.update s1 r nd.NO_ROUTER6
            let t3 := as_mut_back s2
            let n1_ ← nd.Nd.drop_router Mem { s.nd with routers := t3 } rt.address
            let i15 ← lift (core.num.U64.wrapping_add n1_.generation 1#u64)
            ok (n1_.own, n1_.own_len, n1_.cache, n1_.routers, n1_.base_reachable_ms,
              n1_.reachable_ms, n1_.retrans_ms, n1_.cur_hop_limit, n1_.link_mtu,
              n1_.dad_transmits, n1_.loopback, n1_.solicitations, n1_.solicit_at,
              n1_.seed, i15, n1_.dests, n1_.enabled, n1_.enabled_at, n1_.rs_delay,
              n1_.last_rs, n1_.ns_unheld, n1_.dest_next)
          else
            ok (s.nd.own, s.nd.own_len, s.nd.cache, s.nd.routers, s.nd.base_reachable_ms,
              s.nd.reachable_ms, s.nd.retrans_ms, s.nd.cur_hop_limit, s.nd.link_mtu,
              s.nd.dad_transmits, s.nd.loopback, s.nd.solicitations, s.nd.solicit_at,
              s.nd.seed, s.nd.generation, s.nd.dests, s.nd.enabled, s.nd.enabled_at, s.nd.rs_delay,
              s.nd.last_rs, s.nd.ns_unheld, s.nd.dest_next)) = ok
          (n1.own, n1.own_len, n1.cache, n1.routers, n1.base_reachable_ms,
           n1.reachable_ms, n1.retrans_ms, n1.cur_hop_limit, n1.link_mtu,
           n1.dad_transmits, n1.loopback, n1.solicitations, n1.solicit_at,
           n1.seed, n1.generation, n1.dests, n1.enabled, n1.enabled_at, n1.rs_delay,
           n1.last_rs, n1.ns_unheld, n1.dest_next) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
        (∀ e ∈ es1, SilentAt c s.now.val e) ∧
        n1 = { s.nd with routers := n1.routers, dests := n1.dests, generation := n1.generation } ∧
        (∀ rt', n1.routers.val[r.val]? = some rt' → rt'.address ≠ 0#u128 → s.now.val < rt'.since.val + rt'.lifetime_ms.val) ∧
        (∀ j < 2, j ≠ r.val → n1.routers.val[j]? = s.nd.routers.val[j]?) ∧
        StateInv c { s with nd := n1 } q1 := by
      by_cases hexp : rt.address ≠ 0#u128 ∧ rt.since.val + rt.lifetime_ms.val ≤ s.now.val
      · obtain ⟨hnz, hle⟩ := hexp
        have hcond_t : ((rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ s.now.val)) = true := by
          rw [bne_iff_ne.mpr hnz, decide_eq_true hle]; rfl
        obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
          (Slice.update_spec s.nd.routers.to_slice r nd.NO_ROUTER6 (by simp [Slice.length, Array.val_to_slice, hlen2]; omega))
        let r_arr : Std.Array nd.Router6 2#usize := arrayMutBack s.nd.routers sl2
        have hr_val : r_arr.val = s.nd.routers.val.set r.val nd.NO_ROUTER6 := by
          have hb : sl2.val = s.nd.routers.val.set r.val nd.NO_ROUTER6 := by rw [hsl2v, slice_set_val, Array.val_to_slice]
          exact (arrayMutBack_val s.nd.routers sl2 (by rw [hb, List.length_set, hlen2]; rfl)).trans hb
        obtain ⟨n_drop, hdrop, hdrop_eq, _, hdrop_map⟩ := drop_router_spec { s.nd with routers := r_arr } rt.address
        have hdrop_dval : n_drop.dests.val = s.nd.dests.val.map (fun d => if d.hop = rt.address then nd.NO_DEST6 else d) :=
          hdrop_map hnz
        let gen1 := core.num.U64.wrapping_add n_drop.generation 1#u64
        let n1 : ArrayNd := { n_drop with generation := gen1 }
        have hn1_eq : n1 = { s.nd with routers := r_arr, dests := n_drop.dests, generation := gen1 } := by
          dsimp only [n1]; rw [hdrop_eq]
        obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
        let q1 : _root_.Link.Calls.State := { q with nd := { q.nd with
            routers := fun x => if x = ip6Of rt.address then none else q.nd.routers x,
            dest := q.nd.dest.dropRouter (ip6Of rt.address),
            missedDeadline := m } }
        have hrouters_pair : ∃ ra rb : nd.Router6, s.nd.routers.val = [ra, rb] := by
          cases hlst : s.nd.routers.val with
          | nil => simp [hlst] at hlen2
          | cons a tl =>
            cases tl with
            | nil => simp [hlst] at hlen2
            | cons b tl2 =>
              cases tl2 with
              | cons _ _ => simp [hlst] at hlen2
              | nil => exact ⟨a, b, rfl⟩
        obtain ⟨ra, rb, hpair⟩ := hrouters_pair
        have hne_pair : ra.address ≠ 0#u128 → rb.address ≠ 0#u128 → ra.address ≠ rb.address := by
          intro h1 h2
          exact inv.routers_nodup 0 1 (by decide) (by decide) (by decide) ra rb
            (by rw [hpair]; rfl) (by rw [hpair]; rfl) h1 h2
        have hq_rt : q.nd.routers (ip6Of rt.address) = some (rt.since.val + rt.lifetime_ms.val) := by
          rw [inv.routers_eq, hpair]
          rw [hpair] at hrt_get
          by_cases hr0 : r.val = 0
          · rw [hr0] at hrt_get; simp only [List.getElem?_cons_zero, Option.some.injEq] at hrt_get; subst hrt_get
            simp [List.find?_cons, hnz]
          · have hr1 : r.val = 1 := by omega
            rw [hr1] at hrt_get; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hrt_get; subst hrt_get
            by_cases ha0 : ra.address = 0#u128
            · simp [List.find?_cons, ha0, hnz]
            · have hne_ab : ra.address ≠ rb.address := hne_pair ha0 hnz
              have hne_ip : ip6Of ra.address ≠ ip6Of rb.address := fun e => hne_ab (ip6Of_inj e)
              simp [List.find?_cons, hne_ip, hnz]
        have hstep : _root_.Link.Calls.Step c q (.routerExpires s.now.val (ip6Of rt.address)) q1 := by
          refine ⟨by rw [inv.clock_eq], rt.since.val + rt.lifetime_ms.val, hq_rt, hle, m, hm, ?_⟩
          dsimp only [q1]; rw [state_at_self q s.now.val inv.clock_eq]
        have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
        refine ⟨n1, [.routerExpires s.now.val (ip6Of rt.address)], q1, ?_, runs_single_step hstep,
          fun e he => by simp at he; subst he; exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩,
          by rw [hn1_eq], ?_, ?_, ?_⟩
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond_t)]
          simp only [mem_routers_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair, hsl2, lift]
          change (do
            let n1_ ← nd.Nd.drop_router Mem { s.nd with routers := r_arr } rt.address
            ok (n1_.own, n1_.own_len, n1_.cache, n1_.routers, n1_.base_reachable_ms,
              n1_.reachable_ms, n1_.retrans_ms, n1_.cur_hop_limit, n1_.link_mtu,
              n1_.dad_transmits, n1_.loopback, n1_.solicitations, n1_.solicit_at,
              n1_.seed, core.num.U64.wrapping_add n1_.generation 1#u64, n1_.dests,
              n1_.enabled, n1_.enabled_at, n1_.rs_delay, n1_.last_rs, n1_.ns_unheld,
              n1_.dest_next)) = _
          rw [hdrop, bind_tc_ok]
        · intro rt' hget' hnz'; rw [hn1_eq] at hget'; dsimp only at hget'
          rw [hr_val, List.getElem?_set_self (by rw [hlen2]; exact hr2)] at hget'
          cases hget'; simp [nd.NO_ROUTER6] at hnz'
        · intro j hj hne; rw [hn1_eq]; dsimp only; rw [hr_val, List.getElem?_set_ne (Ne.symm hne)]
        · exact
            { hinv_m with
              transmits_eq := by rw [hn1_eq]; exact inv.transmits_eq
              dad_one := by rw [hn1_eq]; exact inv.dad_one
              loopback_s := by rw [hn1_eq]; exact inv.loopback_s
              own_len_le := by rw [hn1_eq]; exact inv.own_len_le
              own_nonzero := by rw [hn1_eq]; exact inv.own_nonzero
              own_nodup := by rw [hn1_eq]; exact inv.own_nodup
              own_eq := by rw [hn1_eq]; exact inv.own_eq
              dups_mem := by rw [hn1_eq]; exact inv.dups_mem
              own_dad_inv := by rw [hn1_eq]; exact inv.own_dad_inv
              own_refused_inv := by (try rw [hn1_eq]); exact inv.own_refused_inv
              active_count_lt := by rw [hn1_eq]; exact inv.active_count_lt
              cache_nodup := by rw [hn1_eq]; exact inv.cache_nodup
              cache_nonmcast := by rw [hn1_eq]; exact inv.cache_nonmcast
              cache_eq := by rw [hn1_eq]; exact inv.cache_eq
              cache_fields := by
                intro nb hnb hnbz; rw [hn1_eq] at hnb
                have hdl : cacheDeadline n1 nb = cacheDeadline s.nd nb := by unfold cacheDeadline; rw [hn1_eq]
                rw [hdl]; exact inv.cache_fields nb hnb hnbz
              cache_failed := by rw [hn1_eq]; exact inv.cache_failed
              nd_cooldown := by rw [hn1_eq]; exact inv.nd_cooldown
              owedNs_perm := by rw [hn1_eq]; exact inv.owedNs_perm
              nsTimes_bound := by rw [hn1_eq]; exact inv.nsTimes_bound
              ns_unheld_le := by rw [hn1_eq]; exact inv.ns_unheld_le
              cache_spaced_le_since := by rw [hn1_eq]; exact inv.cache_spaced_le_since
              routers_nodup := by
                intro i j hi hj hij x y hx hy h1nz h2nz
                rw [hn1_eq] at hx hy; dsimp only at hx hy; rw [hr_val] at hx hy
                by_cases hi0 : i = r.val
                · subst hi0; rw [List.getElem?_set_self (by rw [hlen2]; exact hr2)] at hx; cases hx; simp [nd.NO_ROUTER6] at h1nz
                · rw [List.getElem?_set_ne (Ne.symm hi0)] at hx
                  by_cases hj0 : j = r.val
                  · subst hj0; rw [List.getElem?_set_self (by rw [hlen2]; exact hr2)] at hy; cases hy; simp [nd.NO_ROUTER6] at h2nz
                  · rw [List.getElem?_set_ne (Ne.symm hj0)] at hy
                    exact inv.routers_nodup i j hi hj hij x y hx hy h1nz h2nz
              routers_eq := by
                intro a; rw [hn1_eq]; dsimp only [q1]; rw [hr_val, inv.routers_eq a, hpair]
                rw [hpair] at hrt_get
                have hno0 : nd.NO_ROUTER6.address = 0#u128 := by simp [nd.NO_ROUTER6]
                by_cases hr0 : r.val = 0
                · rw [hr0] at hrt_get ⊢; simp only [List.getElem?_cons_zero, Option.some.injEq] at hrt_get; subst hrt_get
                  simp only [List.set_cons_zero, List.find?_cons, hno0, bne_self_eq_false, Bool.false_and]
                  by_cases ha : a = ip6Of ra.address
                  · subst ha; simp only [↓reduceIte, hnz, bne_iff_ne, ne_eq, not_false_eq_true, decide_true, Bool.and_self]
                    by_cases hb0 : rb.address = 0#u128
                    · simp [hb0]
                    · have hne_ba : ip6Of rb.address ≠ ip6Of ra.address := fun e => (hne_pair hnz hb0) (ip6Of_inj e.symm)
                      simp [hne_ba]
                  · have hne_ra : ip6Of ra.address ≠ a := Ne.symm ha
                    simp [ha, hne_ra]
                · have hr1 : r.val = 1 := by omega
                  rw [hr1] at hrt_get ⊢; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hrt_get; subst hrt_get
                  simp only [List.set_cons_succ, List.set_cons_zero, List.find?_cons, hno0, bne_self_eq_false, Bool.false_and]
                  by_cases ha : a = ip6Of rb.address
                  · subst ha; simp only [↓reduceIte]
                    by_cases ha0 : ra.address = 0#u128
                    · simp [ha0]
                    · have hne_ab : ip6Of ra.address ≠ ip6Of rb.address := fun e => (hne_pair ha0 hnz) (ip6Of_inj e)
                      simp [hne_ab]
                  · have hne_rb : ip6Of rb.address ≠ a := Ne.symm ha
                    by_cases ha0 : ra.address = 0#u128
                    · simp [ha, hne_rb, ha0]
                    · by_cases ha_eq : ip6Of ra.address = a
                      · simp [ha, hne_rb, ha0, ha_eq]
                      · simp [ha, hne_rb, ha0, ha_eq]
              routers_fields := by
                intro x hx hxz; rw [hn1_eq] at hx; dsimp only at hx; rw [hr_val] at hx
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
                by_cases hjr : j = r.val
                · subst hjr; rw [List.getElem_set_self] at hxz; simp [nd.NO_ROUTER6] at hxz
                · rw [List.getElem_set_ne (Ne.symm hjr)] at hxz ⊢
                  exact inv.routers_fields _ (List.getElem_mem (by simpa using hj)) hxz
              dests_nodup := by
                intro i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
                rw [hn1_eq] at hd1 hd2; dsimp only at hd1 hd2; rw [hdrop_dval, List.getElem?_map] at hd1 hd2
                cases h1s : s.nd.dests.val[i]? with
                | none => rw [h1s] at hd1; simp at hd1
                | some x1 =>
                  rw [h1s] at hd1; simp only [Option.map_some, Option.some.injEq] at hd1
                  split_ifs at hd1 with hx1
                  · subst hd1; simp [nd.NO_DEST6] at h1nz
                  · subst hd1
                    cases h2s : s.nd.dests.val[j]? with
                    | none => rw [h2s] at hd2; simp at hd2
                    | some x2 =>
                      rw [h2s] at hd2; simp only [Option.map_some, Option.some.injEq] at hd2
                      split_ifs at hd2 with hx2
                      · subst hd2; simp [nd.NO_DEST6] at h2nz
                      · subst hd2; exact inv.dests_nodup i j hi hj hij x1 x2 h1s h2s h1nz h2nz
              dests_nonmcast := by
                intro d hd hdz; rw [hn1_eq] at hd; dsimp only at hd; rw [hdrop_dval] at hd
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
                split_ifs at hdz ⊢ with hxh
                · simp [nd.NO_DEST6] at hdz
                · exact inv.dests_nonmcast x hx hdz
              dest_next_lt := by rw [hn1_eq]; exact inv.dest_next_lt
              dests_eq := by
                intro a; rw [hn1_eq]; dsimp only [q1]; rw [hdrop_dval]
                have hfd := dests_find?_drop_router s.nd.dests.val rt.address hnz
                  (fun i j hi hj hij x y hx hy h1 h2 => inv.dests_nodup i j (by rw [s.nd.dests.property] at hi; exact hi) (by rw [s.nd.dests.property] at hj; exact hj) hij x y hx hy h1 h2) a
                rw [hfd]
                have hdeq : (fun x => (s.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = x))).map (fun d => ip6Of d.hop)) = q.nd.dest := by
                  funext x; exact (inv.dests_eq x).symm
                rw [hdeq]
              vars_eq := by rw [hn1_eq]; exact inv.vars_eq
              mtu_bounds := by rw [hn1_eq]; exact inv.mtu_bounds
              retrans_bounds := by rw [hn1_eq]; exact inv.retrans_bounds
              reachable_bounds := by rw [hn1_eq]; exact inv.reachable_bounds
              enabled_eq := by rw [hn1_eq]; exact inv.enabled_eq
              enabled_inv := by rw [hn1_eq]; exact inv.enabled_inv
              rs_len := by rw [hn1_eq]; exact inv.rs_len
              rs_last := by rw [hn1_eq]; exact inv.rs_last
              rs_solicit_at := by rw [hn1_eq]; exact inv.rs_solicit_at
              due_bound := by
                obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
                refine ⟨by rw [hn1_eq]; exact d1, by rw [hn1_eq]; exact d2, by rw [hn1_eq]; exact d3, ?_⟩
                intro x hx hxz; rw [hn1_eq] at hx; dsimp only at hx; rw [hr_val] at hx
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
                by_cases hjr : j = r.val
                · subst hjr; rw [List.getElem_set_self] at hxz; simp [nd.NO_ROUTER6] at hxz
                · rw [List.getElem_set_ne (Ne.symm hjr)] at hxz ⊢
                  exact d4 _ (List.getElem_mem (by simpa using hj)) hxz }
      · have hcond_f : ¬ (((rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ s.now.val)) = true) := by
          intro h; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h; exact hexp h
        refine ⟨s.nd, [], q, ?_, .nil rfl, by simp, rfl, ?_, fun _ _ _ => rfl, inv⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond_f)]
        · intro rt' hget' hnz'; rw [hrt_get, Option.some.injEq] at hget'; subst hget'
          by_contra hle; exact hexp ⟨hnz', by omega⟩
    obtain ⟨n1, es1, q1, hn1_exec, hruns1, hsil1, hn1_eq, hn1_live_r, hn1_other, hinv1⟩ := hstep1
    obtain ⟨r1, hr1, hr1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := r) (y := 1#usize) (usize_add1_bound (by omega)))
    have hr1_val : r1.val = r.val + 1 := by simpa using hr1v
    obtain ⟨n', es2, q', hloop2, hruns2, hsil2, hn'_eq, hlive2, hpre2, hinv'⟩ :=
      ih hinv1 r1 (by omega) (by omega)
    refine ⟨n', es1 ++ es2, q', ?_, runs_append hruns1 hruns2,
      fun e he => (List.mem_append.mp he).elim (hsil1 e) (hsil2 e),
      by rw [hn'_eq, hn1_eq], ?_, ?_, hinv'⟩
    · rw [discovery.Link.timers_loop2, routers_len_eq, Std.bind_ok, ite_eq_left hlt]
      simp only [mem_routers_ref, array_as_ref_eq, Std.bind_ok, hrt, hel_eq, hn1_exec, uncurry_apply_pair, hr1]
      exact hloop2
    · intro j hj hge rt' hget' hnz'
      by_cases hjr : j = r.val
      · subst hjr; rw [hpre2 r.val (by omega)] at hget'; exact hn1_live_r rt' hget' hnz'
      · exact hlive2 j hj (by omega) rt' hget' hnz'
    · intro j hj; rw [hpre2 j (by omega), hn1_other j (by omega) (by omega)]

private theorem silent_step_owedUp_le {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q') (hsil : SilentAt c t e) :
    q.nd.owedUp.length ≤ q'.nd.owedUp.length := by
  cases e with
  | station e' =>
    obtain ⟨_, _, _, _, hq', _⟩ := hstep; rw [hq']
  | ipv6DisabledDrop _ _ =>
    obtain ⟨_, _, _, _, hq'⟩ := hstep; rw [hq']
  | tick _ =>
    obtain ⟨_, _, _, hq'⟩ := hstep; rw [hq']
  | arpResolutionFailed _ =>
    obtain ⟨_, _, _, _, _, _, _, _, hq'⟩ := hstep; rw [hq']; simp
  | nd _ _ _ _ _ _ _ =>
    have h := hsil.1; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | na _ _ _ _ _ _ _ _ =>
    have h := hsil.2.2.2.1; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | dropUnresolvedNa _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hq'⟩ := hstep; rw [hq']
  | expireUnresolvedAnycastNa _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hq'⟩ := hstep; rw [hq']
  | ns _ _ _ _ _ _ _ _ =>
    have h := hsil.2.2.2.1; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | nsUnsendable _ _ _ =>
    obtain ⟨_, _, _, _, _, _, hq'⟩ := hstep; rw [hq']
  | dadNs _ _ _ _ _ _ _ =>
    have h := hsil.2.2.2.1; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | dadEnd _ _ =>
    obtain ⟨_, _, _, _, n', _, ⟨_, reps, _, hn'⟩, _, hq'⟩ := hstep
    rw [hq']; dsimp only; rw [hn']; simp
  | rs _ _ _ _ _ _ =>
    have h := hsil.2.2.2.1; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | nud _ _ ev =>
    obtain ⟨_, _, _, _, _, hq'⟩ := hstep
    rw [hq']
    cases ev <;> simp only [_root_.Link.Calls.NdState.applyNud] <;>
      split_ifs <;> simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  | resolve _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hq'⟩ := hstep
    rw [hq']; simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  | send6 _ _ _ _ _ =>
    have h := hsil.2.2.2.1; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | collect _ _ =>
    obtain ⟨_, _, _, _, _, _, hq'⟩ := hstep
    rw [hq']; simp [_root_.Link.Calls.NdState.setEntry]
  | collectDest _ =>
    rw [hstep]
  | collectRouter _ _ =>
    obtain ⟨_, _, _, _, hq'⟩ := hstep; rw [hq']
  | routerExpires _ _ =>
    obtain ⟨_, _, _, _, _, _, hq'⟩ := hstep; rw [hq']
  | age _ _ _ =>
    obtain ⟨_, _, _, _, hq'⟩ := hstep; rw [hq']; simp
  | address4 rq =>
    cases rq <;> rw [hstep] <;> split_ifs <;> exact le_refl _
  | request _ _ _ _ =>
    obtain ⟨_, _, _, ⟨_, _, _, hq'⟩ | ⟨_, _, hq'⟩⟩ := hstep
    · rw [hq']
    · rw [hq']; dsimp only; split_ifs <;> simp
  | confirm _ _ =>
    obtain ⟨_, _, _, hcases⟩ := hstep
    rcases hcases with ⟨_, _, hq'⟩ | ⟨_, hq'⟩
    · rw [hq']; simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry,
        _root_.Link.Calls.NdState.setEntry]
    · rw [hq']
  | queryReport _ _ =>
    obtain ⟨_, hq'⟩ := hstep; rw [hq']
  | queryParameters _ =>
    obtain ⟨_, hq'⟩ := hstep; rw [hq']
  | sendRefused _ _ _ =>
    obtain ⟨_, hq'⟩ := hstep; rw [hq']
  | deviceRefusedSend _ _ _ =>
    rw [hstep]
  | deviceRefusedOwn _ _ =>
    have h := hsil.2.2.2.1; dsimp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at h; cases h
  | up _ =>
    have h := hsil.2.2.1; dsimp [_root_.Link.Calls.rfc] at h; cases h
  | bareIpIn _ _ | bareIpOut _ =>
    obtain ⟨_, hq', _⟩ := hstep; rw [hq']

private theorem silent_runs_owedUp_le {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hruns : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hsil : ∀ e ∈ es, SilentAt c t e) :
    q.nd.owedUp.length ≤ q'.nd.owedUp.length := by
  induction hruns with
  | nil h => subst h; exact le_refl _
  | snoc _ hstep ih =>
    have h1 := ih (fun e he => hsil e (List.mem_append_left _ he))
    have h2 := silent_step_owedUp_le hstep (hsil _ (List.mem_append_right _ List.mem_cons_self))
    exact Nat.le_trans h1 h2

private theorem owed_up_len_le_of_silent_runs {c : _root_.Link.Calls.Config} {t : Nat}
    {s s' : ArrayLink} {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (inv : StateInv c s q) (inv' : StateInv c s' q')
    (hruns : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hsil : ∀ e ∈ es, SilentAt c t e) :
    s.owed_up_len.val ≤ s'.owed_up_len.val := by
  have h := silent_runs_owedUp_le hruns hsil
  rw [inv.owed_up_eq, inv'.owed_up_eq] at h
  simpa [ringElems] using h

theorem clean_owedNa_of_not_overdue {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hnm : q.nd.missedDeadline = false) (hno : ¬ q.nd.Overdue c s.now.val) :
    ∃ live, q.nd.owedNa.Perm live ∧
      List.Forall₂ (NdNaRel c q s.address)
        (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live := by
  obtain ⟨dr, lv, hperm, hdrop, hrel⟩ := inv.owed_nd_rel
  have hdr : dr = [] := by
    cases dr with
    | nil => rfl
    | cons x xs =>
      exfalso
      have hx := hdrop x List.mem_cons_self
      rw [hnm] at hx
      rcases hx with h | ⟨ha, hr, ht⟩
      · cases h
      · exact hno ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨x,
          hperm.mem_iff.mpr (List.mem_append_left lv List.mem_cons_self),
          ha, hr, by unfold _root_.Link.Nd.Host.maxAnycastDelayTime; omega⟩)))⟩
  subst hdr; exact ⟨lv, hperm, hrel⟩

/-- Full spec for `discovery.Link.timers` (when `s.due ≤ s.now`):
runs DAD timers, neighbor timers (and `nsUnsendable`), router expirations, RS solicitation
window expiration, and recomputes `due := next_due`, preserving `StateInv` and leaving all
remaining routers strictly live. -/
theorem timers_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (hdue_le : s.due.val ≤ s.now.val) :
    ∃ s' es q',
      discovery.Link.timers Mem s s.now = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      s'.now = s.now ∧
      (∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val) ∧
      (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
       s'.unheld_since = s.unheld_since ∧ s'.keep_ms = s.keep_ms ∧
       s'.arp_due = s.arp_due ∧ s'.nd.own_len = s.nd.own_len ∧
       s.owed_up_len.val ≤ s'.owed_up_len.val ∧
       RsFieldsUnchangedOrCleared s s') ∧
      StateInv c s' q' := by
  obtain ⟨s1, es0, q1, hl0, hruns0, hsil0, hs1_eq, hinv1⟩ :=
    timers_loop0_spec s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  have hs1_due : s1.due = s.due := by rw [hs1_eq]
  obtain ⟨s2, es1, q2, hl1, hruns1, hsil1, hs2_eq, _, hinv2⟩ :=
    timers_loop1_spec 8 hinv1 0#usize (by decide) rfl (by rw [hs1_due, hs1_now]; exact hdue_le)
  have hs2_now : s2.now = s.now := by rw [hs2_eq, hs1_now]
  obtain ⟨n3, es2, q3, hl2, hruns2, hsil2, hn3_eq, hlive3, _, hinv3⟩ :=
    timers_loop2_spec 2 hinv2 0#usize (by decide) rfl
  have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
    have hsp := U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
      (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega)
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec hsp
    have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
    rwa [this] at hr
  have hel_rs : elapsed s.now n3.enabled_at 1001#u64 = ok (decide (n3.enabled_at.val + 1001 ≤ s.now.val)) := by
    simpa using elapsed_spec s.now n3.enabled_at 1001#u64
  let sol3 : U64 :=
    if ((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)
    then core.num.U64.MAX else n3.solicit_at
  let s4_pre : ArrayLink := { s2 with nd := { n3 with solicit_at := sol3 } }
  obtain ⟨d4, hd4, hd4_bound, _⟩ := next_due_spec s4_pre (by change n3.own_len.val ≤ 4; exact hinv3.own_len_le)
  let s' : ArrayLink := { s4_pre with due := d4 }
  have ht_exec : discovery.Link.timers Mem s s.now = ok s' := by
    unfold discovery.Link.timers
    rw [hl0, Std.bind_ok]; simp only [uncurry_apply_pair]
    change (do
      let p ← discovery.Link.timers_loop1 Mem s1 s.now 0#usize
      let n1 ← discovery.Link.timers_loop2 Mem p.2.2.2.2.2.2.2.1 s.now 0#usize
      let i32 ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
      let b ← elapsed s.now n1.enabled_at i32
      let i33 ← if ((n1.solicit_at ≤ s.now) && (n1.solicitations = 0#u8)) && b then ok core.num.U64.MAX else ok n1.solicit_at
      let i34 ← discovery.Link.next_due Mem {
        medium := p.1, address := p.2.1, addresses := p.2.2.1, addresses_len := p.2.2.2.1,
          ipv4_broadcasts := p.2.2.2.2.1, neighbours := p.2.2.2.2.2.1, keep_ms := p.2.2.2.2.2.2.1,
          nd := { n1 with solicit_at := i33 }, owed := p.2.2.2.2.2.2.2.2.1,
          owed_start := p.2.2.2.2.2.2.2.2.2.1, owed_len := p.2.2.2.2.2.2.2.2.2.2.1,
          owed_up := p.2.2.2.2.2.2.2.2.2.2.2.1, owed_up_start := p.2.2.2.2.2.2.2.2.2.2.2.2.1,
          owed_up_len := p.2.2.2.2.2.2.2.2.2.2.2.2.2.1, now := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          due := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, unheld_since := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          arp_due := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
      ok {
        medium := p.1, address := p.2.1, addresses := p.2.2.1, addresses_len := p.2.2.2.1,
          ipv4_broadcasts := p.2.2.2.2.1, neighbours := p.2.2.2.2.2.1, keep_ms := p.2.2.2.2.2.2.1,
          nd := { n1 with solicit_at := i33 }, owed := p.2.2.2.2.2.2.2.2.1,
          owed_start := p.2.2.2.2.2.2.2.2.2.1, owed_len := p.2.2.2.2.2.2.2.2.2.2.1,
          owed_up := p.2.2.2.2.2.2.2.2.2.2.2.1, owed_up_start := p.2.2.2.2.2.2.2.2.2.2.2.2.1,
          owed_up_len := p.2.2.2.2.2.2.2.2.2.2.2.2.2.1, now := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, due := i34,
          unheld_since := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          arp_due := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }) = ok s'
    rw [← hs1_now, hl1, Std.bind_ok]; dsimp only
    rw [hs1_now, ← hs2_now, hl2, Std.bind_ok, hs2_now, h1001, Std.bind_ok, hel_rs, Std.bind_ok]
    have hsol_bind : (if ((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)
        then ok core.num.U64.MAX else ok n3.solicit_at) = ok sol3 := by
      dsimp only [sol3]; split_ifs <;> rfl
    rw [hsol_bind, Std.bind_ok, ← hs2_now]
    change (do let i34 ← discovery.Link.next_due Mem s4_pre; ok { s4_pre with due := i34 }) = ok s'
    rw [hd4, Std.bind_ok]
  have hs'_live : ∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val := by
    intro r hr hnz; change r ∈ n3.routers.val at hr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have hj2 : j < 2 := by rw [n3.routers.property] at hj; exact hj
    exact hs2_now ▸ hlive3 j hj2 (Nat.zero_le _) _ (List.getElem?_eq_getElem hj) hnz
  have hruns_all := runs_append hruns0 (runs_append hruns1 hruns2)
  have hsil_all : ∀ e ∈ es0 ++ (es1 ++ es2), SilentAt c s.now.val e :=
    fun e he => (List.mem_append.mp he).elim (hsil0 e)
      (fun h => (List.mem_append.mp h).elim (fun h1 => hs1_now ▸ hsil1 e h1) (fun h2 => hs2_now ▸ hsil2 e h2))
  have hinv' : StateInv c s' q3 :=
    { hinv3 with
      cache_fields := by
        intro nb hnb hnbz
        have hdl : cacheDeadline s'.nd nb = cacheDeadline n3 nb := rfl
        rw [hdl]; exact hinv3.cache_fields nb hnb hnbz
      rs_solicit_at := by
        intro hne; dsimp only [s', s4_pre, sol3] at hne
        split_ifs at hne with hcond
        · exact absurd rfl hne
        · exact hinv3.rs_solicit_at hne
      due_bound := hd4_bound }
  refine ⟨s', es0 ++ (es1 ++ es2), q3, ht_exec, hruns_all, hsil_all, hs2_now, hs'_live,
    ⟨by dsimp only [s', s4_pre]; rw [hs2_eq, hs1_eq],
     by dsimp only [s', s4_pre]; rw [hs2_eq, hs1_eq],
     by dsimp only [s', s4_pre]; rw [hs2_eq, hs1_eq],
     by dsimp only [s', s4_pre]; rw [hs2_eq, hs1_eq],
     by dsimp only [s', s4_pre]; rw [hs2_eq, hs1_eq],
     by dsimp only [s', s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq],
     owed_up_len_le_of_silent_runs inv hinv' hruns_all hsil_all,
     ⟨by dsimp only [s', s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq],
      by dsimp only [s', s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq],
      by dsimp only [s', s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq],
      by dsimp only [s', s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq],
      by dsimp only [s', s4_pre, sol3]; split_ifs
         · exact Or.inr rfl
         · exact Or.inl (by rw [hn3_eq, hs2_eq, hs1_eq])⟩⟩,
    hinv'⟩

/-! ## Part 4B: `resolve6_now`, `resolve6`, `pull_owed`, `pull`, and `prune_owed` -/

/-- Shared helper for the cache-miss insertion path of `discovery.Link.resolve6_now`. -/
private theorem resolve6_insert_helper {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (address : U128)
    (haddr_nz : address ≠ 0#u128) (haddr_ne1 : address ≠ 1#u128)
    (haddr_nm : address.val / 2 ^ 120 ≠ 0xff)
    (hno_cache_s : ∀ nb ∈ s.nd.cache.val, nb.address ≠ address)
    (hact : activeCount s.nd.cache.val + 1 < 8) :
    ∃ s' es q',
      (do
        let i4 ← nd.Nd.victim Mem s.nd
        if i4 = 8#usize then ok s
        else do
          let b1 ← nd.Nd.is_router Mem s.nd address
          let router ← if b1 then ok nd.IsRouter.Yes else ok nd.IsRouter.No
          let (after1, actions) ← nd.nud_step none (nd.Event.Send router)
          discovery.Link.apply6 Mem s s.now address after1 actions discovery.Confirmed.No) = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      s'.now = s.now ∧
      s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
      s'.nd.retrans_ms = s.nd.retrans_ms ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      (∀ nb' ∈ s'.nd.cache.val, nb'.address ≠ 0#u128 → nb'.address ≠ address → nb' ∈ s.nd.cache.val) ∧
      (∀ nb' ∈ s'.nd.cache.val, nb'.address = address →
        nb'.entry.reach = .Incomplete ∧ nb'.since = s.now ∧
        ((∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧ o.state = .Assigned) →
          nb'.want_ns = .Multicast)) ∧
      (∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 →
        ∃ r0 ∈ s.nd.routers.val, r0.address ≠ 0#u128 ∧ r0.since.val + r0.lifetime_ms.val = r.since.val + r.lifetime_ms.val) ∧
      (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
       s'.unheld_since = s.unheld_since ∧ s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
       s'.due.val ≤ s.due.val ∧ s'.due.val < U64.max ∧
       RsFieldsUnchangedOrCleared s s' ∧
       s' = { s with nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld }, due := s'.due } ∧
       ((∃ a, q.nd.assigned a = true) → ∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨ e = .resolve s.now.val (ip6Of address))) ∧
      StateInv c s' q' := by
  obtain ⟨v, hv_exec, hv_le, hv_spec, hv_full⟩ := victim_spec s.nd
  let b1 : Bool := (q.nd.routers (ip6Of address)).isSome
  have hb1_exec : nd.Nd.is_router Mem s.nd address = ok b1 := is_router_iff inv address
  let router : nd.IsRouter := if b1 then .Yes else .No
  let after1 : Option nd.Entry := some { reach := .Incomplete, link := nd.NO_NEIGHBOUR6.entry.link, router := router }
  let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Multicast }
  have hnud : nd.nud_step none (nd.Event.Send router) = ok (after1, acts) := by
    dsimp only [after1, acts]
    unfold nd.nud_step nd.soliciting
    simp [nd.NO_NEIGHBOUR6, nd.NO_ACTIONS, Std.bind_ok]
  have hnone : q.nd.cache (ip6Of address) = none := cache_none_of_absent inv address hno_cache_s
  by_cases hv_lt : v.val < 8
  swap
  · -- Every place is taken by an active or failed row: the call keeps `s`.
    have hv8 : v = 8#usize := UScalar.eq_of_val_eq (by have := hv_le; simp; omega)
    have hdue : s.due.val < U64.max := by
      by_contra hge
      have hall : ∀ nb ∈ s.nd.cache.val, (nb.address != 0#u128 && !nb.failed && match nb.entry.reach with
          | .Incomplete | .Delay | .Probe => true | _ => false) = true := by
        intro nb hnb
        obtain ⟨hnz, hno⟩ := hv_full (by omega) nb hnb
        cases hfl : nb.failed
        · have hcf := inv.cache_fields nb hnb hnz
          cases hrc : nb.entry.reach <;> simp only [hnz, hfl, hrc, bne_iff_ne, ne_eq, not_false_eq_true,
            Bool.not_false, Bool.true_and, Bool.and_true, decide_true]
          all_goals first
            | rfl
            | (exfalso; apply hno; refine ⟨by simp [hrc], ?_⟩
               by_contra hw
               rcases (hcf.2.2.2.2.2.2.1 hw).2 with h | h <;> rw [hrc] at h <;> cases h)
        · have hdl := (inv.cache_failed nb hnb hnz hfl).2.2
          have hdb := (inv.due_bound.2.2.1 nb hnb hnz).1
          have := u64_max_nat
          omega
      have hcount : activeCount s.nd.cache.val = 8 := by
        have h8 : activeCount s.nd.cache.val = s.nd.cache.val.length := by
          unfold activeCount; exact List.countP_eq_length.mpr hall
        rw [h8, cache_len_8]
      omega
    refine ⟨s, [], q, by rw [hv_exec, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hv8)], .nil rfl, by simp, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, fun nb hnb _ _ => hnb, fun nb hnb ha => absurd ha (hno_cache_s nb hnb),
      fun r hr hnz => ⟨r, hr, hnz, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, le_refl _, hdue, rsFieldsUnchangedOrCleared_refl s, rfl,
        fun _ e he => by cases he⟩, inv⟩
  have hv_ne8 : v ≠ 8#usize := fun h => by rw [h] at hv_lt; exact absurd hv_lt (by decide)
  obtain ⟨nbv, hnbv, hkind⟩ := hv_spec hv_lt
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hstep_res : _root_.Link.Calls.Step c q (.resolve s.now.val (ip6Of address))
      (apply6QBase s q address after1 acts discovery.Confirmed.No m) := by
    refine ⟨by rw [inv.clock_eq], inv.bareIp_false, inv.ipv6_enabled, hnone, ?_,
      Bool.eq_false_iff.mpr (fun h => haddr_nz ((isUnspecified_ip6Of_iff address).mp h)),
      Bool.eq_false_iff.mpr (fun h => haddr_ne1 ((isLoopback_ip6Of_iff address).mp h)),
      isMulticast_ip6Of_false address haddr_nm, m, hm, ?_⟩
    · intro cooling
      obtain ⟨row, member, same, _, _⟩ := (inv.nd_coolingDown_iff address haddr_nz).mp cooling
      exact hno_cache_s row member same
    dsimp only [apply6QBase, readConfirmed]
    rw [state_at_self q s.now.val inv.clock_eq]
    have hnud_r : _root_.Link.Nd.Host.nudStep none (.send (q.nd.routers (ip6Of address)).isSome) =
        (after1.map readEntry, readActions acts) := by
      dsimp only [after1, acts, router]
      change _root_.Link.Nd.Host.nudStep none (.send b1) = _
      cases b1 <;> simp [readEntry, readReach, readActions, nd.NO_ACTIONS, _root_.Link.Nd.Host.nudStep]
    rw [hnud_r]; simp only [Bool.false_and]
    have hcap_none : (if acts.queued = .Unreachable then some 16 else none) = none := by
      simp [acts, nd.NO_ACTIONS]
    rw [hcap_none]
    have hsince_eq : (fun x => if x = ip6Of address ∧ acts.solicit ≠ .Nothing then s.now.val
        else ((q.nd.setEntry s.now.val (ip6Of address) (after1.map readEntry) false).act (ip6Of address) (readActions acts)).since x) =
        ((q.nd.setEntry s.now.val (ip6Of address) (after1.map readEntry) false).act (ip6Of address) (readActions acts)).since := by
      funext x; split_ifs with hx
      · rw [hx.1]; simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hnone, after1]
      · rfl
    simp only [hsince_eq, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨s', es, q', happly, hs'_eq, hpost, hruns, hsil, hinv'⟩ :=
    apply6_spec inv address after1 acts discovery.Confirmed.No m hm
      haddr_nz haddr_nm
      (fun _ _ _ => haddr_ne1)
      ⟨fun _ => ⟨_, rfl, rfl⟩, by simp [acts]⟩
      (fun _ _ _ _ => by simp [acts])
      (by simp [acts, nd.NO_ACTIONS])
      (fun _ _ _ _ => hact)
      (fun _ nb hnb hna _ => absurd hna (hno_cache_s nb hnb))
      (fun _ _ _ => ⟨nbv, List.mem_of_getElem? hnbv, hkind⟩) false
      (fun _ row member same => (hno_cache_s row member same).elim)
  have hexec : (do
      let i4 ← nd.Nd.victim Mem s.nd
      if i4 = 8#usize then ok s
      else do
        let b1_ ← nd.Nd.is_router Mem s.nd address
        let router_ ← if b1_ then ok nd.IsRouter.Yes else ok nd.IsRouter.No
        let (after1_, actions_) ← nd.nud_step none (nd.Event.Send router_)
        discovery.Link.apply6 Mem s s.now address after1_ actions_ discovery.Confirmed.No) = ok s' := by
    rw [hv_exec, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hv_ne8), hb1_exec, Std.bind_ok]
    have hr_bind : (if b1 then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok router := by
      dsimp only [router]; cases b1 <;> rfl
    rw [hr_bind, Std.bind_ok, hnud, Std.bind_ok]; exact happly
  have howed := hpost.2.1 (by simp [acts, nd.NO_ACTIONS]) (fun en ha => by simp [after1] at ha; subst ha; rfl)
  have hdue_lt_max : s'.due.val < U64.max := by
    obtain ⟨nb', hnb'_mem, hnb'_addr⟩ := hpost.2.2.2.2.2.1 _ rfl
    have hnb'_nz : nb'.address ≠ 0#u128 := hnb'_addr ▸ haddr_nz
    obtain ⟨_, ha1, hnb'_en, _, _⟩ := hpost.2.2.2.1 nb' hnb'_mem hnb'_addr
    simp only [after1, Option.some.injEq] at ha1; subst ha1
    have hnb'_cf := hinv'.cache_fields nb' hnb'_mem hnb'_nz
    have hdb := hinv'.due_bound.2.2.1 nb' hnb'_mem hnb'_nz
    by_cases hfl' : nb'.failed = true
    · have := (hinv'.cache_failed nb' hnb'_mem hnb'_nz hfl').2.2
      have := hdb.1; have := u64_max_nat; omega
    have hlive' : nb'.failed = false := by simpa using hfl'
    cases hwn : nb'.want_ns with
    | Nothing =>
      have hdl := hnb'_cf.2.2.2.2.2.2.2.2.1 hlive'
      unfold cacheDeadline at hdl
      rw [hnb'_en, hwn] at hdl; dsimp only at hdl
      have hact_le : activeAt (nb'.since.val + s'.nd.retrans_ms.val) ≤ U64.max - 1 := Nat.min_le_right _ _
      have := hdb.1; have := u64_max_nat; omega
    | Multicast | Unicast =>
      have hdb2 := hdb.2 (by simp [hwn])
      have hact_le : activeAt (whenReady nb'.ns_spaced_from s'.nd.retrans_ms.val) ≤ U64.max - 1 :=
        Nat.min_le_right _ _
      have := u64_max_nat; omega
  have hno_mut := hpost.2.2.2.2.2.2.2.1 (by simp [acts, nd.NO_ACTIONS]) (by simp [acts, nd.NO_ACTIONS])
  have hs'_struct : s' = { s with nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld }, due := s'.due } := by
    conv_lhs => rw [hs'_eq]
    rw [howed.1, howed.2.1, howed.2.2, hno_mut.1, hno_mut.2.1, hno_mut.2.2.1, hno_mut.2.2.2.1, hno_mut.2.2.2.2]
  refine ⟨s', .resolve s.now.val (ip6Of address) :: es, q', hexec,
    runs_append (runs_single_step hstep_res) hruns,
    fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩) (fun h => (hsil e h).1),
    by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq],
    howed.1, howed.2.1, howed.2.2, hpost.2.2.1, ?_, hpost.2.2.2.2.1,
    ⟨by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq],
      hpost.1, hdue_lt_max,
      ⟨by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], Or.inl (by rw [hs'_eq])⟩,
      hs'_struct,
      fun hass e he => (List.mem_cons.mp he).elim (fun h => Or.inr h) fun h =>
        (hsil e h).2.elim Or.inl (fun ⟨_, hna⟩ => absurd hass hna)⟩, hinv'⟩
  intro nb' hnb' hna
  obtain ⟨en, ha1, hen, hcases, hwant⟩ := hpost.2.2.2.1 nb' hnb' hna
  simp only [after1, Option.some.injEq] at ha1; subst ha1
  have hsn : nb'.since = s.now := by
    rcases hcases with ⟨nb, hnb_s, hnb_a, _⟩ | hsn
    · exact absurd hnb_a (hno_cache_s nb hnb_s)
    · exact hsn
  exact ⟨by rw [hen], hsn, fun hass => hwant hass (by simp [acts])⟩

private theorem activeCount_zero_of_due_max {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hdue : s.due = core.num.U64.MAX) :
    activeCount s.nd.cache.val = 0 := by
  by_contra hne
  have hpos : 0 < activeCount s.nd.cache.val := Nat.pos_of_ne_zero hne
  obtain ⟨nb, hnb_mem, hnb_p⟩ := List.countP_pos_iff.mp hpos
  simp only [Bool.and_eq_true, bne_iff_ne] at hnb_p
  obtain ⟨⟨hnb_nz, hnb_live⟩, hnb_act⟩ := hnb_p
  have hnb_live' : nb.failed = false := by simpa using hnb_live
  have hcf := inv.cache_fields nb hnb_mem hnb_nz
  have hdb := inv.due_bound.2.2.1 nb hnb_mem hnb_nz
  have hdue_v : s.due.val = U64.max := by rw [hdue]; exact u64_max_val
  cases hwn : nb.want_ns with
  | Nothing =>
    have hdl := hcf.2.2.2.2.2.2.2.2.1 hnb_live'
    unfold cacheDeadline at hdl
    rw [hwn] at hdl
    cases hrc : nb.entry.reach with
    | Incomplete =>
      rw [hrc] at hdl; dsimp only at hdl
      have : activeAt (nb.since.val + s.nd.retrans_ms.val) ≤ U64.max - 1 := Nat.min_le_right _ _
      have := hdb.1; have := u64_max_nat; omega
    | Probe =>
      rw [hrc] at hdl; dsimp only at hdl
      have : activeAt (nb.since.val + s.nd.retrans_ms.val) ≤ U64.max - 1 := Nat.min_le_right _ _
      have := hdb.1; have := u64_max_nat; omega
    | Delay =>
      rw [hrc] at hdl; dsimp only at hdl
      have : activeAt (nb.since.val + 5000) ≤ U64.max - 1 := Nat.min_le_right _ _
      have := hdb.1; have := u64_max_nat; omega
    | Reachable | Stale => rw [hrc] at hnb_act; cases hnb_act
  | Multicast | Unicast =>
    have hdb2 := hdb.2 (by simp [hwn])
    have : activeAt (whenReady nb.ns_spaced_from s.nd.retrans_ms.val) ≤ U64.max - 1 :=
      Nat.min_le_right _ _
    have := u64_max_nat; omega

/-- Full spec for `discovery.Link.resolve6_now`: resolves `address` at `s.now` without re-entering
`timers` (so `s.owed`, `s.owed_start`, `s.owed_len` are untouched), optionally collecting a stale
entry and starting resolution (`.collect` + `.resolve` + `apply6`), or starting resolution on a
cache miss when an assigned address and active slot exist. -/
theorem resolve6_now_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) :
    ∃ s' es q',
      discovery.Link.resolve6_now Mem s s.now address = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      s'.now = s.now ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      (q.nd.cache (ip6Of address) = none → (q'.nd.cache (ip6Of address)).all (·.reach == .incomplete) = true) ∧
      (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
       s'.unheld_since = s.unheld_since ∧ s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
       s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
       RsFieldsUnchangedOrCleared s s' ∧
       s'.due.val ≤ s.due.val ∧
        (s'.due = core.num.U64.MAX →
          s' = s ∧
          (address ≠ 0#u128 → address ≠ 1#u128 → address.val / 2 ^ 120 ≠ 0xff →
            (∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned) →
            ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = address)) ∧
        s' = { s with nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld }, due := s'.due } ∧
        ((∃ a, q.nd.assigned a = true) → ∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨ e = .resolve s.now.val (ip6Of address))) ∧
      StateInv c s' q' := by
  have hmcast := (is_multicast_spec address).1
  by_cases hskip : address = 0#u128 ∨ address = 1#u128 ∨ address.val / 2 ^ 120 = 0xff
  · have hcond : (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff))) = true := by
      rcases hskip with h | h | h
      · simp only [h, decide_true, Bool.true_or]
      · simp only [h, decide_true, Bool.or_true, Bool.true_or]
      · have hd : decide (address.val / 2 ^ 120 = 0xff) = true := decide_eq_true h
        simp only [hd, Bool.or_true]
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, rfl, rfl, rfl, fun h => by rw [h]; rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _, fun _ => ⟨rfl, fun h0 h1 hm _ => by
        rcases hskip with h | h | h
        · exact absurd h h0
        · exact absurd h h1
        · exact absurd h hm⟩, rfl, by simp⟩,
      inv⟩
    unfold discovery.Link.resolve6_now; rw [hmcast, Std.bind_ok]; simp only [hcond, ↓reduceIte]
  · push Not at hskip
    obtain ⟨haddr_nz, haddr_ne1, haddr_nm⟩ := hskip
    have hcond_f : (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff))) = false := by
      have hd0 : decide (address = 0#u128) = false := decide_eq_false haddr_nz
      have hd1 : decide (address = 1#u128) = false := decide_eq_false haddr_ne1
      have hdm : decide (address.val / 2 ^ 120 = 0xff) = false := decide_eq_false haddr_nm
      simp only [hd0, hd1, hdm, Bool.or_self]
    let s1 : ArrayLink := s
    let q1 : _root_.Link.Calls.State := q
    have hinv1 : StateInv c s1 q1 := inv
    have hs1_now : s1.now = s.now := rfl
    obtain ⟨pl, hpl, hpl_le, _, hpl_lt, hpl_ne⟩ := place_spec s1.nd address
    by_cases hpl8 : pl < 8#usize
    · have hpl8_nat : pl.val < 8 := hpl8
      obtain ⟨en0, hen0, hen0v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s1.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
      obtain ⟨_, nb_p, hnb_p_get, hnb_p_addr⟩ := hpl_lt hpl8_nat
      have hen0_eq : en0 = nb_p := by
        have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8_nat : pl.val < s1.nd.cache.val.length)
        rw [hnb_p_get] at h; simp only [Array.val_to_slice] at hen0v; rw [hen0v]; exact Option.some.inj h.symm
      rw [hen0_eq] at hen0
      obtain ⟨ac, hac, hac_v⟩ := active_count_spec s1.nd
      have hac_lt8 : ac.val < 8 := by rw [hac_v.1]; exact hinv1.active_count_lt
      obtain ⟨ac1, hac1, hac1_v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
      have hac1_val : ac1.val = ac.val + 1 := by simpa using hac1_v
      by_cases hcol_cond : nb_p.entry.reach = .Stale ∧ s1.due = core.num.U64.MAX ∧ s1.owed_up_len = 0#usize ∧ ac1 < 8#usize
      · obtain ⟨hrc_st, hdue_max, hup0, hac1_lt8⟩ := hcol_cond
        have hac1_lt8_nat : ac1.val < 8 := hac1_lt8
        have hnb_mem : nb_p ∈ s1.nd.cache.val := List.mem_of_getElem? hnb_p_get
        have hnb_nz : nb_p.address ≠ 0#u128 := hnb_p_addr ▸ haddr_nz
        have hnb_cf := hinv1.cache_fields nb_p hnb_mem hnb_nz
        have hnb_wn : nb_p.want_ns = .Nothing := by
          by_contra hne; have h := (hnb_cf.2.2.2.2.2.2.1 hne).2; rw [hrc_st] at h; rcases h with h | h <;> cases h
        have hnb_el : s1.nd.cache.val[pl.val]'(by rw [cache_len_8]; exact hpl8_nat) = nb_p := by
          have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8_nat : pl.val < s1.nd.cache.val.length)
          rw [hnb_p_get] at h; exact Option.some.inj h.symm
        let s2 : ArrayLink := { s1 with nd := { s1.nd with ns_unheld := whenMax s1.nd.ns_unheld nb_p.ns_spaced_from } }
        have hs2_note : discovery.Link.note_ns_evicted Mem s1 nb_p.ns_spaced_from = ok s2 := note_ns_evicted_spec s1 nb_p.ns_spaced_from
        have hs2_eq : s2 = { s1 with nd := { s1.nd with ns_unheld := whenMax s1.nd.ns_unheld nb_p.ns_spaced_from } } := rfl
        obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
          (Slice.update_spec s2.nd.cache.to_slice pl nd.NO_NEIGHBOUR6 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
        let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s2.nd.cache sl2
        have hc_val : c_arr.val = s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
          have hb : sl2.val = s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
            rw [hsl2v, slice_set_val, Array.val_to_slice]
          exact (arrayMutBack_val s2.nd.cache sl2 (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
        let s_col : ArrayLink := { s2 with nd := { s2.nd with cache := c_arr } }
        have hscol_eq : s_col = { s1 with nd := { s1.nd with cache := c_arr, ns_unheld := whenMax s1.nd.ns_unheld nb_p.ns_spaced_from } } := rfl
        -- Emit silent `Step.collect` for `nb_p`
        obtain ⟨m_c, hm_c⟩ := _root_.Link.Calls.exists_missedAt c q1.nd s1.now.val
        let q_col : _root_.Link.Calls.State :=
          { q1 with nd := { q1.nd.setEntry s1.now.val (ip6Of address) none false with missedDeadline := m_c } }
        have hq1_cache_a : q1.nd.cache (ip6Of address) = some (readEntry nb_p.entry) := by
          rw [hinv1.cache_eq]
          have hcf := cache_find_iff_place s1.nd address pl hpl_le (fun h => absurd h haddr_nz) hpl_lt hpl_ne
          rw [ite_eq_left hpl8_nat, hnb_p_get] at hcf; rw [hcf]
          simp [live_of_not_incomplete hinv1 (List.mem_of_getElem? hnb_p_get) (hnb_p_addr ▸ haddr_nz)
            (by rw [hrc_st]; decide)]
        have hstep_col : _root_.Link.Calls.Step c q1 (.collect s1.now.val (ip6Of address)) q_col := by
          refine ⟨by rw [hinv1.clock_eq], readEntry nb_p.entry, m_c, hq1_cache_a,
            Or.inl (by simp [readEntry, readReach, hrc_st]), hm_c, ?_⟩
          dsimp only [q_col]; rw [state_at_self q1 s1.now.val hinv1.clock_eq]
        have hact_col : activeCount c_arr.val = activeCount s1.nd.cache.val := by
          rw [hc_val]
          have h1 := activeCount_set s1.nd.cache.val pl.val nd.NO_NEIGHBOUR6 (by rw [cache_len_8]; exact hpl8_nat)
          rw [hnb_el] at h1
          have hno : (nd.NO_NEIGHBOUR6.address != 0#u128 && !nd.NO_NEIGHBOUR6.failed && match nd.NO_NEIGHBOUR6.entry.reach with
              | .Incomplete | .Delay | .Probe => true | _ => false) = false := by simp [nd.NO_NEIGHBOUR6]
          have hnb_inact : (nb_p.address != 0#u128 && !nb_p.failed && match nb_p.entry.reach with
              | .Incomplete | .Delay | .Probe => true | _ => false) = false := by simp [hrc_st]
          simp only [hno, hnb_inact, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
          exact h1
        have hcol_cache_eq : ∀ a, q_col.nd.cache a =
            (c_arr.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = a))).bind (fun x => if x.failed then none else some (readEntry x.entry)) := by
          intro a; rw [hc_val]
          rw [cache_find?_set_other s1.nd.cache.val pl.val nd.NO_NEIGHBOUR6 (by rw [cache_len_8]; exact hpl8_nat)
            (fun i j hi hj hij x y hx hy h1 h2 => hinv1.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
            (fun h => by simp [nd.NO_NEIGHBOUR6] at h) a, hnb_el, hnb_p_addr]
          have hno0 : nd.NO_NEIGHBOUR6.address = 0#u128 := by simp [nd.NO_NEIGHBOUR6]
          rw [hno0]; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, haddr_nz, true_and]
          by_cases ha : a = ip6Of address
          · subst ha; simp [q_col, _root_.Link.Calls.NdState.setEntry]
          · simp [q_col, _root_.Link.Calls.NdState.setEntry, ha, hinv1.cache_eq a]
        have hinv_col : StateInv c s_col q_col := by
          have hinv_m := hinv1.with_missedDeadline m_c (fun h => hm_c.mpr (Or.inl h))
          exact
            { hinv_m with
              medium := by rw [hscol_eq]; exact hinv1.medium
              station_hw := by rw [hscol_eq]; exact hinv1.station_hw
              station_mac := by rw [hscol_eq]; exact hinv1.station_mac
              station_timeout := by rw [hscol_eq]; exact hinv1.station_timeout
              station_broadcasts := by rw [hscol_eq]; exact hinv1.station_broadcasts
              nb_arp_unresolved_wanted := by rw [hscol_eq]; exact hinv1.nb_arp_unresolved_wanted
              nb_arp_attempts := by rw [hscol_eq]; exact hinv1.nb_arp_attempts
              nb_arp_waiting := by rw [hscol_eq]; exact hinv1.nb_arp_waiting
              nb_arp_cooldown := by rw [hscol_eq]; exact hinv1.nb_arp_cooldown
              keep_ms_eq := by rw [hscol_eq]; exact hinv1.keep_ms_eq
              transmits_eq := by rw [hscol_eq]; exact hinv1.transmits_eq
              dad_one := by rw [hscol_eq]; exact hinv1.dad_one
              loopback_s := by rw [hscol_eq]; exact hinv1.loopback_s
              clock_eq := by rw [hscol_eq]; exact hinv1.clock_eq
              addrs4_len := by rw [hscol_eq]; exact hinv1.addrs4_len
              addrs4_nodup := by rw [hscol_eq]; exact hinv1.addrs4_nodup
              addrs4_eq := by rw [hscol_eq]; exact hinv1.addrs4_eq
              nb_nodup := by rw [hscol_eq]; exact hinv1.nb_nodup
              nb_resolved_in_table := by rw [hscol_eq]; exact hinv1.nb_resolved_in_table
              table_in_nb := by rw [hscol_eq]; exact hinv1.table_in_nb
              table_pro := by rw [hscol_eq]; exact hinv1.table_pro
              asked_bound := by rw [hscol_eq]; exact hinv1.asked_bound
              nb_asked_le := by rw [hscol_eq]; exact hinv1.nb_asked_le
              unheld_le := by rw [hscol_eq]; exact hinv1.unheld_le
              arp_due_bound := by rw [hscol_eq]; exact hinv1.arp_due_bound
              nb_want_unicast := by rw [hscol_eq]; exact hinv1.nb_want_unicast
              owed_start_lt := by rw [hscol_eq]; exact hinv1.owed_start_lt
              owed_len_le := by rw [hscol_eq]; exact hinv1.owed_len_le
              owed_arp_rel := by rw [hscol_eq]; exact hinv1.owed_arp_rel
              owed_nd_rel := by
                obtain ⟨dr, lv, hp, hd, hl⟩ := hinv1.owed_nd_rel
                refine ⟨dr, lv, hp, fun x hx => Or.inl (missedAt_of_dropped_mem hinv1 hm_c hp hd hx), ?_⟩
                rw [hscol_eq]; dsimp only
                refine hl.imp fun out sol hrel => ?_
                obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrel
                refine ⟨r1, r2, r3, r4, ?_, r6⟩
                cases htl : out.target_link with
                | Known =>
                  rw [htl] at r5
                  dsimp only [q_col, _root_.Link.Calls.NdState.setEntry] at r5 ⊢
                  by_cases hm : _root_.Link.Nd.isMulticast (_root_.Link.Nd.Host.naReply false (macOf s1.address) sol.ip.src sol.ip.dst sol.target
                      (q1.nd.own.any fun o => o.address == sol.target && o.anycast) false true).destination = true
                  · simp only [hm, ↓reduceIte] at r5 ⊢; exact r5
                  · have hmf : _root_.Link.Nd.isMulticast (_root_.Link.Nd.Host.naReply false (macOf s1.address) sol.ip.src sol.ip.dst sol.target
                        (q1.nd.own.any fun o => o.address == sol.target && o.anycast) false true).destination = false :=
                      Bool.eq_false_iff.mpr hm
                    simp only [hmf, Bool.false_eq_true, ↓reduceIte] at r5 ⊢
                    intro en hen hne
                    split_ifs at hen with heq
                    exact r5 en hen hne
                | Resolve =>
                  rw [htl] at r5
                  refine ⟨r5.1, ?_⟩
                  dsimp only [q_col, _root_.Link.Calls.NdState.setEntry]
                  split_ifs with heq
                  · rfl
                  · exact r5.2
              owed_up_start_lt := by rw [hscol_eq]; exact hinv1.owed_up_start_lt
              owed_up_len_le := by rw [hscol_eq]; exact hinv1.owed_up_len_le
              owed_up_eq := by rw [hscol_eq]; exact hinv1.owed_up_eq
              own_len_le := by rw [hscol_eq]; exact hinv1.own_len_le
              own_nonzero := by rw [hscol_eq]; exact hinv1.own_nonzero
              own_nodup := by rw [hscol_eq]; exact hinv1.own_nodup
              own_eq := by rw [hscol_eq]; exact hinv1.own_eq
              dups_mem := by rw [hscol_eq]; exact hinv1.dups_mem
              own_dad_inv := by rw [hscol_eq]; exact hinv1.own_dad_inv
              own_refused_inv := by (try rw [hscol_eq]); exact hinv1.own_refused_inv
              active_count_lt := by rw [hscol_eq]; dsimp only; rw [hact_col]; exact hinv1.active_count_lt
              cache_failed := by
                rw [hscol_eq]; dsimp only; rw [hc_val]
                exact cacheFailed_set _ _ _ hinv1.cache_failed (fun h => (h (by simp [nd.NO_NEIGHBOUR6])).elim)
              nd_cooldown := by
                rw [hscol_eq]
                change NdCooldownInv c_arr.val s1.now.val q_col.nd
                rw [hc_val]
                have live := live_of_not_incomplete hinv1 hnb_mem hnb_nz (by rw [hrc_st]; decide)
                exact hinv1.nd_cooldown.writeWithoutFailure hnb_p_get (by simp [live])
                  (by simp [nd.NO_NEIGHBOUR6]) rfl
              cache_nodup := by
                intro i j hi hj hij x y hx hy h1nz h2nz
                rw [hscol_eq] at hx hy; dsimp only at hx hy; rw [hc_val] at hx hy
                by_cases hi0 : i = pl.val
                · subst hi0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8_nat)] at hx; cases hx; simp [nd.NO_NEIGHBOUR6] at h1nz
                · rw [List.getElem?_set_ne (Ne.symm hi0)] at hx
                  by_cases hj0 : j = pl.val
                  · subst hj0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8_nat)] at hy; cases hy; simp [nd.NO_NEIGHBOUR6] at h2nz
                  · rw [List.getElem?_set_ne (Ne.symm hj0)] at hy
                    exact hinv1.cache_nodup i j hi hj hij x y hx hy h1nz h2nz
              cache_nonmcast := by
                intro nb hnb hnbz; rw [hscol_eq] at hnb; dsimp only at hnb; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hjp : j = pl.val
                · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
                  exact hinv1.cache_nonmcast _ (List.getElem_mem (by simpa using hj)) hnbz
              cache_eq := by intro a; rw [hscol_eq]; exact hcol_cache_eq a
              cache_fields := by
                intro nb hnb hnbz; rw [hscol_eq] at hnb; dsimp only at hnb; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
                by_cases hjp : j = pl.val
                · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
                  have hne_a : (s1.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ address := by
                    rw [← hnb_p_addr]
                    exact hinv1.cache_nodup j pl.val hj8 hpl8_nat hjp _ _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)) hnb_p_get hnbz hnb_nz
                  have hne_ip : ip6Of (s1.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ ip6Of address :=
                    fun e => hne_a (ip6Of_inj e)
                  have hdl : cacheDeadline s_col.nd (s1.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) =
                      cacheDeadline s1.nd (s1.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) := by
                    unfold cacheDeadline; rw [hscol_eq]
                  have hnow_c : s_col.now = s1.now := by rw [hscol_eq]
                  simpa [q_col, _root_.Link.Calls.NdState.setEntry, hne_ip, hdl, hnow_c] using
                    hinv1.cache_fields _ (List.getElem_mem (by rw [cache_len_8]; exact hj8)) hnbz
              owedNs_perm := by
                rw [hscol_eq]; dsimp only; rw [hc_val]
                let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
                  fun x => if x.address == 0#u128 then none else (readSolicit x.want_ns).map (ip6Of x.address, ·)
                have hfm := filterMap_set_perm f s1.nd.cache.val pl.val nd.NO_NEIGHBOUR6 (by rw [cache_len_8]; exact hpl8_nat)
                have hf0 : f (s1.nd.cache.val[pl.val]'(by rw [cache_len_8]; exact hpl8_nat)) = none := by
                  rw [hnb_el]; simp [f, hnb_wn, readSolicit]
                have hf1 : f nd.NO_NEIGHBOUR6 = none := by simp [f, nd.NO_NEIGHBOUR6]
                have heq : (s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6).filterMap f = s1.nd.cache.val.filterMap f := by
                  rw [hfm.1, hfm.2, hf0, hf1]
                have hq_ns : q_col.nd.owedNs = q1.nd.owedNs := by
                  dsimp only [q_col, _root_.Link.Calls.NdState.setEntry]
                  have hfilt : q1.nd.owedNs.filter (fun p => if p.1 = ip6Of address then false else true) = q1.nd.owedNs := by
                    rw [List.filter_eq_self]; intro p hp
                    have hmem := hinv1.owedNs_perm.subset hp
                    obtain ⟨nb0, hnb0_m, hnb0_f⟩ := List.mem_filterMap.mp hmem
                    obtain ⟨j0, hj0, rfl⟩ := List.getElem_of_mem hnb0_m
                    have hj08 : j0 < 8 := by rw [cache_len_8] at hj0; exact hj0
                    by_cases hj0p : j0 = pl.val
                    · subst hj0p; rw [hnb_el] at hnb0_f; simp [hnb_wn, readSolicit] at hnb0_f
                    · by_cases hz0 : ((s1.nd.cache.val[j0]'(by rw [cache_len_8]; exact hj08)).address == 0#u128) = true
                      · simp [hz0] at hnb0_f
                      · simp only [hz0, Bool.false_eq_true, ↓reduceIte] at hnb0_f
                        rw [Option.map_eq_some_iff] at hnb0_f
                        obtain ⟨_, _, hpair⟩ := hnb0_f
                        have hne_a : (s1.nd.cache.val[j0]'(by rw [cache_len_8]; exact hj08)).address ≠ address := by
                          rw [← hnb_p_addr]
                          exact hinv1.cache_nodup j0 pl.val hj08 hpl8_nat hj0p _ _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj08)) hnb_p_get (by simpa using hz0) hnb_nz
                        have hne_ip : ip6Of (s1.nd.cache.val[j0]'(by rw [cache_len_8]; exact hj08)).address ≠ ip6Of address :=
                          fun e => hne_a (ip6Of_inj e)
                        rw [← hpair]; simp [hne_ip]
                  simp only [Option.any_none, Bool.and_false, Bool.or_self]; exact hfilt
                have hop : q1.nd.owedNs.Perm (s1.nd.cache.val.filterMap f) := hinv1.owedNs_perm
                change q_col.nd.owedNs.Perm ((s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6).filterMap f)
                rw [hq_ns, heq]; exact hop
              nsTimes_bound := by
                intro a t ht; rw [hscol_eq]; dsimp only; rw [hc_val]
                rcases hinv1.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
                · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                  by_cases hjp : j = pl.val
                  · subst hjp; rw [hnb_el] at hnl hnba
                    obtain ⟨u', hu', hle'⟩ := whenMax_ge_right s1.nd.ns_unheld nb_p.ns_spaced_from l hnl
                    refine Or.inr ⟨?_, u', hu', by omega⟩
                    rw [← hnba]
                    exact uncached_of_replaced (cache_len_8 _) hnb_p_get hnb_nz hinv1.cache_nodup
                      (fun h => by simp [nd.NO_NEIGHBOUR6] at h)
                  · left; refine ⟨s1.nd.cache.val[j]'hj, ?_, hnbz, hnba, l, hnl, htl⟩
                    have hms : (s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6)[j]'(by rw [List.length_set]; exact hj) = s1.nd.cache.val[j]'hj :=
                      List.getElem_set_ne (Ne.symm hjp) _
                    exact hms ▸ List.getElem_mem (by rw [List.length_set]; exact hj)
                · obtain ⟨u', hu', hle'⟩ := whenMax_ge_left s1.nd.ns_unheld nb_p.ns_spaced_from u hu
                  exact Or.inr ⟨uncached_set hnc (fun h => by simp [nd.NO_NEIGHBOUR6] at h), u', hu', by omega⟩
              ns_unheld_le := by
                intro u hu; rw [hscol_eq] at hu ⊢; dsimp only at hu ⊢
                exact whenMax_le_bound s1.nd.ns_unheld nb_p.ns_spaced_from s1.now.val hinv1.ns_unheld_le
                  hnb_cf.2.2.2.2.2.2.2.2.2 u hu
              cache_spaced_le_since := by
                intro nb hnb hnbz l hl; rw [hscol_eq] at hnb; dsimp only at hnb; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hjp : j = pl.val
                · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hl ⊢
                  exact hinv1.cache_spaced_le_since _ (List.getElem_mem (by simpa using hj)) hnbz l hl
              retransChangedAt_le := by rw [hscol_eq]; exact hinv1.retransChangedAt_le
              routers_nodup := by rw [hscol_eq]; exact hinv1.routers_nodup
              routers_eq := by rw [hscol_eq]; exact hinv1.routers_eq
              routers_fields := by rw [hscol_eq]; exact hinv1.routers_fields
              dests_nodup := by rw [hscol_eq]; exact hinv1.dests_nodup
              dests_nonmcast := by rw [hscol_eq]; exact hinv1.dests_nonmcast
              dest_next_lt := by rw [hscol_eq]; exact hinv1.dest_next_lt
              dests_eq := by rw [hscol_eq]; exact hinv1.dests_eq
              vars_eq := by rw [hscol_eq]; exact hinv1.vars_eq
              mtu_bounds := by rw [hscol_eq]; exact hinv1.mtu_bounds
              retrans_bounds := by rw [hscol_eq]; exact hinv1.retrans_bounds
              reachable_bounds := by rw [hscol_eq]; exact hinv1.reachable_bounds
              enabled_eq := by rw [hscol_eq]; exact hinv1.enabled_eq
              enabled_inv := by rw [hscol_eq]; exact hinv1.enabled_inv
              rs_len := by rw [hscol_eq]; exact hinv1.rs_len
              rs_last := by rw [hscol_eq]; exact hinv1.rs_last
              rs_solicit_at := by rw [hscol_eq]; exact hinv1.rs_solicit_at
              due_bound := by
                obtain ⟨d1, d2, d3, d4⟩ := hinv1.due_bound
                refine ⟨by rw [hscol_eq]; exact d1, by rw [hscol_eq]; exact d2, ?_, by rw [hscol_eq]; exact d4⟩
                intro nb hnb hnbz; rw [hscol_eq] at hnb ⊢; dsimp only at hnb ⊢; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hjp : j = pl.val
                · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
                  obtain ⟨da, db⟩ := d3 _ (List.getElem_mem (by simpa using hj)) hnbz
                  exact ⟨da, db⟩ }
        have hq_col_none : q_col.nd.cache (ip6Of address) = none := by
          simp [q_col, _root_.Link.Calls.NdState.setEntry]
        have hact_col_lt : activeCount s_col.nd.cache.val + 1 < 8 := by
          rw [hscol_eq]; dsimp only; rw [hact_col]; omega
        have hno_col : ∀ nb ∈ s_col.nd.cache.val, nb.address ≠ address := by
          intro nb hnb ha
          rw [hscol_eq] at hnb; dsimp only at hnb; rw [hc_val] at hnb
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
          by_cases hjp : j = pl.val
          · subst hjp; rw [List.getElem_set_self] at ha
            exact haddr_nz (by rw [← ha]; simp [nd.NO_NEIGHBOUR6])
          · rw [List.getElem_set_ne (Ne.symm hjp)] at ha
            exact hinv1.cache_nodup j pl.val hj8 hpl8_nat hjp _ nb_p
              (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)) hnb_p_get
              (by rw [ha]; exact haddr_nz) hnb_nz (ha.trans hnb_p_addr.symm)
        obtain ⟨s', es_ins, q', hins_exec, hruns_ins, hsil_ins, hs'_now, hs'_own, hs'_own_len, _, hs'_ow, hs'_ost, hs'_olen, _, _, _, hfields_ins, hinv'⟩ :=
          resolve6_insert_helper hinv_col address haddr_nz haddr_ne1 haddr_nm hno_col hact_col_lt
        have hscol_now : s_col.now = s.now := by rw [hscol_eq]
        have hscol_ow : s_col.owed = s.owed ∧ s_col.owed_start = s.owed_start ∧ s_col.owed_len = s.owed_len := by
          rw [hscol_eq]; exact ⟨rfl, rfl, rfl⟩
        have hscol_f : s_col.addresses_len = s.addresses_len ∧ s_col.neighbours = s.neighbours ∧
            s_col.unheld_since = s.unheld_since ∧ s_col.keep_ms = s.keep_ms ∧ s_col.arp_due = s.arp_due ∧
            s_col.nd.own = s.nd.own ∧ s_col.nd.own_len = s.nd.own_len ∧ s_col.due = s.due := by
          rw [hscol_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨ac_c, hac_c, hac_c_v⟩ := active_count_spec s_col.nd
        have hac_c_eq : ac_c = ac := UScalar.eq_of_val_eq (by rw [hac_c_v.1, hac_v.1, hscol_eq]; dsimp only; exact hact_col)
        rw [hac_c_eq] at hac_c
        have hnot_ge : ¬ (ac1 ≥ 8#usize) := fun h => by have : ac1.val ≥ 8 := h; omega
        have hscol_rs : RsFieldsUnchangedOrCleared s s_col := by
          rw [hscol_eq]; exact rsFieldsUnchangedOrCleared_refl s
        refine ⟨s', .collect s1.now.val (ip6Of address) :: es_ins, q', ?_,
          runs_append (runs_single_step hstep_col) hruns_ins,
          fun e he => (List.mem_cons.mp he).elim
            (fun h1 => h1 ▸ hs1_now ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩) (fun h2 => hscol_now ▸ hsil_ins e h2),
          hs'_now.trans hscol_now, hs'_ow.trans hscol_ow.1, hs'_ost.trans hscol_ow.2.1, hs'_olen.trans hscol_ow.2.2,
          fun (h : q.nd.cache (ip6Of address) = none) => absurd (hq1_cache_a.symm.trans h) (Option.some_ne_none _),
          ⟨hfields_ins.1.trans hscol_f.1, hfields_ins.2.1.trans hscol_f.2.1,
           hfields_ins.2.2.1.trans hscol_f.2.2.1, hfields_ins.2.2.2.1.trans hscol_f.2.2.2.1,
           hfields_ins.2.2.2.2.1.trans hscol_f.2.2.2.2.1,
           hs'_own.trans hscol_f.2.2.2.2.2.1, hs'_own_len.trans hscol_f.2.2.2.2.2.2.1,
           rsFieldsUnchangedOrCleared_trans hscol_rs hfields_ins.2.2.2.2.2.2.2.1,
           by have hle := hfields_ins.2.2.2.2.2.1; rw [hscol_f.2.2.2.2.2.2.2] at hle; exact hle,
           fun hmax => by
             exfalso
             have hlt := hfields_ins.2.2.2.2.2.2.1
             rw [hmax, u64_max_val] at hlt; exact Nat.lt_irrefl _ hlt,
           by rw [hfields_ins.2.2.2.2.2.2.2.2.1, hscol_eq],
           fun hass e he => (List.mem_cons.mp he).elim (fun h => Or.inl ⟨ip6Of address, h⟩) fun h =>
             hfields_ins.2.2.2.2.2.2.2.2.2 (by simpa [q_col, q1, _root_.Link.Calls.NdState.assigned, _root_.Link.Calls.NdState.setEntry] using hass) e h⟩,
          hinv'⟩
        change discovery.Link.resolve6_now Mem s1 s1.now address = ok s'
        unfold discovery.Link.resolve6_now
        rw [hmcast, Std.bind_ok]; simp only [hcond_f, Bool.false_eq_true, ↓reduceIte,
          hpl, cache_len_eq, ite_eq_left hpl8, mem_cache_ref, array_as_ref_eq, hen0, hrc_st, hac, hac1, Std.bind_ok]
        have hd_due : decide (s1.due = core.num.U64.MAX) = true := decide_eq_true hdue_max
        have hd_up : decide (s1.owed_up_len = 0#usize) = true := decide_eq_true hup0
        have hd_ac : decide (ac1 < 8#usize) = true := decide_eq_true hac1_lt8
        simp only [hd_due, hd_up, hd_ac, Bool.true_and, ↓reduceIte, hs2_note, Std.bind_ok,
          mem_cache_mut, array_as_mut_eq, uncurry_apply_pair, hsl2]
        change (do
          let i4 ← nd.Nd.active_count Mem s_col.nd
          let i5 ← i4 + 1#usize
          if i5 >= 8#usize then ok s_col
          else do
            let i7 ← nd.Nd.victim Mem s_col.nd
            if i7 = 8#usize then ok s_col
            else do
              let b2 ← nd.Nd.is_router Mem s_col.nd address
              let router ← if b2 then ok nd.IsRouter.Yes else ok nd.IsRouter.No
              let (after1, actions) ← nd.nud_step none (nd.Event.Send router)
              discovery.Link.apply6 Mem s_col s1.now address after1 actions discovery.Confirmed.No) = ok s'
        rw [hac_c, Std.bind_ok, hac1, Std.bind_ok,
          ite_eq_right_of_eq_false _ _ (eq_false hnot_ge), ← hs1_now, ← hscol_now]
        exact hins_exec
      · -- `place < 8`, not eligible for stale eviction: return `s`
        have hcond_col_f : ((((match nb_p.entry.reach with | .Stale => true | _ => false) &&
            decide (s1.due = core.num.U64.MAX)) && decide (s1.owed_up_len = 0#usize)) && decide (ac1 < 8#usize)) = false := by
          cases hrc : nb_p.entry.reach with
          | Incomplete | Reachable | Delay | Probe => simp
          | Stale =>
            by_cases h1 : s1.due = core.num.U64.MAX
            · by_cases h2 : s1.owed_up_len = 0#usize
              · have h3 : ¬ (ac1 < 8#usize) := fun h => hcol_cond ⟨hrc, h1, h2, h⟩
                have hd3 : decide (ac1 < 8#usize) = false := decide_eq_false h3
                simp only [h1, h2, decide_true, Bool.true_and, hd3, Bool.and_false]
              · have hd2 : decide (s1.owed_up_len = 0#usize) = false := decide_eq_false h2
                simp only [h1, decide_true, Bool.true_and, hd2, Bool.and_false, Bool.false_and]
            · have hd1 : decide (s1.due = core.num.U64.MAX) = false := decide_eq_false h1
              simp only [hd1, Bool.true_and, Bool.false_and]
        refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, rfl, rfl, rfl, fun h => by rw [h]; rfl,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _, fun _ => ⟨rfl, fun _ _ _ _ =>
            ⟨nb_p, List.mem_of_getElem? hnb_p_get, hnb_p_addr ▸ haddr_nz, hnb_p_addr⟩⟩, rfl, by simp⟩,
          inv⟩
        change discovery.Link.resolve6_now Mem s1 s1.now address = ok s1
        unfold discovery.Link.resolve6_now
        rw [hmcast, Std.bind_ok]; simp only [hcond_f, Bool.false_eq_true, ↓reduceIte,
          hpl, cache_len_eq, ite_eq_left hpl8, mem_cache_ref, array_as_ref_eq, hen0, hac, hac1, Std.bind_ok]
        cases hrc : nb_p.entry.reach <;> simp only [hrc, Std.bind_ok] at hcond_col_f ⊢ <;>
          simp only [hcond_col_f, Bool.false_eq_true, ↓reduceIte]
    · -- `¬ (pl < 8)`: cache miss (`q.nd.cache (ip6Of address) = none`)
      have hpl_eq8 : pl.val = 8 := by have : ¬ (pl.val < 8) := hpl8; omega
      have hno1 : ∀ nb ∈ s1.nd.cache.val, nb.address ≠ address := by
        intro nb hnb ha
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        exact hpl_ne haddr_nz j (by rw [cache_len_8] at hj; omega) _ (List.getElem?_eq_getElem hj) ha
      have hq1_none : q1.nd.cache (ip6Of address) = none := cache_none_of_absent hinv1 address hno1
      obtain ⟨asrc, hasrc, _, hasrc_z⟩ := assigned_source_spec s1.nd hinv1.own_len_le (fun i hi o ho => (hinv1.own_nonzero i hi o ho).1)
      by_cases has0 : asrc = 0#u128
      · refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, rfl, rfl, rfl, fun h => by rw [h]; rfl,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _, fun _ => ⟨rfl, fun _ _ _ ⟨o, ho, hasg⟩ =>
            absurd hasg (hasrc_z has0 o ho)⟩, rfl, by simp⟩,
          inv⟩
        change discovery.Link.resolve6_now Mem s1 s1.now address = ok s1
        unfold discovery.Link.resolve6_now
        rw [hmcast, Std.bind_ok]; simp only [hcond_f, Bool.false_eq_true, ↓reduceIte,
          hpl, cache_len_eq, ite_eq_right hpl8, hasrc, ite_eq_left has0, Std.bind_ok]
      · obtain ⟨ac, hac, hac_v⟩ := active_count_spec s1.nd
        have hac_lt8 : ac.val < 8 := by rw [hac_v.1]; exact hinv1.active_count_lt
        obtain ⟨ac1, hac1, hac1_v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
        have hac1_val : ac1.val = ac.val + 1 := by simpa using hac1_v
        by_cases hge : ac1 ≥ 8#usize
        · refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, rfl, rfl, rfl, fun h => by rw [h]; rfl,
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _, fun hmax => by
              exfalso
              have hz := activeCount_zero_of_due_max inv hmax
              have : ac1.val ≥ 8 := hge
              have : ac.val = 0 := by rw [hac_v.1]; exact hz
              omega, rfl, by simp⟩,
            inv⟩
          change discovery.Link.resolve6_now Mem s1 s1.now address = ok s1
          unfold discovery.Link.resolve6_now
          rw [hmcast, Std.bind_ok]; simp only [hcond_f, Bool.false_eq_true, ↓reduceIte,
            hpl, cache_len_eq, ite_eq_right hpl8, hasrc, ite_eq_right has0, hac, hac1, ite_eq_left hge, Std.bind_ok]
        · have hact_lt : activeCount s1.nd.cache.val + 1 < 8 := by
            have : ¬ (ac1.val ≥ 8) := hge; omega
          obtain ⟨s', es_ins, q', hins_exec, hruns_ins, hsil_ins, hs'_now, hs'_own, hs'_own_len, _, hs'_ow, hs'_ost, hs'_olen, _, hcache_a, _, hfields_ins, hinv'⟩ :=
            resolve6_insert_helper hinv1 address haddr_nz haddr_ne1 haddr_nm hno1 hact_lt
          have hinc_q' : (q'.nd.cache (ip6Of address)).all (·.reach == .incomplete) = true := by
            rw [hinv'.cache_eq]
            cases hfd : s'.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of address)) with
            | none => rfl
            | some nb' =>
              have hp := List.find?_some hfd
              simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
              have hrc := (hcache_a nb' (List.mem_of_find?_eq_some hfd) (ip6Of_inj hp.2)).1
              simp only [Option.bind_some]
              split
              · rfl
              · simp [readEntry, readReach, hrc]
          refine ⟨s', es_ins, q', ?_, hruns_ins, hsil_ins, hs'_now, hs'_ow, hs'_ost, hs'_olen, fun _ => hinc_q',
            ⟨hfields_ins.1, hfields_ins.2.1, hfields_ins.2.2.1, hfields_ins.2.2.2.1, hfields_ins.2.2.2.2.1,
             hs'_own, hs'_own_len, hfields_ins.2.2.2.2.2.2.2.1, hfields_ins.2.2.2.2.2.1,
             fun hmax => by
               exfalso
               have hlt := hfields_ins.2.2.2.2.2.2.1
               rw [hmax, u64_max_val] at hlt; exact Nat.lt_irrefl _ hlt,
             hfields_ins.2.2.2.2.2.2.2.2.1, hfields_ins.2.2.2.2.2.2.2.2.2⟩,
            hinv'⟩
          change discovery.Link.resolve6_now Mem s1 s1.now address = ok s'
          unfold discovery.Link.resolve6_now
          rw [hmcast, Std.bind_ok]; simp only [hcond_f, Bool.false_eq_true, ↓reduceIte,
            hpl, cache_len_eq, ite_eq_right hpl8, hasrc, ite_eq_right has0, hac, hac1, ite_eq_right hge, Std.bind_ok]
          exact hins_exec

/-- Full spec for `discovery.Link.resolve6`: skips zero/loopback/multicast, runs `timers` if
`s.now ≥ s.due`, and delegates to `resolve6_now`. -/
theorem resolve6_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) :
    ∃ s' es q',
      discovery.Link.resolve6 Mem s s.now address = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      s'.now = s.now ∧
      RsFieldsUnchangedOrCleared s s' ∧
      StateInv c s' q' := by
  have hmcast := (is_multicast_spec address).1
  by_cases hskip : address = 0#u128 ∨ address = 1#u128 ∨ address.val / 2 ^ 120 = 0xff
  · have hcond : (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff))) = true := by
      rcases hskip with h | h | h
      · simp only [h, decide_true, Bool.true_or]
      · simp only [h, decide_true, Bool.or_true, Bool.true_or]
      · have hd : decide (address.val / 2 ^ 120 = 0xff) = true := decide_eq_true h
        simp only [hd, Bool.or_true]
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, rsFieldsUnchangedOrCleared_refl s, inv⟩
    unfold discovery.Link.resolve6; rw [hmcast, Std.bind_ok]; simp only [hcond, ↓reduceIte]
  · push Not at hskip
    obtain ⟨haddr_nz, haddr_ne1, haddr_nm⟩ := hskip
    have hcond_f : (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff))) = false := by
      have hd0 : decide (address = 0#u128) = false := decide_eq_false haddr_nz
      have hd1 : decide (address = 1#u128) = false := decide_eq_false haddr_ne1
      have hdm : decide (address.val / 2 ^ 120 = 0xff) = false := decide_eq_false haddr_nm
      simp only [hd0, hd1, hdm, Bool.or_self]
    have htm : ∃ s1 es1 q1,
        (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
        (∀ e ∈ es1, SilentAt c s.now.val e) ∧
        s1.now = s.now ∧ RsFieldsUnchangedOrCleared s s1 ∧ StateInv c s1 q1 := by
      by_cases hdue : s.due ≤ s.now
      · obtain ⟨s1, es1, q1, ht, hr, hs, hnow1, _, hf1, hinv1⟩ := timers_spec inv hdue
        exact ⟨s1, es1, q1, by rw [ite_eq_left hdue]; exact ht, hr, hs, hnow1, hf1.2.2.2.2.2.2.2, hinv1⟩
      · exact ⟨s, [], q, by rw [ite_eq_right hdue], .nil rfl, by simp, rfl, rsFieldsUnchangedOrCleared_refl s, inv⟩
    obtain ⟨s1, es1, q1, hs1_exec, hruns1, hsil1, hs1_now, hrs1, hinv1⟩ := htm
    obtain ⟨s', es2, q', hrn, hruns2, hsil2, hs'_now, _, _, _, _, hf2, hinv'⟩ := resolve6_now_spec hinv1 address
    refine ⟨s', es1 ++ es2, q', ?_, runs_append hruns1 hruns2,
      fun e he => (List.mem_append.mp he).elim (hsil1 e) (fun h => hs1_now ▸ hsil2 e h),
      hs'_now.trans hs1_now, rsFieldsUnchangedOrCleared_trans hrs1 hf2.2.2.2.2.2.2.2.1, hinv'⟩
    unfold discovery.Link.resolve6
    rw [hmcast, Std.bind_ok]; simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hs1_exec, Std.bind_ok]
    rw [← hs1_now]; exact hrn

private theorem take_remove_mem_take_succ {α : Type} (l : List α) (j k : Nat) (x : α)
    (hx : x ∈ (l.take j ++ l.drop (j + 1)).take k) :
    x ∈ l.take (k + 1) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_take]
  have hi_k : i < k := by rw [List.length_take] at hi; omega
  have hi_app : i < (l.take j ++ l.drop (j + 1)).length := by rw [List.length_take] at hi; omega
  by_cases hij : i < (l.take j).length
  · rw [List.getElem_append_left hij, List.getElem_take]
    have hi_l : i < l.length := by rw [List.length_take] at hij; omega
    have hget : (l.take (k + 1))[i]'(by rw [List.length_take]; omega) = l[i]'hi_l := List.getElem_take
    exact hget ▸ List.getElem_mem (by rw [List.length_take]; omega)
  · rw [List.getElem_append_right (Nat.not_lt.mp hij), List.getElem_drop]
    have hi_drop : i - (l.take j).length < (l.drop (j + 1)).length := by
      rw [List.length_append] at hi_app; omega
    have hjl : j + 1 ≤ l.length := by
      rw [List.length_drop] at hi_drop; omega
    have hlt_j : (l.take j).length = j := by rw [List.length_take]; omega
    have hidx_lt : j + 1 + (i - (l.take j).length) < k + 1 := by rw [hlt_j]; omega
    have hidx_l : j + 1 + (i - (l.take j).length) < l.length := by
      rw [List.length_drop] at hi_drop; rw [hlt_j]; omega
    exact List.mem_take_iff_getElem.mpr ⟨j + 1 + (i - (l.take j).length), Nat.lt_min.mpr ⟨hidx_lt, hidx_l⟩, rfl⟩

/-- Loop invariant for `discovery.Link.expire_anycast_owed_loop`:
pops anycast NAs older than `MAX_RTR_SOLICITATION_DELAY_MS` (1000 ms) from `s.owed`,
emitting silent `.expireUnresolvedAnycastNa` when unresolved or moving ready ones into `dropped`
(which is impossible when `¬ q.nd.Overdue c s.now.val`), leaving all other fields of `s` unchanged
and leaving no expired anycast NA in `s'.owed`. -/
theorem expire_anycast_owed_loop_spec {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
      (k : Usize), k.val ≤ s.owed_len.val → s.owed_len.val - k.val ≤ m →
      (∀ out ∈ owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val),
        ∀ t0 : U64, out.anycast_at = .At t0 → s.now.val < t0.val + 1001) →
      ∃ s' es q',
        discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k = ok
          (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
           s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
           s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
           s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e) ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_len.val ≤ s.owed_len.val ∧
        (∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
          ∀ t0 : U64, out.anycast_at = .At t0 → s.now.val < t0.val + 1001) ∧
        (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
          q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c s.now.val) ∧
        StateInv c s' q' := by
  intro m; induction m with
  | zero =>
    intro s q inv k hk hm hpre
    have hk_eq : k.val = s.owed_len.val := by omega
    have hge : ¬ (k < s.owed_len) := fun h => by have : k.val < s.owed_len.val := h; omega
    have htake : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val =
        ringElems s.owed.val s.owed_start.val s.owed_len.val 8 := by
      rw [List.take_of_length_le (by simp [ringElems, hk_eq])]
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, htake ▸ hpre, fun h1 h2 => ⟨h1, h2⟩, inv⟩
    rw [discovery.Link.expire_anycast_owed_loop, ite_eq_right hge]
  | succ m ih =>
    intro s q inv k hk hm hpre
    by_cases hlt : k < s.owed_len
    · have hk_lt : k.val < s.owed_len.val := hlt
      have hk8 : k.val < 8 := by have := inv.owed_len_le; omega
      obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize inv.owed_start_lt hk8 (by decide)
      have hidx_val : idx.val = (s.owed_start.val + k.val) % 8 := by simpa using hidxv
      have hidx8 : idx.val < 8 := by rw [hidx_val]; omega
      have howed8 : s.owed.val.length = 8 := owed_len_8 s
      obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
      have hitem_eq : item = s.owed.val.getD ((s.owed_start.val + k.val) % 8) NOTHING_OWED := by
        simp only [Array.val_to_slice] at hitemv
        rw [hitemv, ← hidx_val, LinkStationSend.getD_eq _ _ _ (by rw [howed8]; exact hidx8)]
      have hring_split : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++
            item :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
        have hlen_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
        have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
          simp only [ringElems, List.getElem_map, List.getElem_range]; exact hitem_eq.symm
        conv_lhs => rw [← List.take_append_drop k.val (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)]
        rw [List.drop_eq_getElem_cons (by omega), hget]
      have htake_succ : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take (k.val + 1) =
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++ [item] := by
        have hlen_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
        have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
          simp only [ringElems, List.getElem_map, List.getElem_range]; exact hitem_eq.symm
        rw [List.take_succ_eq_append_getElem (by omega), hget]
      cases hitem_c : item with
      | Arp a =>
        obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
        have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
        have hpre1 : ∀ out ∈ owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k1.val),
            ∀ t0 : U64, out.anycast_at = .At t0 → s.now.val < t0.val + 1001 := by
          rw [hk1_val, htake_succ, hitem_c, owedNds_append]
          intro out hout
          have hnil : owedNds [Owed.Arp a] = [] := rfl
          rw [hnil, List.append_nil] at hout; exact hpre out hout
        obtain ⟨s', es, q', hloop, hruns, hsil, hs'_eq, hs'_len, hpost_exp, hclean, hinv'⟩ :=
          ih inv k1 (by omega) (by omega) hpre1
        refine ⟨s', es, q', ?_, hruns, hsil, hs'_eq, hs'_len, hpost_exp, hclean, hinv'⟩
        rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt]
        simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c, Bool.false_eq_true, ↓reduceIte, hk1]
        exact hloop
      | Nd out =>
        have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
          have hsp := U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
            (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega)
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec hsp
          have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
          rwa [this] at hr
        have hexp_comp : ∃ expired : Bool,
            (match out.anycast_at with
             | .Never => ok false
             | .At t => do let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64; elapsed s.now t i) =
            ok expired ∧
            (expired = true ↔ ∃ t0 : U64, out.anycast_at = .At t0 ∧ t0.val + 1001 ≤ s.now.val) := by
          cases ha : out.anycast_at with
          | Never => exact ⟨false, rfl, by simp⟩
          | At t =>
            have hel : elapsed s.now t 1001#u64 = ok (decide (t.val + 1001 ≤ s.now.val)) := by
              simpa using elapsed_spec s.now t 1001#u64
            refine ⟨decide (t.val + 1001 ≤ s.now.val), ?_, by simp⟩
            simp only [h1001, Std.bind_ok, hel]
        obtain ⟨expired, hexp_exec, hexp_iff⟩ := hexp_comp
        by_cases hexp_t : expired = true
        · obtain ⟨t_a, hat_eq, ht_le⟩ := hexp_iff.mp hexp_t
          obtain ⟨popped, s1, hpop, hs1_st, hs1_len, hs1_eq, hpop_split, hpop_ring⟩ :=
            pop_owed_spec s k inv.owed_start_lt inv.owed_len_le hk_lt
          have hpop_eq : popped = Owed.Nd out := by
            have h1 := hpop_split.symm.trans hring_split
            have h2 := List.append_cancel_left h1
            exact (List.cons.inj h2).1.trans hitem_c
          obtain ⟨dr, lv, hperm, hdrop_inv, hlive_rel⟩ := inv.owed_nd_rel
          have hnds_split : owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) =
              owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val) ++
                out :: owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1)) := by
            conv_lhs => rw [hpop_split, hpop_eq]
            rw [owedNds_append]; rfl
          have hnds_after : owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
              owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val) ++
                owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1)) := by
            rw [hpop_ring, owedNds_append]
          have harps_after : owedArps (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
              owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
            rw [hpop_ring, owedArps_append]
            conv_rhs => rw [hpop_split, hpop_eq]
            rw [owedArps_append]; rfl
          have hunr_le : unresolvedCount (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) ≤
              unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
            rw [hpop_ring, unresolvedCount_append]
            conv_rhs => rw [hpop_split]
            rw [unresolvedCount_append]
            simp only [unresolvedCount, List.countP_cons]; split_ifs <;> omega
          rw [hnds_split] at hlive_rel
          obtain ⟨l1, sol, l2, hlv_eq, hpre_rel, hrel_sol, hpost_rel⟩ := list_forall2_split_mid hlive_rel
          subst hlv_eq
          have hrel_rest := list_forall2_append hpre_rel hpost_rel
          have hanyc : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true ∧ sol.received = t_a.val := by
            have hr6 := hrel_sol.2.2.2.2.2.1
            by_cases ha : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true
            · rw [ite_eq_left ha] at hr6
              obtain ⟨t', ht'_eq, ht'_v⟩ := hr6
              rw [hat_eq, When.At.injEq] at ht'_eq; subst ht'_eq
              exact ⟨ha, ht'_v.symm⟩
            · rw [ite_eq_right ha, hat_eq] at hr6; cases hr6
          have hs1_f : s1.medium = s.medium ∧ s1.address = s.address ∧ s1.addresses = s.addresses ∧
              s1.addresses_len = s.addresses_len ∧ s1.neighbours = s.neighbours ∧ s1.keep_ms = s.keep_ms ∧
              s1.nd = s.nd ∧ s1.owed_up = s.owed_up ∧ s1.owed_up_start = s.owed_up_start ∧
              s1.owed_up_len = s.owed_up_len ∧ s1.now = s.now ∧ s1.due = s.due ∧
              s1.unheld_since = s.unheld_since ∧ s1.arp_due = s.arp_due := by
            rw [hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          have hstep_exp : ∃ es1 q1,
              Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
              (∀ e ∈ es1, SilentAt c s.now.val e) ∧
              (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
                q1.nd.missedDeadline = false ∧ ¬ q1.nd.Overdue c s.now.val) ∧
              StateInv c s1 q1 := by
            by_cases hunres : _root_.Link.Nd.isUnspecified sol.ip.src = false ∧
                (q.nd.cache sol.ip.src).all (·.reach == .incomplete) = true
            · have hsol_mem : sol ∈ q.nd.owedNa :=
                hperm.symm.subset (List.mem_append_right dr (List.mem_append_right l1 List.mem_cons_self))
              obtain ⟨pre, post, hq_split⟩ := List.append_of_mem hsol_mem
              obtain ⟨m_e, hm_e⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
              let q1 : _root_.Link.Calls.State :=
                { q with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m_e } }
              have hstep : _root_.Link.Calls.Step c q (.expireUnresolvedAnycastNa s.now.val sol) q1 := by
                refine ⟨by rw [inv.clock_eq], inv.ipv6_enabled, pre, post, m_e, hq_split, hm_e,
                  hanyc.1, by dsimp only [_root_.Link.Nd.Host.maxAnycastDelayTime]; omega,
                  hunres.1, hunres.2, ?_⟩
                dsimp only [q1]; rw [state_at_self q s.now.val inv.clock_eq]
              have hperm1 : (pre ++ post).Perm (dr ++ (l1 ++ l2)) := by
                have hp1 : (sol :: (pre ++ post)).Perm (sol :: (dr ++ (l1 ++ l2))) := by
                  have ha : (pre ++ sol :: post).Perm (sol :: (pre ++ post)) := List.perm_middle
                  have hb : (dr ++ (l1 ++ sol :: l2)).Perm (sol :: (dr ++ (l1 ++ l2))) := by
                    rw [← List.append_assoc]; exact List.perm_middle.trans (by simp [List.append_assoc])
                  rw [← hq_split] at ha
                  exact ha.symm.trans (hperm.trans hb)
                exact hp1.cons_inv
              have hclean1 : q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
                  q1.nd.missedDeadline = false ∧ ¬ q1.nd.Overdue c s.now.val := by
                intro hnm hno
                refine ⟨Bool.eq_false_iff.mpr fun ht =>
                  (hm_e.mp ht).elim (by rw [hnm]; decide) hno, ?_⟩
                intro hov
                rcases hov with ⟨hd, h1 | h2 | h3 | ⟨x, hx, ha, hr, ht⟩ | h5⟩
                · exact hno ⟨hd, Or.inl h1⟩
                · exact hno ⟨hd, Or.inr (Or.inl h2)⟩
                · exact hno ⟨hd, Or.inr (Or.inr (Or.inl h3))⟩
                · have hx_q : x ∈ q.nd.owedNa := by
                    rw [hq_split]
                    exact (List.mem_append.mp hx).elim (List.mem_append_left _)
                      (fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h))
                  exact hno ⟨hd, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx_q, ha, hr, ht⟩)))⟩
                · exact hno ⟨hd, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
              have hinv_m := inv.with_missedDeadline m_e (fun h => hm_e.mpr (Or.inl h))
              refine ⟨[.expireUnresolvedAnycastNa s.now.val sol], q1, runs_single_step hstep,
                fun e he => by simp at he; subst he; exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩,
                hclean1, ?_⟩
              exact
                { hinv_m with
                  medium := hs1_f.1.trans inv.medium
                  station_hw := by rw [hs1_f.2.1]; exact inv.station_hw
                  station_mac := by rw [hs1_f.2.1]; exact inv.station_mac
                  station_timeout := by rw [hs1_f.2.2.2.2.2.1]; exact inv.station_timeout
                  station_broadcasts := by rw [hs1_eq]; exact inv.station_broadcasts
                  nb_arp_unresolved_wanted := by rw [hs1_eq]; exact inv.nb_arp_unresolved_wanted
                  nb_arp_attempts := by rw [hs1_eq]; exact inv.nb_arp_attempts
                  nb_arp_waiting := by rw [hs1_eq]; exact inv.nb_arp_waiting
                  nb_arp_cooldown := by rw [hs1_eq]; exact inv.nb_arp_cooldown
                  keep_ms_eq := by rw [hs1_f.2.2.2.2.2.1]; exact inv.keep_ms_eq
                  transmits_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.transmits_eq
                  dad_one := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dad_one
                  loopback_s := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.loopback_s
                  clock_eq := by rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.clock_eq
                  addrs4_len := by rw [hs1_f.2.2.2.1]; exact inv.addrs4_len
                  addrs4_nodup := by rw [hs1_f.2.2.1, hs1_f.2.2.2.1]; exact inv.addrs4_nodup
                  addrs4_eq := by rw [hs1_f.2.2.1, hs1_f.2.2.2.1]; exact inv.addrs4_eq
                  nb_nodup := by rw [hs1_f.2.2.2.2.1]; exact inv.nb_nodup
                  nb_resolved_in_table := by rw [hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_resolved_in_table
                  table_in_nb := by rw [hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_in_nb
                  table_pro := by rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_pro
                  asked_bound := by rw [hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.asked_bound
                  nb_asked_le := by rw [hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_asked_le
                  unheld_le := by rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.unheld_le
                  arp_due_bound := by rw [hs1_f.2.2.2.1, hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact inv.arp_due_bound
                  nb_want_unicast := by rw [hs1_f.2.2.2.2.1]; exact inv.nb_want_unicast
                  owed_start_lt := hs1_st
                  owed_len_le := by have := inv.owed_len_le; omega
                  owed_arp_rel := by rw [hs1_f.2.1, harps_after]; exact inv.owed_arp_rel
                  owed_nd_rel := ⟨dr, l1 ++ l2, hperm1, fun x hx =>
                    Or.inl (missedAt_of_dropped_mem inv hm_e hperm hdrop_inv hx),
                    by rw [hs1_f.2.1, hnds_after]; exact hrel_rest⟩
                  owed_up_start_lt := by rw [hs1_f.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_start_lt
                  owed_up_len_le := by rw [hs1_f.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_len_le
                  owed_up_eq := by rw [hs1_f.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_eq
                  own_len_le := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.own_len_le
                  own_nonzero := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.own_nonzero
                  own_nodup := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.own_nodup
                  own_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.own_eq
                  dups_mem := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dups_mem
                  own_dad_inv := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.own_dad_inv
                  own_refused_inv := by (try rw [hs1_f.2.2.2.2.2.2.1]); (try rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1]); exact inv.own_refused_inv
                  active_count_lt := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.active_count_lt
                  cache_nodup := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_nodup
                  cache_nonmcast := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_nonmcast
                  cache_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_eq
                  cache_fields := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.cache_fields
                  cache_failed := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_failed
                  nd_cooldown := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nd_cooldown
                  owedNs_perm := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.owedNs_perm
                  nsTimes_bound := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.nsTimes_bound
                  ns_unheld_le := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.ns_unheld_le
                  cache_spaced_le_since := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_spaced_le_since
                  retransChangedAt_le := by rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.retransChangedAt_le
                  routers_nodup := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.routers_nodup
                  routers_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.routers_eq
                  routers_fields := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.routers_fields
                  dests_nodup := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dests_nodup
                  dests_nonmcast := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dests_nonmcast
                  dest_next_lt := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dest_next_lt
                  dests_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dests_eq
                  vars_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.vars_eq
                  mtu_bounds := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.mtu_bounds
                  retrans_bounds := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.retrans_bounds
                  reachable_bounds := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.reachable_bounds
                  enabled_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.enabled_eq
                  enabled_inv := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.enabled_inv
                  rs_len := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_len
                  rs_last := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_last
                  rs_solicit_at := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.rs_solicit_at
                  due_bound := by
                    obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
                    exact ⟨by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact d1,
                      by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact d2,
                      by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact d3,
                      by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact d4⟩ }
            · have hready : _root_.Link.Nd.isUnspecified sol.ip.src = true ∨
                  (q.nd.cache sol.ip.src).any (·.reach != .incomplete) = true := by
                cases hu : _root_.Link.Nd.isUnspecified sol.ip.src with
                | true => exact Or.inl rfl
                | false =>
                  right
                  cases hc : q.nd.cache sol.ip.src with
                  | none => exact absurd ⟨hu, by simp [hc]⟩ hunres
                  | some en =>
                    cases hrc : en.reach with
                    | incomplete => exact absurd ⟨hu, by simp [hc, hrc]⟩ hunres
                    | reachable | stale | delay | probe => simp [hrc]
              have hperm1 : q.nd.owedNa.Perm ((sol :: dr) ++ (l1 ++ l2)) := by
                refine hperm.trans ?_
                change (dr ++ (l1 ++ sol :: l2)).Perm (sol :: (dr ++ (l1 ++ l2)))
                rw [← List.append_assoc]
                exact List.perm_middle.trans (by simp [List.append_assoc])
              have hsol_mem : sol ∈ q.nd.owedNa :=
                hperm.symm.subset (List.mem_append_right dr (List.mem_append_right l1 List.mem_cons_self))
              have hclean1 : q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
                  q.nd.missedDeadline = false ∧ ¬ q.nd.Overdue c s.now.val := by
                intro _ hno
                exfalso
                exact hno ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨sol, hsol_mem, hanyc.1, hready,
                  by unfold _root_.Link.Nd.Host.maxAnycastDelayTime; omega⟩)))⟩
              refine ⟨[], q, .nil rfl, by simp, hclean1, ?_⟩
              exact
                { inv with
                  medium := hs1_f.1.trans inv.medium
                  station_hw := by rw [hs1_f.2.1]; exact inv.station_hw
                  station_mac := by rw [hs1_f.2.1]; exact inv.station_mac
                  station_timeout := by rw [hs1_f.2.2.2.2.2.1]; exact inv.station_timeout
                  station_broadcasts := by rw [hs1_eq]; exact inv.station_broadcasts
                  nb_arp_unresolved_wanted := by rw [hs1_eq]; exact inv.nb_arp_unresolved_wanted
                  nb_arp_attempts := by rw [hs1_eq]; exact inv.nb_arp_attempts
                  nb_arp_waiting := by rw [hs1_eq]; exact inv.nb_arp_waiting
                  nb_arp_cooldown := by rw [hs1_eq]; exact inv.nb_arp_cooldown
                  keep_ms_eq := by rw [hs1_f.2.2.2.2.2.1]; exact inv.keep_ms_eq
                  transmits_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.transmits_eq
                  dad_one := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dad_one
                  loopback_s := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.loopback_s
                  clock_eq := by rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.clock_eq
                  addrs4_len := by rw [hs1_f.2.2.2.1]; exact inv.addrs4_len
                  addrs4_nodup := by rw [hs1_f.2.2.1, hs1_f.2.2.2.1]; exact inv.addrs4_nodup
                  addrs4_eq := by rw [hs1_f.2.2.1, hs1_f.2.2.2.1]; exact inv.addrs4_eq
                  nb_nodup := by rw [hs1_f.2.2.2.2.1]; exact inv.nb_nodup
                  nb_resolved_in_table := by rw [hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_resolved_in_table
                  table_in_nb := by rw [hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_in_nb
                  table_pro := by rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_pro
                  asked_bound := by rw [hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.asked_bound
                  nb_asked_le := by rw [hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_asked_le
                  unheld_le := by rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.unheld_le
                  arp_due_bound := by rw [hs1_f.2.2.2.1, hs1_f.2.2.2.2.1, hs1_f.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact inv.arp_due_bound
                  nb_want_unicast := by rw [hs1_f.2.2.2.2.1]; exact inv.nb_want_unicast
                  owed_start_lt := hs1_st
                  owed_len_le := by have := inv.owed_len_le; omega
                  owed_arp_rel := by rw [hs1_f.2.1, harps_after]; exact inv.owed_arp_rel
                  owed_nd_rel := ⟨sol :: dr, l1 ++ l2, hperm1, fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · exact Or.inr ⟨hanyc.1, hready, by rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1]; omega⟩
                    · simpa [hs1_f.2.2.2.2.2.2.2.2.2.2.1] using hdrop_inv x hx',
                    by rw [hs1_f.2.1, hnds_after]; exact hrel_rest⟩
                  owed_up_start_lt := by rw [hs1_f.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_start_lt
                  owed_up_len_le := by rw [hs1_f.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_len_le
                  owed_up_eq := by rw [hs1_f.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_eq
                  own_len_le := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.own_len_le
                  own_nonzero := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.own_nonzero
                  own_nodup := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.own_nodup
                  own_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.own_eq
                  dups_mem := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dups_mem
                  own_dad_inv := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.own_dad_inv
                  own_refused_inv := by (try rw [hs1_f.2.2.2.2.2.2.1]); (try rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1]); exact inv.own_refused_inv
                  active_count_lt := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.active_count_lt
                  cache_nodup := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_nodup
                  cache_nonmcast := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_nonmcast
                  cache_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_eq
                  cache_fields := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.cache_fields
                  cache_failed := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_failed
                  nd_cooldown := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nd_cooldown
                  owedNs_perm := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.owedNs_perm
                  nsTimes_bound := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.nsTimes_bound
                  ns_unheld_le := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.ns_unheld_le
                  cache_spaced_le_since := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.cache_spaced_le_since
                  retransChangedAt_le := by rw [hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.retransChangedAt_le
                  routers_nodup := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.routers_nodup
                  routers_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.routers_eq
                  routers_fields := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.routers_fields
                  dests_nodup := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dests_nodup
                  dests_nonmcast := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dests_nonmcast
                  dest_next_lt := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dest_next_lt
                  dests_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.dests_eq
                  vars_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.vars_eq
                  mtu_bounds := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.mtu_bounds
                  retrans_bounds := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.retrans_bounds
                  reachable_bounds := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.reachable_bounds
                  enabled_eq := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.enabled_eq
                  enabled_inv := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.enabled_inv
                  rs_len := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_len
                  rs_last := by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_last
                  rs_solicit_at := by rw [hs1_f.2.2.2.2.2.2.1]; exact inv.rs_solicit_at
                  due_bound := by
                    obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
                    exact ⟨by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact d1,
                      by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact d2,
                      by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact d3,
                      by rw [hs1_f.2.2.2.2.2.2.1, hs1_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact d4⟩ }
          obtain ⟨es1, q1, hruns1, hsil1, hclean1, hinv1⟩ := hstep_exp
          have hpre1 : ∀ out' ∈ owedNds ((ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8).take k.val),
              ∀ t0 : U64, out'.anycast_at = .At t0 → s1.now.val < t0.val + 1001 := by
            rw [hpop_ring, List.take_append_of_le_length (by simp [ringElems]; omega), List.take_take, Nat.min_self, hs1_f.2.2.2.2.2.2.2.2.2.2.1]
            exact hpre
          obtain ⟨s', es2, q', hloop, hruns2, hsil2, hs'_eq, hs'_len, hpost_exp, hclean2, hinv'⟩ :=
            ih hinv1 k (by omega) (by omega) hpre1
          refine ⟨s', es1 ++ es2, q', ?_, runs_append hruns1 hruns2,
            fun e he => (List.mem_append.mp he).elim (hsil1 e) (fun h => hs1_f.2.2.2.2.2.2.2.2.2.2.1 ▸ hsil2 e h),
            by rw [hs'_eq, hs1_eq], by omega, hs1_f.2.2.2.2.2.2.2.2.2.2.1 ▸ hpost_exp,
            fun hnm hno => let ⟨hnm1, hno1⟩ := hclean1 hnm hno; hs1_f.2.2.2.2.2.2.2.2.2.2.1 ▸ hclean2 hnm1 (hs1_f.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hno1),
            hinv'⟩
          rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt]
          simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c]
          have hstep_b : (do
              let expired_ ← match out.anycast_at with
                | When.Never => ok false
                | When.At t => do let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64; elapsed s.now t i
              if expired_ = true then do let (_, self1) ← Link.pop_owed Mem s k; discovery.Link.expire_anycast_owed_loop Mem self1 s.now 8#usize k
              else do let k1 ← k + 1#usize; discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k1) =
              discovery.Link.expire_anycast_owed_loop Mem s1 s.now 8#usize k := by
            rw [hexp_exec, Std.bind_ok, ite_eq_left hexp_t, hpop, Std.bind_ok]; rfl
          exact hstep_b.trans (by rw [← hs1_f.2.2.2.2.2.2.2.2.2.2.1]; exact hloop)
        · have hexp_f : expired = false := by cases expired <;> simp at hexp_t ⊢
          have hout_nexp : ∀ t0 : U64, out.anycast_at = .At t0 → s.now.val < t0.val + 1001 := by
            intro t0 ht0; by_contra hle; exact hexp_t (hexp_iff.mpr ⟨t0, ht0, by omega⟩)
          obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
          have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
          have hpre1 : ∀ out' ∈ owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k1.val),
              ∀ t0 : U64, out'.anycast_at = .At t0 → s.now.val < t0.val + 1001 := by
            rw [hk1_val, htake_succ, hitem_c, owedNds_append]
            intro out' hout'
            rcases List.mem_append.mp hout' with h1 | h2
            · exact hpre out' h1
            · simp [owedNds] at h2; subst h2; exact hout_nexp
          obtain ⟨s', es, q', hloop, hruns, hsil, hs'_eq, hs'_len, hpost_exp, hclean, hinv'⟩ :=
            ih inv k1 (by omega) (by omega) hpre1
          refine ⟨s', es, q', ?_, hruns, hsil, hs'_eq, hs'_len, hpost_exp, hclean, hinv'⟩
          rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt]
          simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c]
          have hstep_b : (do
              let expired_ ← match out.anycast_at with
                | When.Never => ok false
                | When.At t => do let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64; elapsed s.now t i
              if expired_ = true then do let (_, self1) ← Link.pop_owed Mem s k; discovery.Link.expire_anycast_owed_loop Mem self1 s.now 8#usize k
              else do let k1_ ← k + 1#usize; discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k1_) =
              discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k1 := by
            rw [hexp_exec, Std.bind_ok, hexp_f]; simp only [Bool.false_eq_true, ↓reduceIte, hk1, Std.bind_ok]
          exact hstep_b.trans hloop
    · have hge : ¬ (k < s.owed_len) := hlt
      have hk_eq : k.val = s.owed_len.val := by have : ¬ (k.val < s.owed_len.val) := hlt; omega
      have htake : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val =
          ringElems s.owed.val s.owed_start.val s.owed_len.val 8 := by
        rw [List.take_of_length_le (by simp [ringElems, hk_eq])]
      refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, htake ▸ hpre, fun h1 h2 => ⟨h1, h2⟩, inv⟩
      rw [discovery.Link.expire_anycast_owed_loop, ite_eq_right hge]

/-- Full spec for `discovery.Link.expire_anycast_owed`: pops expired anycast NAs from `s.owed`,
preserving `StateInv`, every non-`owed` field of `s`, and `CleanAt` (when `missedDeadline = false`
and `¬ q.nd.Overdue c s.now.val`), and leaving no expired anycast NA in `s'.owed`. -/
theorem expire_anycast_owed_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∃ s' es q',
      discovery.Link.expire_anycast_owed Mem s s.now = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
      s'.owed_len.val ≤ s.owed_len.val ∧
      (∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
        ∀ t0 : U64, out.anycast_at = .At t0 → s.now.val < t0.val + 1001) ∧
      (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
        q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c s.now.val ∧
        ∃ live, q'.nd.owedNa.Perm live ∧
          List.Forall₂ (NdNaRel c q' s'.address)
            (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live) ∧
      StateInv c s' q' := by
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  obtain ⟨s', es, q', hloop, hruns, hsil, hs'_eq, hs'_len, hpost_exp, hclean, hinv'⟩ :=
    expire_anycast_owed_loop_spec s.owed_len.val inv 0#usize (Nat.zero_le _) (by simp)
      (by intro out hout; simp [owedNds] at hout)
  have hs'_now : s'.now = s.now := by rw [hs'_eq]
  refine ⟨s', es, q', ?_, hruns, hsil, hs'_eq, hs'_len, hpost_exp,
    fun hnm hno =>
      let ⟨hnm', hno'⟩ := hclean hnm hno
      ⟨hnm', hno', clean_owedNa_of_not_overdue hinv' hnm' (hs'_now.symm ▸ hno')⟩,
    hinv'⟩
  unfold discovery.Link.expire_anycast_owed
  simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hlen8, hloop, uncurry_apply_pair]

/-- Pass 1 loop invariant for `discovery.Link.prune_owed_loop0`:
calls `resolve6_now` on every non-`ALL_NODES` cache miss in `s.owed`, never mutating `s.owed`.
If `s'.due = U64.MAX` afterwards, no insertions occurred (`s' = s`) and every remaining
non-`ALL_NODES` ND item already has a live cache entry in `s'.nd.cache`. -/
theorem prune_owed_loop0_with_up_spec {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
      (k : Usize), k.val ≤ s.owed_len.val → s.owed_len.val - k.val = m →
      ∃ s' es q',
        discovery.Link.prune_owed_loop0 Mem s s.now 8#usize k = ok
          (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
           s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
           s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
           s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e) ∧
        s'.now = s.now ∧
        s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
        (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
         s'.unheld_since = s.unheld_since ∧ s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
         s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
         RsFieldsUnchangedOrCleared s s' ∧
         s'.due.val ≤ s.due.val ∧
         (s'.due = core.num.U64.MAX →
           s' = s ∧
           ∀ out ∈ owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val),
             out.destination ≠ nd.ALL_NODES →
             ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination)) ∧
        StateInv c s' q' ∧ s'.owed_up_len = s.owed_up_len := by
  intro m; induction m with
  | zero =>
    intro s q inv k hk hm
    have hk_eq : k.val = s.owed_len.val := by omega
    have hge : ¬ (k < s.owed_len) := fun h => by have : k.val < s.owed_len.val := h; omega
    have hdrop : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val = [] :=
      List.drop_eq_nil_of_le (by simp [ringElems, hk_eq])
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _,
       fun _ => ⟨rfl, by rw [hdrop]; intro out hout; simp [owedNds] at hout⟩⟩,
      inv, rfl⟩
    rw [discovery.Link.prune_owed_loop0, ite_eq_right hge]
  | succ m ih =>
    intro s q inv k hk hm
    have hk_lt : k.val < s.owed_len.val := by omega
    have hlt : k < s.owed_len := hk_lt
    have hk8 : k.val < 8 := by have := inv.owed_len_le; omega
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize inv.owed_start_lt hk8 (by decide)
    have hidx_val : idx.val = (s.owed_start.val + k.val) % 8 := by simpa using hidxv
    have hidx8 : idx.val < 8 := by rw [hidx_val]; omega
    have howed8 : s.owed.val.length = 8 := owed_len_8 s
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
    have hitem_eq : item = s.owed.val.getD ((s.owed_start.val + k.val) % 8) NOTHING_OWED := by
      simp only [Array.val_to_slice] at hitemv
      rw [hitemv, ← hidx_val, LinkStationSend.getD_eq _ _ _ (by rw [howed8]; exact hidx8)]
    have hdrop_cons : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val =
        item :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
      have hlen_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
      have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
        simp only [ringElems, List.getElem_map, List.getElem_range]; exact hitem_eq.symm
      rw [List.drop_eq_getElem_cons (by omega), hget]
    have hitem_mem : item ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 := by
      have hlen_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
      have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
        simp only [ringElems, List.getElem_map, List.getElem_range]; exact hitem_eq.symm
      exact hget ▸ List.getElem_mem (by omega)
    have hstep1 : ∃ s1 es1 q1,
        (match item with
         | Owed.Arp _ => ok s
         | Owed.Nd out => do
             let o ← nd.Nd.entry Mem s.nd out.destination
             if (out.destination != nd.ALL_NODES && core.option.Option.is_none o) = true then
               discovery.Link.resolve6_now Mem s s.now out.destination
             else ok s) = ok s1 ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
        (∀ e ∈ es1, SilentAt c s.now.val e) ∧
        s1.now = s.now ∧
        s1.owed = s.owed ∧ s1.owed_start = s.owed_start ∧ s1.owed_len = s.owed_len ∧
        (s1.addresses_len = s.addresses_len ∧ s1.neighbours = s.neighbours ∧
         s1.unheld_since = s.unheld_since ∧ s1.keep_ms = s.keep_ms ∧ s1.arp_due = s.arp_due ∧
         s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len ∧
         RsFieldsUnchangedOrCleared s s1 ∧
         s1.due.val ≤ s.due.val ∧
         (s1.due = core.num.U64.MAX →
           s1 = s ∧
           ∀ out, item = Owed.Nd out → out.destination ≠ nd.ALL_NODES →
             ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination)) ∧
        StateInv c s1 q1 ∧ s1.owed_up_len = s.owed_up_len := by
      cases hitem_c : item with
      | Arp a =>
        exact ⟨s, [], q, rfl, .nil rfl, by simp, rfl, rfl, rfl, rfl,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _,
           fun _ => ⟨rfl, fun _ h => by cases h⟩⟩,
          inv, rfl⟩
      | Nd out =>
        obtain ⟨oen, hoen_exec, hoen_eq⟩ := entry_eq_cache inv out.destination
        by_cases hcond : out.destination ≠ nd.ALL_NODES ∧ oen.isNone = true
        · obtain ⟨hne_all, his_none⟩ := hcond
          have hcond_t : ((out.destination != nd.ALL_NODES) && core.option.Option.is_none oen) = true := by
            rw [bne_iff_ne.mpr hne_all]; simpa [core.option.Option.is_none] using his_none
          obtain ⟨s1, es1, q1, hr6, hruns1, hsil1, hnow1, how1, host1, holen1, _,
            ⟨ha1, hnb1, huh1, hkm1, had1, hown1, hownl1, hrs1, hdue1, hmax1, hframe1, _⟩, hinv1⟩ :=
            resolve6_now_spec inv out.destination
          have hout_mem : out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) :=
            List.mem_filterMap.mpr ⟨Owed.Nd out, hitem_c ▸ hitem_mem, rfl⟩
          refine ⟨s1, es1, q1, ?_, hruns1, hsil1, hnow1, how1, host1, holen1,
            ⟨ha1, hnb1, huh1, hkm1, had1, hown1, hownl1, hrs1, hdue1,
             fun hmax => by
               obtain ⟨hs1_id, hcache_hit⟩ := hmax1 hmax
               refine ⟨hs1_id, fun out' hout' _ => ?_⟩
               cases hout'
               obtain ⟨_, lv, _, _, hlive_rel⟩ := inv.owed_nd_rel
               obtain ⟨sol, _, hrel⟩ := list_forall2_mem_left hlive_rel hout_mem
               have ⟨hnu, hsrc_eq⟩ := ndNaRel_non_allNodes_src hrel hne_all
               have hnz : out.destination ≠ 0#u128 := fun h => by
                 have := (isUnspecified_ip6Of_iff out.destination).mpr h
                 rw [hsrc_eq] at this; rw [hnu] at this; cases this
               have hne1 : out.destination ≠ 1#u128 := fun h => by
                 have := (isLoopback_ip6Of_iff out.destination).mpr h
                 rw [hsrc_eq] at this; rw [hrel.2.2.2.2.2.2.2.2.2.1] at this; cases this
               have hnm : out.destination.val / 2 ^ 120 ≠ 0xff := fun h => by
                 have := (isMulticast_ip6Of_iff out.destination).mpr h
                 rw [hsrc_eq] at this; rw [hrel.2.2.2.2.2.2.2.2.2.2.1] at this; cases this
               have hass : ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned := by
                 have ha := hrel.2.2.2.2.2.2.1
                 unfold _root_.Link.Calls.NdState.assigned at ha
                 rw [inv.own_eq, List.any_eq_true] at ha
                 obtain ⟨oa, hoa, hcond_oa⟩ := ha
                 obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hoa
                 cases hst : o.state with
                 | Assigned => exact ⟨o, ho, hst⟩
                 | Tentative => simp [hst] at hfm; subst hfm; simp at hcond_oa
                 | Duplicate => simp [hst] at hfm
               exact hcache_hit hnz hne1 hnm hass⟩,
            hinv1, by rw [hframe1]⟩
          simp only [hoen_exec, Std.bind_ok, hcond_t, ↓reduceIte]; exact hr6
        · have hcond_f : ((out.destination != nd.ALL_NODES) && core.option.Option.is_none oen) = false := by
            by_cases h1 : out.destination = nd.ALL_NODES
            · simp [h1]
            · have h2 : oen.isNone = false := by
                cases h : oen.isNone
                · rfl
                · exact absurd ⟨h1, h⟩ hcond
              simp [core.option.Option.is_none, h2]
          refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, rfl, rfl, rfl,
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _,
             fun _ => ⟨rfl, fun out' hout' hne_all => by
              cases hout'
              cases hoen_c : oen with
              | none => exact absurd ⟨hne_all, by simp [hoen_c]⟩ hcond
              | some en =>
                rw [hoen_c] at hoen_eq
                have hq_c : q.nd.cache (ip6Of out.destination) = some (readEntry en) := hoen_eq.symm
                rw [inv.cache_eq] at hq_c
                cases hfd : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of out.destination)) with
                | none => rw [hfd] at hq_c; simp at hq_c
                | some nb =>
                  have hp := List.find?_some hfd
                  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
                  exact ⟨nb, List.mem_of_find?_eq_some hfd, hp.1, ip6Of_inj hp.2⟩⟩⟩,
            inv, rfl⟩
          simp only [hoen_exec, Std.bind_ok, hcond_f, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨s1, es1, q1, hs1_exec, hruns1, hsil1, hs1_now, hs1_ow, hs1_ost, hs1_olen,
      ⟨ha1, hnb1, huh1, hkm1, had1, hown1, hownl1, hrs1, hdue1, hmax1⟩, hinv1, hup1⟩ := hstep1
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
    have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
    obtain ⟨s', es2, q', hloop, hruns2, hsil2, hs'_now, hs'_ow, hs'_ost, hs'_olen,
      ⟨ha2, hnb2, huh2, hkm2, had2, hown2, hownl2, hrs2, hdue2, hmax2⟩, hinv', hup2⟩ :=
      ih hinv1 k1 (by rw [hs1_olen]; omega) (by rw [hs1_olen]; omega)
    refine ⟨s', es1 ++ es2, q', ?_, runs_append hruns1 hruns2,
      fun e he => (List.mem_append.mp he).elim (hsil1 e) (fun h => hs1_now ▸ hsil2 e h),
      hs'_now.trans hs1_now, hs'_ow.trans hs1_ow, hs'_ost.trans hs1_ost, hs'_olen.trans hs1_olen,
      ⟨ha2.trans ha1, hnb2.trans hnb1, huh2.trans huh1, hkm2.trans hkm1, had2.trans had1,
       hown2.trans hown1, hownl2.trans hownl1, rsFieldsUnchangedOrCleared_trans hrs1 hrs2,
       Nat.le_trans hdue2 hdue1,
       fun hmax => by
         have hs1_max : s1.due = core.num.U64.MAX := by
           apply UScalar.eq_of_val_eq
           have h1 := hdue2
           have h2 : s1.due.val ≤ U64.max := by
             have := s1.due.hBounds
             simp only [U64.max, U64.rMax, U64.numBits, UScalar.max, UScalar.size, UScalarTy.numBits] at this ⊢
             omega
           rw [hmax, u64_max_val] at h1
           rw [u64_max_val]; omega
         obtain ⟨hs'_s1, hdrop_k1⟩ := hmax2 hmax
         obtain ⟨hs1_s, hhit_k⟩ := hmax1 hs1_max
         refine ⟨hs'_s1.trans hs1_s, fun out hout hne_all => ?_⟩
         rw [hdrop_cons] at hout
         cases hitem_c : item with
         | Arp a =>
           rw [hitem_c] at hout; simp only [owedNds, List.filterMap_cons] at hout
           rw [hs1_s, hk1_val] at hdrop_k1
           exact hdrop_k1 out hout hne_all
         | Nd out0 =>
           rw [hitem_c] at hout; simp only [owedNds, List.filterMap_cons] at hout
           rcases List.mem_cons.mp hout with rfl | htail
           · exact hhit_k out hitem_c hne_all
           · rw [hs1_s, hk1_val] at hdrop_k1
             exact hdrop_k1 out htail hne_all⟩,
      hinv', hup2.trans hup1⟩
    rw [discovery.Link.prune_owed_loop0, ite_eq_left hlt]
    simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem]
    have hstep_b : (do
        let self1 ←
          match item with
          | Owed.Arp _ => ok s
          | Owed.Nd out => do
              let o ← nd.Nd.entry Mem s.nd out.destination
              if (out.destination != nd.ALL_NODES && core.option.Option.is_none o) = true then
                discovery.Link.resolve6_now Mem s s.now out.destination
              else ok s
        let k1_ ← k + 1#usize
        discovery.Link.prune_owed_loop0 Mem self1 s.now 8#usize k1_) =
        discovery.Link.prune_owed_loop0 Mem s1 s.now 8#usize k1 := by
      rw [hs1_exec, Std.bind_ok, hk1, Std.bind_ok]
    exact hstep_b.trans (by rw [← hs1_now]; exact hloop)

theorem prune_owed_loop0_spec {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
      (k : Usize), k.val ≤ s.owed_len.val → s.owed_len.val - k.val = m →
      ∃ s' es q',
        discovery.Link.prune_owed_loop0 Mem s s.now 8#usize k = ok
          (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
           s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
           s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
           s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e) ∧
        s'.now = s.now ∧
        s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
        (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
         s'.unheld_since = s.unheld_since ∧ s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
         s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
         RsFieldsUnchangedOrCleared s s' ∧
         s'.due.val ≤ s.due.val ∧
         (s'.due = core.num.U64.MAX →
           s' = s ∧
           ∀ out ∈ owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val),
             out.destination ≠ nd.ALL_NODES →
             ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination)) ∧
        StateInv c s' q' := by
  intro m s q inv k hk hm
  obtain ⟨s', es, q', run, steps, silent, clock, owed, start, len, fields, valid, _⟩ :=
    prune_owed_loop0_with_up_spec m inv k hk hm
  exact ⟨s', es, q', run, steps, silent, clock, owed, start, len, fields, valid⟩

/-- Pass 2 loop invariant for `discovery.Link.prune_owed_loop1`:
updates each non-`ALL_NODES` ND item in `s.owed` to `Known` (with the cached MAC) or `Resolve`
(dropping the oldest unresolved NA on overflow), never mutating `s.nd`, `q.nd.cache`, or any
non-`owed` field of `s`. Establishes post-prune invariant (b) and preserves (a) and (c). -/
theorem prune_owed_loop1_spec {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
      (j : Usize), j.val ≤ s.owed_len.val → 2 * s.owed_len.val - j.val ≤ m →
      (∀ out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8),
        ∀ t0 : U64, out.anycast_at = .At t0 → s.now.val < t0.val + 1001) →
      (s.due = core.num.U64.MAX →
        ∀ out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8),
          out.destination ≠ nd.ALL_NODES →
          ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination) →
      (∀ out, Owed.Nd out ∈ (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val →
        out.target_link = .Known →
        _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
        ∃ en, q.nd.cache (ip6Of out.destination) = some en ∧ en.reach ≠ .incomplete ∧
          en.linkAddr = some (macOf out.to)) →
      ∃ s' es q',
        discovery.Link.prune_owed_loop1 Mem s.nd s.owed s.owed_start s.owed_len 8#usize j = ok s'.owed ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e) ∧
        s' = { s with owed := s'.owed } ∧
        q'.nd.cache = q.nd.cache ∧
        (∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
          ∀ t0 : U64, out.anycast_at = .At t0 → s'.now.val < t0.val + 1001) ∧
        (∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
          out.target_link = .Known →
          _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
          ∃ en, q'.nd.cache (ip6Of out.destination) = some en ∧ en.reach ≠ .incomplete ∧
            en.linkAddr = some (macOf out.to)) ∧
        (s'.due = core.num.U64.MAX →
          ∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
            out.destination ≠ nd.ALL_NODES →
            ∃ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination) ∧
        StateInv c s' q' := by
  intro m; induction m with
  | zero =>
    intro s q inv j hj hm hnoexp hmax_cache hknown_pre
    have hj_eq : j.val = s.owed_len.val := by omega
    have hge : ¬ (j < s.owed_len) := fun h => by have : j.val < s.owed_len.val := h; omega
    have htake : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val =
        ringElems s.owed.val s.owed_start.val s.owed_len.val 8 := by
      rw [List.take_of_length_le (by simp [ringElems, hj_eq])]
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, rfl, hnoexp, htake ▸ hknown_pre, hmax_cache, inv⟩
    rw [discovery.Link.prune_owed_loop1, ite_eq_right hge]
  | succ m ih =>
    intro s q inv j hj hm hnoexp hmax_cache hknown_pre
    by_cases hlt : j < s.owed_len
    · have hj_lt : j.val < s.owed_len.val := hlt
      have hj8 : j.val < 8 := by have := inv.owed_len_le; omega
      obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start j 8#usize inv.owed_start_lt hj8 (by decide)
      have hidx_val : idx.val = (s.owed_start.val + j.val) % 8 := by simpa using hidxv
      have hidx8 : idx.val < 8 := by rw [hidx_val]; omega
      have howed8 : s.owed.val.length = 8 := owed_len_8 s
      obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
      have hitem_eq : item = s.owed.val.getD ((s.owed_start.val + j.val) % 8) NOTHING_OWED := by
        simp only [Array.val_to_slice] at hitemv
        rw [hitemv, ← hidx_val, LinkStationSend.getD_eq _ _ _ (by rw [howed8]; exact hidx8)]
      have hring_split : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val ++
            item :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (j.val + 1) := by
        have hlen_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
        have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[j.val]'(by omega) = item := by
          simp only [ringElems, List.getElem_map, List.getElem_range]; exact hitem_eq.symm
        conv_lhs => rw [← List.take_append_drop j.val (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)]
        rw [List.drop_eq_getElem_cons (by omega), hget]
      have htake_succ : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take (j.val + 1) =
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val ++ [item] := by
        have hlen_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
        have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[j.val]'(by omega) = item := by
          simp only [ringElems, List.getElem_map, List.getElem_range]; exact hitem_eq.symm
        rw [List.take_succ_eq_append_getElem (by omega), hget]
      cases hitem_c : item with
      | Arp a =>
        obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
        have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
        have hkp1 : ∀ out, Owed.Nd out ∈ (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j1.val →
            out.target_link = .Known → _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
            ∃ en, q.nd.cache (ip6Of out.destination) = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf out.to) := by
          rw [hj1_val, htake_succ, hitem_c]; intro out hout
          rcases List.mem_append.mp hout with h1 | h2
          · exact hknown_pre out h1
          · simp at h2
        obtain ⟨s', es, q', hloop, hruns, hsil, hs'_eq, hqc, hnoexp', hknown', hmax', hinv'⟩ :=
          ih inv j1 (by omega) (by omega) hnoexp hmax_cache hkp1
        refine ⟨s', es, q', ?_, hruns, hsil, hs'_eq, hqc, hnoexp', hknown', hmax', hinv'⟩
        rw [discovery.Link.prune_owed_loop1, ite_eq_left hlt]
        simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c, hj1]
        exact hloop
      | Nd out =>
        have hout_mem_all : out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
          rw [hring_split, hitem_c, owedNds_append]
          exact List.mem_append_right _ List.mem_cons_self
        by_cases hall : out.destination = nd.ALL_NODES
        · obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
          have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
          have hkp1 : ∀ out', Owed.Nd out' ∈ (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j1.val →
              out'.target_link = .Known → _root_.Link.Nd.isMulticast (ip6Of out'.destination) = false →
              ∃ en, q.nd.cache (ip6Of out'.destination) = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf out'.to) := by
            rw [hj1_val, htake_succ, hitem_c]; intro out' hout' hkn hnm
            rcases List.mem_append.mp hout' with h1 | h2
            · exact hknown_pre out' h1 hkn hnm
            · simp only [List.mem_singleton, Owed.Nd.injEq] at h2; subst h2
              rw [hall, ip6Of_allNodes] at hnm
              have : _root_.Link.Nd.isMulticast _root_.Link.Nd.allNodes = true := by decide
              rw [this] at hnm; cases hnm
          obtain ⟨s', es, q', hloop, hruns, hsil, hs'_eq, hqc, hnoexp', hknown', hmax', hinv'⟩ :=
            ih inv j1 (by omega) (by omega) hnoexp hmax_cache hkp1
          refine ⟨s', es, q', ?_, hruns, hsil, hs'_eq, hqc, hnoexp', hknown', hmax', hinv'⟩
          rw [discovery.Link.prune_owed_loop1, ite_eq_left hlt]
          simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c, hall, bne_self_eq_false,
            Bool.false_eq_true, ↓reduceIte, hj1]
          exact hloop
        · obtain ⟨ores, hores_exec, hores_some, hores_none⟩ := resolved_iff_cache inv out.destination
          obtain ⟨a_to, tl, hmatch, hknown_fact, hres_fact⟩ : ∃ (a_to : Std.Array U8 6#usize) (tl : ndwire.TargetLink),
              (match ores with
                | none => ok (out.to, ndwire.TargetLink.Resolve)
                | some link => ok (link, ndwire.TargetLink.Known)) = ok (a_to, tl) ∧
              (tl = .Known → ∃ en, q.nd.cache (ip6Of out.destination) = some en ∧ en.reach ≠ .incomplete ∧
                en.linkAddr = some (macOf a_to)) ∧
              (tl = .Resolve → (q.nd.cache (ip6Of out.destination)).all (·.reach == .incomplete) = true) := by
            cases hores_c : ores with
            | some link =>
              obtain ⟨en_c, h1, h2, h3⟩ := hores_some link hores_c
              refine ⟨link, .Known, rfl, fun _ => ⟨en_c, h1, h2, h3⟩, ?_⟩
              intro h; cases h
            | none =>
              refine ⟨out.to, .Resolve, rfl, ?_, ?_⟩
              · intro h; cases h
              intro _
              cases hc : q.nd.cache (ip6Of out.destination) with
              | none => rfl
              | some en_q =>
                have hinc := hores_none hores_c en_q hc
                simp [hinc]
          let out' : ndwire.NdOut := { out with «to» := a_to, target_link := tl }
          obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
            (Slice.update_spec s.owed.to_slice idx (Owed.Nd out') (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
          let ow_arr : Std.Array Owed 8#usize := arrayMutBack s.owed sl2
          have how_val : ow_arr.val = s.owed.val.set idx.val (Owed.Nd out') := by
            have hb : sl2.val = s.owed.val.set idx.val (Owed.Nd out') := by rw [hsl2v, slice_set_val, Array.val_to_slice]
            exact (arrayMutBack_val s.owed sl2 (by rw [hb, List.length_set, howed8]; rfl)).trans hb
          let s1 : ArrayLink := { s with owed := ow_arr }
          have hring1 : ringElems ow_arr.val s.owed_start.val s.owed_len.val 8 =
              (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val ++
                Owed.Nd out' :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (j.val + 1) := by
            rw [how_val, hidx_val,
              ringElems_set_at s.owed.val s.owed_start.val s.owed_len.val 8 j.val (Owed.Nd out') howed8 inv.owed_start_lt inv.owed_len_le hj_lt]
            have hlen_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
            apply List.ext_getElem
            · simp [hlen_r]; omega
            · intro i hi1 hi2
              by_cases hij : i = j.val
              · subst hij; rw [List.getElem_set_self, List.getElem_append_right (by simp [List.length_take, hlen_r])]
                simp [List.length_take, hlen_r, Nat.min_eq_left (Nat.le_of_lt hj_lt)]
              · rw [List.getElem_set_ne (Ne.symm hij)]
                by_cases hilt : i < j.val
                · rw [List.getElem_append_left (by simp [List.length_take, hlen_r]; omega), List.getElem_take]
                · rw [List.getElem_append_right (by simp [List.length_take, hlen_r]; omega)]
                  have hlt_t : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val).length = j.val := by
                    rw [List.length_take, hlen_r]; omega
                  have hsub : i - ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val).length = (i - j.val - 1) + 1 := by omega
                  simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
                  congr 1; omega
          have harps1 : owedArps (ringElems ow_arr.val s.owed_start.val s.owed_len.val 8) =
              owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
            rw [hring1, owedArps_append]; conv_rhs => rw [hring_split, hitem_c]
            rw [owedArps_append]; rfl
          obtain ⟨dr, lv, hperm, hdrop_inv, hlive_rel⟩ := inv.owed_nd_rel
          have hnds0 : owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) =
              owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val) ++
                out :: owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (j.val + 1)) := by
            conv_lhs => rw [hring_split, hitem_c]
            rw [owedNds_append]; rfl
          have hnds1 : owedNds (ringElems ow_arr.val s.owed_start.val s.owed_len.val 8) =
              owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val) ++
                out' :: owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (j.val + 1)) := by
            rw [hring1, owedNds_append]; rfl
          rw [hnds0] at hlive_rel
          obtain ⟨l1, sol, l2, hlv_eq, hpre_r, hrel_sol, hpost_r⟩ := list_forall2_split_mid hlive_rel
          subst hlv_eq
          have hrel_k : NdNaRel c q s.address out' sol := by
            have hsrc_eq := ndNaRel_non_allNodes_src hrel_sol hall
            obtain ⟨r1, r2, r3, r4, _, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩ := hrel_sol
            refine ⟨r1, r2, r3, r4, ?_, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩
            have hnm : _root_.Link.Nd.isMulticast (_root_.Link.Nd.Host.naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target
                (q.nd.own.any fun o => o.address == sol.target && o.anycast) false true).destination = false := by
              rw [← r3, hsrc_eq.2]; exact r11
            cases htl : tl with
            | Known =>
              obtain ⟨en_c, hcache_en, hrc_ne, hlink_match⟩ := hknown_fact htl
              dsimp only [out']; rw [htl]
              rw [hnm]; simp only [Bool.false_eq_true, ↓reduceIte]
              intro en hen _
              rw [← r3, hcache_en, Option.some.injEq] at hen; subst hen; exact hlink_match
            | Resolve =>
              dsimp only [out']; rw [htl]
              exact ⟨hnm, by rw [← r3]; exact hres_fact htl⟩
          have hlive1 : List.Forall₂ (NdNaRel c q s.address) (owedNds (ringElems ow_arr.val s.owed_start.val s.owed_len.val 8)) (l1 ++ sol :: l2) := by
            rw [hnds1]
            exact list_forall2_append hpre_r (List.Forall₂.cons hrel_k hpost_r)
          have hinv1 : StateInv c s1 q :=
            { inv with
              owed_arp_rel := by change List.Forall₂ _ (owedArps (ringElems ow_arr.val _ _ _)) _; rw [harps1]; exact inv.owed_arp_rel
              owed_nd_rel := ⟨dr, l1 ++ sol :: l2, hperm, hdrop_inv, hlive1⟩ }
          have hnoexp1 : ∀ out'' ∈ owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8),
              ∀ t0 : U64, out''.anycast_at = .At t0 → s1.now.val < t0.val + 1001 := by
            change ∀ out'' ∈ owedNds (ringElems ow_arr.val s.owed_start.val s.owed_len.val 8), _
            rw [hnds1]; intro out'' hout''
            rcases List.mem_append.mp hout'' with h1 | h2
            · exact hnoexp out'' (by rw [hnds0]; exact List.mem_append_left _ h1)
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact hnoexp out hout_mem_all
              · exact hnoexp out'' (by rw [hnds0]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h3))
          have hmax_cache1 : s1.due = core.num.U64.MAX →
              ∀ out'' ∈ owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8),
                out''.destination ≠ nd.ALL_NODES →
                ∃ n ∈ s1.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out''.destination := by
            intro hmax out'' hout''
            change out'' ∈ owedNds (ringElems ow_arr.val s.owed_start.val s.owed_len.val 8) at hout''
            rw [hnds1] at hout''
            rcases List.mem_append.mp hout'' with h1 | h2
            · exact hmax_cache hmax out'' (by rw [hnds0]; exact List.mem_append_left _ h1)
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact hmax_cache hmax out hout_mem_all
              · exact hmax_cache hmax out'' (by rw [hnds0]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h3))
          obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
          have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
          have hkp1 : ∀ out'', Owed.Nd out'' ∈ (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8).take j1.val →
              out''.target_link = .Known → _root_.Link.Nd.isMulticast (ip6Of out''.destination) = false →
              ∃ en, q.nd.cache (ip6Of out''.destination) = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf out''.to) := by
            change ∀ out'', Owed.Nd out'' ∈ (ringElems ow_arr.val s.owed_start.val s.owed_len.val 8).take j1.val → _
            have ht1 : (ringElems ow_arr.val s.owed_start.val s.owed_len.val 8).take j1.val =
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val ++ [Owed.Nd out'] := by
              rw [hring1, hj1_val, List.take_append]
              have hlt_t : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val).length = j.val := by
                simp [ringElems]; omega
              rw [List.take_of_length_le (by omega), hlt_t, show j.val + 1 - j.val = 1 by omega]; rfl
            rw [ht1]; intro out'' hout'' hkn hnm
            rcases List.mem_append.mp hout'' with h1 | h2
            · exact hknown_pre out'' h1 hkn hnm
            · simp only [List.mem_singleton, Owed.Nd.injEq] at h2; subst h2
              exact hknown_fact hkn
          obtain ⟨s', es, q', hloop, hruns, hsil, hs'_eq, hqc, hnoexp', hknown', hmax', hinv'⟩ :=
            ih hinv1 j1 (by change j1.val ≤ s.owed_len.val; omega) (by change 2 * s.owed_len.val - j1.val ≤ m; omega)
              hnoexp1 hmax_cache1 hkp1
          refine ⟨s', es, q', ?_, hruns, hsil, by rw [hs'_eq], hqc, hnoexp', hknown', hmax', hinv'⟩
          rw [discovery.Link.prune_owed_loop1, ite_eq_left hlt]
          simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c, bne_iff_ne, ne_eq, hall,
            not_false_eq_true, ↓reduceIte, hores_exec]
          cases ores with
          | none =>
            simp only [ok.injEq, Prod.mk.injEq] at hmatch
            obtain ⟨rfl, rfl⟩ := hmatch
            simp only [Std.bind_ok, uncurry_apply_pair, mem_owed_mut, array_as_mut_eq]
            rw [hsl2, Std.bind_ok, hj1, Std.bind_ok]; exact hloop
          | some link =>
            simp only [ok.injEq, Prod.mk.injEq] at hmatch
            obtain ⟨rfl, rfl⟩ := hmatch
            simp only [Std.bind_ok, uncurry_apply_pair, mem_owed_mut, array_as_mut_eq]
            rw [hsl2, Std.bind_ok, hj1, Std.bind_ok]; exact hloop
    · have hge : ¬ (j < s.owed_len) := hlt
      have hj_eq : j.val = s.owed_len.val := by have : ¬ (j.val < s.owed_len.val) := hlt; omega
      have htake : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val =
          ringElems s.owed.val s.owed_start.val s.owed_len.val 8 := by
        rw [List.take_of_length_le (by simp [ringElems, hj_eq])]
      refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, rfl, hnoexp, htake ▸ hknown_pre, hmax_cache, inv⟩
      rw [discovery.Link.prune_owed_loop1, ite_eq_right hge]

/-- Full spec for `discovery.Link.prune_owed`:
1. Runs due timers if `s.now ≥ s.due`.
2. Expires anycast NAs via `expire_anycast_owed`.
3. Pass 1 (`prune_owed_loop0`): calls `resolve6_now` on non-`ALL_NODES` cache misses.
4. Pass 2 (`prune_owed_loop1`): updates `Known`/`Resolve` against the final cache and drops
   overflowing unresolved NAs.
Preserves `StateInv`, all ARP/RS-unrelated fields (and `s.nd.own` when `s.now < s.due`), and
establishes all three post-prune invariants (no expired anycast NA, every non-multicast `Known`
NA matches the resolved cache entry, and when `s'.due = U64.MAX` every `Resolve` NA has an entry
in `s'.nd.cache`). -/
theorem prune_owed_with_up_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ s' es q',
      discovery.Link.prune_owed Mem s s.now = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      s'.now = s.now ∧
      (∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
        ∀ t0 : U64, out.anycast_at = .At t0 → s'.now.val < t0.val + 1001) ∧
      (∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
        out.target_link = .Known →
        _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
        ∃ en, q'.nd.cache (ip6Of out.destination) = some en ∧ en.reach ≠ .incomplete ∧
          en.linkAddr = some (macOf out.to)) ∧
      (s'.due = core.num.U64.MAX →
        ∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
          out.target_link = .Resolve →
          ∃ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination) ∧
      (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
       s'.unheld_since = s.unheld_since ∧ s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
       s.owed_up_len.val ≤ s'.owed_up_len.val ∧
       s'.nd.own_len = s.nd.own_len ∧
       (s.now.val < s.due.val → s'.nd.own = s.nd.own) ∧
       RsFieldsUnchangedOrCleared s s') ∧
      StateInv c s' q' ∧ (s.now.val < s.due.val → s'.owed_up_len = s.owed_up_len) := by
  have htm : ∃ s1 es1 q1,
      (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
      (∀ e ∈ es1, SilentAt c s.now.val e) ∧
      s1.now = s.now ∧
      (s1.addresses_len = s.addresses_len ∧ s1.neighbours = s.neighbours ∧
       s1.unheld_since = s.unheld_since ∧ s1.keep_ms = s.keep_ms ∧
       s1.arp_due = s.arp_due ∧ s1.nd.own_len = s.nd.own_len ∧
       (s.now.val < s.due.val → s1.nd.own = s.nd.own) ∧
       (s.now.val < s.due.val → s1 = s) ∧
       RsFieldsUnchangedOrCleared s s1) ∧
      StateInv c s1 q1 := by
    by_cases hdue : s.due ≤ s.now
    · obtain ⟨s1, es1, q1, ht, hr, hs, hnow1, _,
        ⟨ha1, hnb1, huh1, hkm1, had1, hownl1, _, hrs1⟩, hinv1⟩ := timers_spec inv hdue
      exact ⟨s1, es1, q1, by rw [ite_eq_left hdue]; exact ht, hr, hs, hnow1,
        ⟨ha1, hnb1, huh1, hkm1, had1, hownl1,
         fun hlt => by have : s.due.val ≤ s.now.val := hdue; omega,
         fun hlt => by have : s.due.val ≤ s.now.val := hdue; omega, hrs1⟩,
        hinv1⟩
    · exact ⟨s, [], q, by rw [ite_eq_right hdue], .nil rfl, by simp, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rsFieldsUnchangedOrCleared_refl s⟩, inv⟩
  obtain ⟨s1, es1, q1, hs1_exec, hruns1, hsil1, hs1_now,
    ⟨ha1, hnb1, huh1, hkm1, had1, hownl1, hown1, hident1, hrs1⟩, hinv1⟩ := htm
  obtain ⟨s2, es2, q2, hexp_exec, hruns2, hsil2, hs2_eq, _, hnoexp2, _, hinv2⟩ :=
    expire_anycast_owed_spec hinv1
  have hs2_now : s2.now = s1.now := by rw [hs2_eq]
  have hlen8 : s2.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  obtain ⟨s3, es3, q3, hloop0, hruns3, hsil3, hs3_now, hs3_ow, hs3_ost, hs3_olen,
    ⟨ha3, hnb3, huh3, hkm3, had3, hown3, hownl3, hrs3, _, hmax3⟩, hinv3, hup3⟩ :=
    prune_owed_loop0_with_up_spec s2.owed_len.val hinv2 0#usize (Nat.zero_le _) (by simp)
  have hnoexp3 : ∀ out ∈ owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 → s3.now.val < t0.val + 1001 := by
    rw [hs3_ow, hs3_ost, hs3_olen, hs3_now, hs2_now]; exact hnoexp2
  have hmax_cache3 : s3.due = core.num.U64.MAX →
      ∀ out ∈ owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8),
        out.destination ≠ nd.ALL_NODES →
        ∃ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination := by
    intro hmax out hout hne_all
    obtain ⟨hs3_s2, hhit⟩ := hmax3 hmax
    rw [hs3_s2] at hout ⊢
    exact hhit out (by simpa using hout) hne_all
  obtain ⟨s', es4, q', hloop1, hruns4, hsil4, hs'_eq, _, hnoexp', hknown', hmax_cache', hinv'⟩ :=
    prune_owed_loop1_spec (2 * s3.owed_len.val) hinv3 0#usize (Nat.zero_le _) (by simp)
      hnoexp3 hmax_cache3 (by intro out hout; simp at hout)
  have hruns_all := runs_append hruns1 (runs_append hruns2 (runs_append hruns3 hruns4))
  have hs'_now_s3 : s'.now = s3.now := by rw [hs'_eq]
  have hs'_now : s'.now = s.now := hs'_now_s3.trans (hs3_now.trans (hs2_now.trans hs1_now))
  have hsil_all : ∀ e ∈ es1 ++ (es2 ++ (es3 ++ es4)), SilentAt c s.now.val e := by
    intro e he
    rcases List.mem_append.mp he with h1 | h234
    · exact hsil1 e h1
    · rcases List.mem_append.mp h234 with h2 | h34
      · exact hs1_now ▸ hsil2 e h2
      · rcases List.mem_append.mp h34 with h3 | h4
        · exact (hs2_now.trans hs1_now) ▸ hsil3 e h3
        · exact (hs3_now.trans (hs2_now.trans hs1_now)) ▸ hsil4 e h4
  have hresolve_cache : s'.due = core.num.U64.MAX →
      ∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
        out.target_link = .Resolve →
        ∃ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination := by
    intro hmax out hout hres
    have hout_nd : out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) :=
      List.mem_filterMap.mpr ⟨Owed.Nd out, hout, rfl⟩
    obtain ⟨_, lv, _, _, hlive_rel⟩ := hinv'.owed_nd_rel
    obtain ⟨sol, _, hrel⟩ := list_forall2_mem_left hlive_rel hout_nd
    have hnm : _root_.Link.Nd.isMulticast (ip6Of out.destination) = false := by
      have h5 := hrel.2.2.2.2.1
      rw [hres] at h5
      rw [hrel.2.2.1]; exact h5.1
    have hne_all : out.destination ≠ nd.ALL_NODES := by
      intro hall; rw [hall, ip6Of_allNodes] at hnm
      have : _root_.Link.Nd.isMulticast _root_.Link.Nd.allNodes = true := by decide
      rw [this] at hnm; cases hnm
    exact hmax_cache' hmax out hout_nd hne_all
  have hs'_fields : s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
      s'.unheld_since = s.unheld_since ∧ s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      s'.nd.own_len = s.nd.own_len ∧
      (s.now.val < s.due.val → s'.nd.own = s.nd.own) ∧
      RsFieldsUnchangedOrCleared s s' := by
    have ⟨ha2, hnb2, huh2, hkm2, had2, hownl2, hown2, hrs2⟩ :
        s2.addresses_len = s1.addresses_len ∧ s2.neighbours = s1.neighbours ∧
        s2.unheld_since = s1.unheld_since ∧ s2.keep_ms = s1.keep_ms ∧
        s2.arp_due = s1.arp_due ∧ s2.nd.own_len = s1.nd.own_len ∧ s2.nd.own = s1.nd.own ∧
        RsFieldsUnchangedOrCleared s1 s2 := by
      rw [hs2_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s1⟩
    have ⟨ha4, hnb4, huh4, hkm4, had4, hownl4, hown4, hrs4⟩ :
        s'.addresses_len = s3.addresses_len ∧ s'.neighbours = s3.neighbours ∧
        s'.unheld_since = s3.unheld_since ∧ s'.keep_ms = s3.keep_ms ∧
        s'.arp_due = s3.arp_due ∧ s'.nd.own_len = s3.nd.own_len ∧ s'.nd.own = s3.nd.own ∧
        RsFieldsUnchangedOrCleared s3 s' := by
      rw [hs'_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s3⟩
    exact ⟨ha4.trans (ha3.trans (ha2.trans ha1)),
      hnb4.trans (hnb3.trans (hnb2.trans hnb1)),
      huh4.trans (huh3.trans (huh2.trans huh1)),
      hkm4.trans (hkm3.trans (hkm2.trans hkm1)),
      had4.trans (had3.trans (had2.trans had1)),
      owed_up_len_le_of_silent_runs inv hinv' hruns_all hsil_all,
      hownl4.trans (hownl3.trans (hownl2.trans hownl1)),
      fun hlt => hown4.trans (hown3.trans (hown2.trans (hown1 hlt))),
      rsFieldsUnchangedOrCleared_trans hrs1
        (rsFieldsUnchangedOrCleared_trans hrs2 (rsFieldsUnchangedOrCleared_trans hrs3 hrs4))⟩
  refine ⟨s', es1 ++ (es2 ++ (es3 ++ es4)), q', ?_, hruns_all, hsil_all, hs'_now,
    hnoexp', hknown', hresolve_cache, hs'_fields, hinv', ?_⟩
  ·
    unfold discovery.Link.prune_owed
    rw [hs1_exec, Std.bind_ok, ← hs1_now, hexp_exec, Std.bind_ok, ← hs2_now]
    simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hlen8, hloop0, uncurry_apply_pair, hloop1]
    rw [hs'_eq]
  · intro early
    have up4 : s'.owed_up_len = s3.owed_up_len := by rw [hs'_eq]
    have up2 : s2.owed_up_len = s1.owed_up_len := by rw [hs2_eq]
    rw [up4, hup3, up2, hident1 early]

theorem prune_owed_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ s' es q',
      discovery.Link.prune_owed Mem s s.now = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      s'.now = s.now ∧
      (∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
        ∀ t0 : U64, out.anycast_at = .At t0 → s'.now.val < t0.val + 1001) ∧
      (∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
        out.target_link = .Known →
        _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
        ∃ en, q'.nd.cache (ip6Of out.destination) = some en ∧ en.reach ≠ .incomplete ∧
          en.linkAddr = some (macOf out.to)) ∧
      (s'.due = core.num.U64.MAX →
        ∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
          out.target_link = .Resolve →
          ∃ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination) ∧
      (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
       s'.unheld_since = s.unheld_since ∧ s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
       s.owed_up_len.val ≤ s'.owed_up_len.val ∧
       s'.nd.own_len = s.nd.own_len ∧
       (s.now.val < s.due.val → s'.nd.own = s.nd.own) ∧
       RsFieldsUnchangedOrCleared s s') ∧
      StateInv c s' q' := by
  obtain ⟨s', es, q', run, steps, silent, clock, expiry, known, resolved, fields, valid, _⟩ :=
    prune_owed_with_up_spec inv
  exact ⟨s', es, q', run, steps, silent, clock, expiry, known, resolved, fields, valid⟩

/-- Before its effective deadline, pruning does not enqueue upward notices. -/
theorem prune_owed_up_eq_before_due {c : _root_.Link.Calls.Config}
    {s next : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (early : s.now.val < s.due.val)
    (run : discovery.Link.prune_owed Mem s s.now = ok next) :
    next.owed_up_len = s.owed_up_len := by
  obtain ⟨actual, es, q', source, _, _, _, _, _, _, _, _, frame⟩ := prune_owed_with_up_spec inv
  rw [run, ok.injEq] at source
  subst actual
  exact frame early

#print axioms prune_owed_up_eq_before_due

/-- Before the effective ND and ARP deadlines, actual Link preparation retains
its upward notice count even when it prunes queued frames. -/
theorem prepare_before_due_frame_spec {c : _root_.Link.Calls.Config}
    {s next : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (now : U64) (early : max now.val s.now.val < s.due.val)
    (arpEarly : max now.val s.now.val < s.arp_due.val)
    (result : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Mem s now = ok (result, next)) : next.owed_up_len = s.owed_up_len ∧
      (result = none → discovery.Link.ready_owed_offset Mem next = ok next.owed_len) := by
  let clock : U64 := if now > s.now then now else s.now
  let advanced : ArrayLink := { s with now := clock }
  have clockVal : clock.val = max now.val s.now.val := by
    dsimp only [clock]
    split_ifs <;> scalar_tac
  have advances : s.now.val ≤ clock.val := by rw [clockVal]; exact Nat.le_max_right _ _
  have advancedInv : StateInv c advanced (q.at clock.val) := inv.tick clock advances
  have notDue : ¬ advanced.now >= advanced.due := by
    change ¬ clock.val ≥ s.due.val
    rw [clockVal]
    omega
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at run
  rw [advance_spec, Std.bind_ok] at run
  change (do
    let timed ← if advanced.now >= advanced.due then discovery.Link.timers Mem advanced advanced.now else ok advanced
    let pruned ← if timed.owed_len > 0#usize then discovery.Link.prune_owed Mem timed advanced.now else ok timed
    let ready ← discovery.Link.ready_owed_offset Mem pruned
    if ready = pruned.owed_len then
      if advanced.now >= pruned.due then do
        let len ← discovery.Link.nd_ready_len Mem pruned advanced.now
        if len > 0#usize then ok (some { len, requested := (), least := 0#usize }, pruned)
        else do
          let due ← discovery.Link.next_due Mem pruned
          if advanced.now < pruned.arp_due then ok (none, { pruned with due := due })
          else Link.request_header Mem { pruned with due := due }
      else if advanced.now < pruned.arp_due then ok (none, pruned) else Link.request_header Mem pruned
    else do
      let ring ← Mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref pruned.owed
      let idx ← ring_at pruned.owed_start ready (Slice.len ring)
      let item ← Slice.index_usize ring idx
      let len ← Link.owed_len_of Mem item
      ok (some { len, requested := (), least := 0#usize }, pruned)) = ok (result, next) at run
  rw [ite_eq_right notDue, Std.bind_ok] at run
  obtain ⟨pruned, prune, run⟩ := LinkLayerState.bind_success run
  have retained : pruned.owed_up_len = s.owed_up_len := by
    change pruned.owed_up_len = advanced.owed_up_len
    split at prune
    · exact prune_owed_up_eq_before_due advancedInv (by
        change clock.val < s.due.val
        rwa [clockVal]) prune
    · obtain rfl := Result.ok_injective prune
      rfl
  obtain ⟨ready, ready_eq, run⟩ := LinkLayerState.bind_success run
  split at run
  · rename_i allUnready
    have quietReady : discovery.Link.ready_owed_offset Mem pruned = ok pruned.owed_len := by
      rwa [allUnready] at ready_eq
    have prunedArp : pruned.arp_due = s.arp_due := by
      split at prune
      · obtain ⟨s', -, -, hpr, -, -, -, -, -, -, ⟨-, -, -, -, had, -⟩, -⟩ := prune_owed_spec advancedInv
        rw [hpr] at prune
        obtain rfl := Result.ok_injective prune
        exact had
      · obtain rfl := Result.ok_injective prune
        rfl
    have arpQuiet : ∀ (base : ArrayLink), base = { pruned with due := base.due } →
        advanced.now < base.arp_due := by
      intro base same
      rw [same]
      change clock.val < pruned.arp_due.val
      rw [prunedArp, clockVal]; exact arpEarly
    split at run
    · obtain ⟨len, len_eq, run⟩ := LinkLayerState.bind_success run
      split at run
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact ⟨retained, fun h => by cases h⟩
      · obtain ⟨due, due_eq, run⟩ := LinkLayerState.bind_success run
        split at run
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact ⟨retained, fun _ => quietReady⟩
        · rename_i late
          exact absurd (arpQuiet { pruned with due := due } rfl) late
    · split at run
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact ⟨retained, fun _ => quietReady⟩
      · rename_i late
        exact absurd (arpQuiet pruned rfl) late
  · repeat' obtain ⟨_, _, run⟩ := LinkLayerState.bind_success run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨retained, fun h => by cases h⟩

theorem prepare_owed_up_eq_before_due {c : _root_.Link.Calls.Config}
    {s next : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (now : U64) (early : max now.val s.now.val < s.due.val)
    (arpEarly : max now.val s.now.val < s.arp_due.val)
    (result : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Mem s now = ok (result, next)) : next.owed_up_len = s.owed_up_len :=
  (prepare_before_due_frame_spec inv now early arpEarly result run).1

/-- The actual quiet prepared state contains no selectable outbound frame. -/
theorem prepare_none_ready_offset_before_due {c : _root_.Link.Calls.Config}
    {s next : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (now : U64) (early : max now.val s.now.val < s.due.val)
    (arpEarly : max now.val s.now.val < s.arp_due.val)
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Mem s now = ok (none, next)) :
    discovery.Link.ready_owed_offset Mem next = ok next.owed_len :=
  (prepare_before_due_frame_spec inv now early arpEarly none run).2 rfl

#print axioms prepare_none_ready_offset_before_due

/-- A real before-deadline selection and its completed emission keep an
initially empty upward queue empty. This says nothing about device supply. -/
theorem prepare_emit_owed_up_empty_before_due {c : _root_.Link.Calls.Config}
    {s prepared next : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (now : U64)
    (early : max now.val s.now.val < s.due.val)
    (arpEarly : max now.val s.now.val < s.arp_due.val) (empty : s.owed_up_len = 0#usize)
    (header : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (out written : Slice U8)
    (ready : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Mem s now = ok (some header, prepared))
    (emitted : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      Mem prepared now out = ok (next, written)) :
    prepared.owed_up_len = 0#usize ∧ next.owed_up_len = 0#usize := by
  have hp := prepare_owed_up_eq_before_due inv now early arpEarly (some header) ready
  have he := LinkLayerState.emit_owed_up_eq prepared next now out written emitted
  exact ⟨hp.trans empty, he.trans (hp.trans empty)⟩

#print axioms prepare_owed_up_eq_before_due
#print axioms prepare_emit_owed_up_empty_before_due

end LinkLayerNdCore
