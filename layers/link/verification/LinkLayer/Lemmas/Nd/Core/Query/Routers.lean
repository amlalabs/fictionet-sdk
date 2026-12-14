import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Effect.Nd.PlaceRank
import LinkLayer.Effect.Nd.ClaimMost
import LinkLayer.Lemmas.Nd.Core.Results
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.StationSend

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `active_count_spec`, `first_empty_loop_spec`, `first_empty_spec`, `is_router_spec`, `victim_loop_spec`, `victim_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

theorem active_count_spec (n : ArrayNd) :
    ∃ r, nd.Nd.active_count Mem n = ok r ∧ r.val = activeCount n.cache.val ∧ r.val ≤ 8 := by
  unfold nd.Nd.active_count
  simp only [array_as_ref_eq, Std.bind_ok]
  obtain ⟨r, hr, hrv⟩ := active_count_loop_spec n 8 0#usize 0#usize (by decide) (by decide) (by decide)
  have hle : activeCount n.cache.val ≤ 8 := by
    unfold activeCount
    have := List.countP_le_length (l := n.cache.val) (p := fun nb => nb.address != 0#u128 && !nb.failed && match nb.entry.reach with
      | .Incomplete | .Delay | .Probe => true | _ => false)
    rw [cache_len_8] at this; exact this
  exact ⟨r, hr, by simpa using hrv, by simp at hrv; omega⟩

/-- What `first_empty_loop_spec` gives about `idx`. -/
structure FirstEmptyLoopSpecPost (n : ArrayNd) (at' : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.first_empty_loop n.cache.to_slice at' = ok idx
  ge : at'.val ≤ idx.val
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧ nb.address = 0#u128)
  skipped : (∀ j, at'.val ≤ j → j < idx.val → ∀ nb, n.cache.val[j]? = some nb → nb.address ≠ 0#u128)

theorem first_empty_loop_spec (n : ArrayNd) :
    ∀ (k : Nat) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ idx, FirstEmptyLoopSpecPost n at' idx := by
  intro k
  have hlen8 : n.cache.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Array.val_to_slice]
  induction k with
  | zero =>
    intro at' hk hle
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    refine ⟨8#usize, { run := ?_, ge := by scalar_tac, idx_le := by scalar_tac,
                       found := fun h => by scalar_tac, skipped := fun j h1 h2 => by scalar_tac }⟩
    rw [nd.Nd.first_empty_loop.eq_1, hlen8, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ k ih =>
    intro at' hk hle
    have hloop : nd.Nd.first_empty_loop n.cache.to_slice at' = _ := nd.Nd.first_empty_loop.eq_1 ..
    rw [hlen8] at hloop
    have hlt : at' < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hloop
    have hat8 : at'.val < n.cache.val.length := by rw [cache_len_8]; omega
    obtain ⟨nb, hnb, hnbv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.cache.to_slice at' (by simp [Slice.length, Array.val_to_slice]; omega))
    rw [hnb, Std.bind_ok] at hloop
    have hget : n.cache.val[at'.val]? = some nb := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnbv; rw [hnbv]
    by_cases hz : nb.address = 0#u128
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hloop
      exact ⟨at', { run := hloop.trans rfl, ge := le_refl _, idx_le := hle,
                    found := fun _ => ⟨nb, hget, hz⟩, skipped := fun j h1 h2 => by omega }⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hloop
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok] at hloop
      obtain ⟨idx, hpost⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      have h1 := hpost.ge
      have h4 := hpost.skipped
      refine ⟨idx, { run := hloop.trans hpost.run, ge := by omega, idx_le := hpost.idx_le,
                     found := hpost.found, skipped := fun j hj1 hj2 nb' hnb' => ?_ }⟩
      by_cases hj : j = at'.val
      · subst hj; rw [hget] at hnb'; cases hnb'; exact hz
      · exact h4 j (by scalar_tac) hj2 nb' hnb'

/-- What `first_empty_spec` gives about `idx`. -/
structure FirstEmptySpecPost (n : ArrayNd) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.first_empty Mem n = ok idx
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧ nb.address = 0#u128)
  none_before : (∀ j < idx.val, ∀ nb, n.cache.val[j]? = some nb → nb.address ≠ 0#u128)

theorem first_empty_spec (n : ArrayNd) :
    ∃ idx, FirstEmptySpecPost n idx := by
  obtain ⟨idx, hpost⟩ := first_empty_loop_spec n 8 0#usize (by decide) (by decide)
  have hne := hpost.skipped
  refine ⟨idx, { run := ?_, idx_le := hpost.idx_le, found := hpost.found,
                 none_before := fun j hj => hne j (Nat.zero_le _) hj }⟩
  unfold nd.Nd.first_empty
  simp only [array_as_ref_eq, Std.bind_ok]
  exact hpost.run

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
      apply UScalar.eq_of_val_eq; simp [Slice.len, Array.val_to_slice]
    rw [hlen2]
    have hnot : ¬ (at' < 2#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨false, rfl, by simp only [Bool.false_eq_true, false_iff, not_and, not_exists]; intro _ j h1 h2; omega⟩
  | succ k ih =>
    intro at' hk hle
    rw [nd.Nd.is_router_loop.eq_1]
    have hlen2 : n.routers.to_slice.len = 2#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Array.val_to_slice]
    rw [hlen2]
    have hlt : at' < 2#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat2 : at'.val < n.routers.val.length := by rw [routers_len_2]; omega
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.routers.to_slice at' (by simp [Slice.length, Array.val_to_slice]; omega))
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
  simp only [array_as_ref_eq, Std.bind_ok]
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

/-- A listed router has a finite expiration deadline. -/
theorem router_none_of_due_max {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (idle : s.due = core.num.U64.MAX) (address : _root_.Link.Nd.Ip6) :
    q.nd.routers address = none := by
  rw [inv.routers_eq]
  cases found : s.nd.routers.val.find?
      (fun r => r.address != 0#u128 && decide (ip6Of r.address = address)) with
  | none => rfl
  | some router =>
    exfalso
    have member := List.mem_of_find?_eq_some found
    have matchesAddress := List.find?_some found
    simp only [Bool.and_eq_true, bne_iff_ne] at matchesAddress
    have expiry := (inv.routers_fields router member matchesAddress.1).2
    obtain ⟨_, _, _, routerDue⟩ := inv.due_bound
    have due := routerDue router member matchesAddress.1
    have finite : activeAt (router.since.val + router.lifetime_ms.val) ≤ U64.max - 1 :=
      Nat.min_le_right _ _
    rw [idle, u64_max_val, expiry] at due
    have := u64_max_nat
    omega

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

def firstRouterAddress (routers : List nd.Router6) (usable : nd.Router6 → Bool) : U128 :=
  ((routers.find? usable).map nd.Router6.address).getD 0#u128

def routerResolved (n : ArrayNd) (router : nd.Router6) : Bool :=
  (router.address != 0#u128) &&
    ((n.cache.val.find? (fun row => row.address != 0#u128 && decide (ip6Of row.address = ip6Of router.address))).bind
      (fun row => if row.failed then none else
        if row.entry.reach = .Incomplete then none else some row.entry.link)).isSome

private theorem reachable_router_loop_exact (n : ArrayNd) (place : Usize)
    (remaining : Nat) (distance : 2 - place.val = remaining) :
    nd.Nd.reachable_router_loop Mem n 2#usize place =
      ok (firstRouterAddress (n.routers.val.drop place.val) (routerResolved n)) := by
  induction remaining generalizing place with
  | zero =>
    have outside : ¬ place < 2#usize := by scalar_tac
    have exhausted : n.routers.val.length ≤ place.val := by rw [routers_len_2]; omega
    rw [nd.Nd.reachable_router_loop.eq_1, ite_eq_right outside, List.drop_eq_nil_of_le exhausted]
    rfl
  | succ remaining ih =>
    have inside : place < 2#usize := by scalar_tac
    have insideVal : place.val < n.routers.val.length := by rw [routers_len_2]; omega
    obtain ⟨row, indexed, rowValue⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.routers.to_slice place (by simp [Slice.length, Array.val_to_slice]; omega))
    have rowAt : row = n.routers.val[place.val]'insideVal := by simpa [Array.val_to_slice] using rowValue
    obtain ⟨entry, resolved, entryValue⟩ := resolved_spec n row.address
    have entryPresent : core.option.Option.is_some entry = entry.isSome := by cases entry <;> rfl
    rw [nd.Nd.reachable_router_loop.eq_1, ite_eq_left inside]
    simp only [array_as_ref_eq, Std.bind_ok, indexed, resolved, entryPresent]
    rw [entryValue]
    change (if routerResolved n row then ok row.address else
      (do let next ← place + 1#usize; nd.Nd.reachable_router_loop Mem n 2#usize next)) = _
    unfold firstRouterAddress
    rw [List.drop_eq_getElem_cons insideVal, ← rowAt, List.find?_cons]
    by_cases usable : routerResolved n row = true
    · simp [usable]
    · obtain ⟨next, step, nextValue⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
      have one : (1#usize).val = 1 := rfl
      have nextPlace : next.val = place.val + 1 := by rw [nextValue, one]
      simp only [usable, step, Std.bind_ok]
      rw [ih next (by omega), nextPlace]
      rfl

/-- The Default Router List read from place `next` on, wrapping. -/
def routersInTurn (routers : List nd.Router6) (next : Nat) : List nd.Router6 :=
  routers.drop next ++ routers.take next

theorem routersInTurn_drop (routers : List nd.Router6) (two : routers.length = 2)
    (next step : Nat) (nextLt : next < 2) (stepLt : step < 2) :
    (routersInTurn routers next).drop step =
      routers[(next + step) % 2]'(by rw [two]; omega) :: (routersInTurn routers next).drop (step + 1) := by
  match routers, two with
  | [a, b], _ =>
    rcases next with _ | _ | next <;> rcases step with _ | _ | step <;>
      first | omega | rfl

private theorem any_router_loop_turn (n : ArrayNd) (next : Usize) (nextLt : next.val < 2)
    (step : Usize) (remaining : Nat) (distance : 2 - step.val = remaining) :
    nd.Nd.any_router_loop next n.routers.to_slice (Slice.len n.routers.to_slice) step =
      ok (firstRouterAddress ((routersInTurn n.routers.val next.val).drop step.val)
        (·.address != 0#u128)) := by
  have length : Slice.len n.routers.to_slice = 2#usize := by
    apply UScalar.eq_of_val_eq
    simp [Array.val_to_slice]
  have two : n.routers.val.length = 2 := routers_len_2 n
  rw [length]
  induction remaining generalizing step with
  | zero =>
    have outside : ¬ step < 2#usize := by scalar_tac
    have exhausted : (routersInTurn n.routers.val next.val).length ≤ step.val := by
      simp only [routersInTurn, List.length_append, List.length_drop, List.length_take, two]
      omega
    rw [nd.Nd.any_router_loop.eq_1, ite_eq_right outside, List.drop_eq_nil_of_le exhausted]
    rfl
  | succ remaining ih =>
    have inside : step < 2#usize := by scalar_tac
    have stepLt : step.val < 2 := by omega
    have sumBound : next.val + step.val ≤ Usize.max := by
      have bound := usize_add1_bound (k := next) (by omega)
      have one : (1#usize).val = 1 := rfl
      omega
    obtain ⟨sum, sumRun, sumValue⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := next) (y := step) sumBound)
    obtain ⟨place, placeRun, placeValue⟩ : ∃ place : Usize,
        (if sum >= 2#usize then sum - 2#usize else ok sum) = ok place ∧
          place.val = (next.val + step.val) % 2 := by
      by_cases wrap : sum >= 2#usize
      · obtain ⟨d, dRun, dValue⟩ := LinkStationSend.ok_of_spec
          (Usize.sub_spec (x := sum) (y := 2#usize) (by scalar_tac))
        refine ⟨d, by rw [ite_eq_left wrap]; exact dRun, ?_⟩
        have wrapVal : 2 ≤ sum.val := by scalar_tac
        have two' : (2#usize).val = 2 := rfl
        rw [dValue.1, two', sumValue]
        rw [sumValue] at wrapVal
        omega
      · refine ⟨sum, by rw [ite_eq_right wrap], ?_⟩
        have noWrap : sum.val < 2 := by scalar_tac
        rw [sumValue] at noWrap ⊢
        omega
    have placeLt : place.val < n.routers.val.length := by rw [two, placeValue]; omega
    obtain ⟨row, indexed, rowValue⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.routers.to_slice place (by simp [Slice.length, Array.val_to_slice]; omega))
    have rowAt : row = n.routers.val[place.val]'placeLt := by simpa [Array.val_to_slice] using rowValue
    have turn := routersInTurn_drop n.routers.val two next.val step.val nextLt stepLt
    rw [nd.Nd.any_router_loop.eq_1, ite_eq_left inside, sumRun, Std.bind_ok, placeRun, Std.bind_ok,
      indexed, Std.bind_ok]
    unfold firstRouterAddress
    rw [turn, List.find?_cons]
    have same : n.routers.val[(next.val + step.val) % 2]'(by rw [two]; omega) = row := by
      rw [rowAt]; congr 1; exact placeValue.symm
    rw [same]
    by_cases usable : (row.address != 0#u128) = true
    · rw [ite_eq_left usable]
      simp only [usable]
      rfl
    · obtain ⟨step1, stepRun, stepValue⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := step) (y := 1#usize) (usize_add1_bound (by omega)))
      have one : (1#usize).val = 1 := rfl
      have stepNext : step1.val = step.val + 1 := by rw [stepValue, one]
      have skip : (row.address != 0#u128) = false := Bool.eq_false_iff.mpr usable
      rw [ite_eq_right usable, stepRun, Std.bind_ok]
      simp only [skip]
      rw [ih step1 (by omega), stepNext]
      rfl

/-- The first router with a resolved neighbor entry, or else the first
nonempty router from place `router_next` on, wrapping. -/
def selectedRouter (n : ArrayNd) : U128 :=
  let reachable := firstRouterAddress n.routers.val (routerResolved n)
  if reachable = 0#u128 then
    firstRouterAddress (routersInTurn n.routers.val n.router_next.val) (·.address != 0#u128)
  else reachable

theorem default_router_eq (n : ArrayNd) (next : n.router_next.val < 2) :
    nd.Nd.default_router Mem n = ok (selectedRouter n) := by
  unfold nd.Nd.default_router nd.Nd.reachable_router selectedRouter
  rw [routers_len_eq, Std.bind_ok, reachable_router_loop_exact n 0#usize 2 rfl, Std.bind_ok]
  have zero : (0#usize).val = 0 := rfl
  simp only [zero, List.drop_zero, bne_iff_ne]
  by_cases found : firstRouterAddress n.routers.val (routerResolved n) = 0#u128
  · rw [ite_eq_right (fun ne => ne found), ite_eq_left found]
    unfold nd.Nd.any_router
    simp only [array_as_ref_eq, Std.bind_ok]
    simpa only [zero, List.drop_zero] using any_router_loop_turn n n.router_next next 0#usize 2 rfl
  · rw [ite_eq_left found, ite_eq_right found]

/-- Selecting the default router succeeds for the fixed Link tables. -/
theorem default_router_ok (n : ArrayNd) (next : n.router_next.val < 2) :
    ∃ router, nd.Nd.default_router Mem n = ok router :=
  ⟨_, default_router_eq n next⟩

/-- A router the RFC state lists is a nonzero router of the native list. -/
theorem listed_iff {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (a : _root_.Link.Nd.Ip6) :
    (q.nd.routers a).isSome = true ↔
      ∃ r ∈ s.nd.routers.val, r.address ≠ 0#u128 ∧ ip6Of r.address = a := by
  rw [inv.routers_eq, Option.isSome_map, List.find?_isSome]
  simp [bne_iff_ne]

/-- A nonzero native router is resolved exactly when the RFC state holds an
entry for it in a state other than INCOMPLETE. -/
theorem resolved_iff {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (r : nd.Router6) (nonzero : r.address ≠ 0#u128) :
    routerResolved s.nd r = true ↔
      ∃ en, q.nd.cache (ip6Of r.address) = some en ∧ en.reach ≠ .incomplete := by
  unfold routerResolved
  rw [inv.cache_eq]
  cases s.nd.cache.val.find?
      (fun row => row.address != 0#u128 && decide (ip6Of row.address = ip6Of r.address)) with
  | none => simp
  | some row =>
    cases hfail : row.failed <;> cases hreach : row.entry.reach <;>
      simp [nonzero, hfail, hreach, readEntry, readReach]

/-- A native router address as the RFC state's is injective. -/
theorem routerOf_inj {a b : U128} (h : routerOf a = routerOf b) : a = b := by
  unfold routerOf at h
  by_cases ha : a = 0#u128 <;> by_cases hb : b = 0#u128 <;> simp [ha, hb] at h
  · rw [ha, hb]
  · exact ip6Of_inj h

theorem mem_routersInTurn {l : List nd.Router6} {k : Nat} {r : nd.Router6} :
    r ∈ routersInTurn l k ↔ r ∈ l := by
  unfold routersInTurn
  conv_rhs => rw [← List.take_append_drop k l]
  simp only [List.mem_append]
  exact or_comm

/-- The first router of a list of native places, as the RFC state's places
read it. -/
theorem findSome_routerOf (l : List nd.Router6) :
    (l.map (fun r => routerOf r.address)).findSome? id =
      routerOf (firstRouterAddress l (·.address != 0#u128)) := by
  induction l with
  | nil => simp [firstRouterAddress, routerOf]
  | cons r rs ih =>
    unfold firstRouterAddress at ih ⊢
    by_cases z : r.address = 0#u128
    · have skip : (r.address != 0#u128) = false := by simp [z]
      rw [List.map_cons, List.findSome?_cons, List.find?_cons, skip]
      simp only [routerOf, z, ↓reduceIte, id] at ih ⊢
      exact ih
    · have take : (r.address != 0#u128) = true := by simp [z]
      rw [List.map_cons, List.findSome?_cons, List.find?_cons, take]
      simp [routerOf, z]

/-- The RFC state's selection in turn is the native one. -/
theorem nextInTurn_eq {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    _root_.Link.Nd.Host.nextInTurn q.nd.routerPlaces q.nd.routerNext =
      routerOf (firstRouterAddress (routersInTurn s.nd.routers.val s.nd.router_next.val)
        (·.address != 0#u128)) := by
  rw [inv.router_places, inv.router_next.1]
  unfold _root_.Link.Nd.Host.nextInTurn routersInTurn
  rw [← List.map_drop, ← List.map_take, ← List.map_append]
  exact findSome_routerOf _

/-- The native default router is one the RFC state's `DefaultRouter`
allows (RFC 4861 section 6.3.6): the first router with an entry other than
INCOMPLETE, else the first router from place `router_next` on, wrapping,
else none. -/
theorem selectedRouter_default {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    q.nd.DefaultRouter (routerOf (selectedRouter s.nd)) := by
  have anyResolved : (∃ x en, (q.nd.routers x).isSome ∧ q.nd.cache x = some en ∧
      en.reach ≠ .incomplete) → ∃ r ∈ s.nd.routers.val, routerResolved s.nd r = true := by
    rintro ⟨x, en, listed, cached, reach⟩
    obtain ⟨r, member, nonzero, rfl⟩ := (listed_iff inv x).mp listed
    exact ⟨r, member, (resolved_iff inv r nonzero).mpr ⟨en, cached, reach⟩⟩
  have turn := nextInTurn_eq inv
  unfold selectedRouter firstRouterAddress
  cases found : s.nd.routers.val.find? (routerResolved s.nd) with
  | some r =>
    have usable := List.find?_some found
    have member := List.mem_of_find?_eq_some found
    have nonzero : r.address ≠ 0#u128 := by
      unfold routerResolved at usable
      simp only [Bool.and_eq_true, bne_iff_ne] at usable
      exact usable.1
    simp only [Option.map_some, Option.getD_some, nonzero, ↓reduceIte, routerOf]
    have reach := (resolved_iff inv r nonzero).mp usable
    have listedR := (listed_iff inv (ip6Of r.address)).mpr ⟨r, member, nonzero, rfl⟩
    exact ⟨listedR, fun _ => reach,
      fun none => absurd ⟨ip6Of r.address, reach.choose, listedR, reach.choose_spec⟩ none⟩
  | none =>
    have noneResolved : ¬ ∃ r ∈ s.nd.routers.val, routerResolved s.nd r = true := by
      rintro ⟨r, member, usable⟩
      exact (List.find?_eq_none.mp found) r member usable
    simp only [Option.map_none, Option.getD_none, ↓reduceIte]
    unfold firstRouterAddress at turn
    cases listed : (routersInTurn s.nd.routers.val s.nd.router_next.val).find? (·.address != 0#u128) with
    | some r =>
      have nonzero : r.address ≠ 0#u128 := by
        simpa only [bne_iff_ne] using List.find?_some listed
      have member := mem_routersInTurn.mp (List.mem_of_find?_eq_some listed)
      rw [listed] at turn
      simp only [Option.map_some, Option.getD_some, routerOf, nonzero, ↓reduceIte] at turn ⊢
      exact ⟨(listed_iff inv _).mpr ⟨r, member, nonzero, rfl⟩,
        fun h => absurd (anyResolved h) noneResolved, fun _ => turn⟩
    | none =>
      simp only [Option.map_none, Option.getD_none, routerOf, ↓reduceIte]
      intro a
      cases h : q.nd.routers a with
      | none => rfl
      | some _ =>
        obtain ⟨r, member, nonzero, -⟩ := (listed_iff inv a).mp (by simp [h])
        exact absurd (by simpa only [bne_iff_ne] using nonzero)
          (List.find?_eq_none.mp listed r (mem_routersInTurn.mpr member))

/-- An empty router list selects no router. -/
theorem selectedRouter_eq_zero {n : ArrayNd} (empty : ∀ r ∈ n.routers.val, r.address = 0#u128) :
    selectedRouter n = 0#u128 := by
  have none1 : n.routers.val.find? (routerResolved n) = none := by
    rw [List.find?_eq_none]
    intro r hr
    simp [routerResolved, empty r hr]
  have none2 : (routersInTurn n.routers.val n.router_next.val).find? (·.address != 0#u128) = none := by
    rw [List.find?_eq_none]
    intro r hr
    simp [empty r (mem_routersInTurn.mp hr)]
  simp [selectedRouter, firstRouterAddress, none1, none2]

/-- The native parameters: the variables and the default router selected. -/
theorem parameters_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ p, discovery.Link.parameters Mem s = ok p ∧
      readParameters p = q.nd.vars.parameters (routerOf (selectedRouter s.nd)) := by
  refine ⟨{ link_mtu := s.nd.link_mtu, cur_hop_limit := s.nd.cur_hop_limit, router := selectedRouter s.nd }, ?_, ?_⟩
  · unfold discovery.Link.parameters
    rw [default_router_eq _ inv.router_next.2, Std.bind_ok]
  · rw [readParameters_eq, inv.vars_eq]
    rfl

/-- The router-set update may also append one parameters notice. -/
structure RoutersChangedPost (s : ArrayLink) (count : U64) (s' : ArrayLink) : Prop where
  run : discovery.Link.routers_changed Mem s count = ok s'
  frame : s' = { s with
    nd := { s.nd with
      generation := core.num.U64.wrapping_add s.nd.generation count
      router_told := s'.nd.router_told }
    owed_up := s'.owed_up, owed_up_len := s'.owed_up_len }
  len_le : s'.owed_up_len.val ≤ 32
  router_told : s'.nd.router_told =
    if selectedRouter s.nd ≠ s.nd.router_told ∧ s.owed_up_len.val < s.upward_notices.val then selectedRouter s.nd
    else s.nd.router_told
  ring : (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32).map readOwedUp =
    _root_.Link.Calls.pushOwedUp (some s.upward_notices.val)
      ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp)
      (if selectedRouter s.nd ≠ s.nd.router_told then
        [.parameters (readParameters
          { link_mtu := s.nd.link_mtu, cur_hop_limit := s.nd.cur_hop_limit, router := selectedRouter s.nd })] else [])

theorem RoutersChangedPost.len_ge {s after : ArrayLink} {count : U64}
    (post : RoutersChangedPost s count after) :
    s.owed_up_len.val ≤ after.owed_up_len.val := by
  have grows := _root_.Link.Calls.pushOwedUp_length_le (some s.upward_notices.val)
    ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp)
    (if selectedRouter s.nd ≠ s.nd.router_told then
      [.parameters (readParameters
        { link_mtu := s.nd.link_mtu, cur_hop_limit := s.nd.cur_hop_limit, router := selectedRouter s.nd })] else [])
  rw [← post.ring] at grows
  simpa [ringElems] using grows

theorem RoutersChangedPost.len_le_max {s after : ArrayLink} {count : U64}
    (post : RoutersChangedPost s count after) :
    after.owed_up_len.val ≤ max s.owed_up_len.val s.upward_notices.val := by
  have length := congrArg List.length post.ring
  by_cases full : s.upward_notices.val ≤ s.owed_up_len.val
  · simp [_root_.Link.Calls.pushOwedUp, ringElems, full] at length
    rw [length]
    exact Nat.le_max_left ..
  · by_cases changed : selectedRouter s.nd ≠ s.nd.router_told
    · simp [_root_.Link.Calls.pushOwedUp, ringElems, full, changed] at length
      rw [length]
      exact Nat.le_trans (by omega) (Nat.le_max_right ..)
    · simp [_root_.Link.Calls.pushOwedUp, ringElems, full, changed] at length
      rw [length]
      exact Nat.le_max_left ..


/-- A parameter report uses the link's current values and selected router. -/
theorem owe_parameters_spec (s : ArrayLink)
    (head : s.owed_up_start.val < 32) (length : s.owed_up_len.val ≤ 32)
    (limit : s.upward_notices.val ≤ 32)
    (next : s.nd.router_next.val < 2) :
    let router := selectedRouter s.nd
    let parameters : fictionet_interface_packets.LinkParameters :=
      { link_mtu := s.nd.link_mtu, cur_hop_limit := s.nd.cur_hop_limit, router := router }
    ∃ out,
      discovery.Link.owe_parameters Mem s = ok out ∧
      out = { s with
        nd := { s.nd with router_told := out.nd.router_told }
        owed_up := out.owed_up
        owed_up_len := out.owed_up_len } ∧
      out.owed_up_len.val ≤ 32 ∧
      out.nd.router_told = (if s.owed_up_len.val < s.upward_notices.val then router else s.nd.router_told) ∧
      (ringElems out.owed_up.val out.owed_up_start.val out.owed_up_len.val 32).map readOwedUp =
        _root_.Link.Calls.pushOwedUp (some s.upward_notices.val)
          ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp)
          [.parameters (readParameters parameters)] := by
  dsimp only
  let router := selectedRouter s.nd
  let parameters : fictionet_interface_packets.LinkParameters :=
    { link_mtu := s.nd.link_mtu, cur_hop_limit := s.nd.cur_hop_limit, router := router }
  obtain ⟨accepted, queued, post⟩ := owe_up_any_spec s (.Parameters parameters) head length limit
  let out := if accepted then { queued with nd := { queued.nd with router_told := router } } else queued
  refine ⟨out, ?_, ?_, ?_, ?_, ?_⟩
  · have chosen : nd.Nd.default_router Mem s.nd = ok router := default_router_eq s.nd next
    have write := post.run
    dsimp only [parameters] at write
    unfold discovery.Link.owe_parameters discovery.Link.parameters
    simp only [chosen, Std.bind_ok, write, uncurry_apply_pair, out]
    cases accepted <;> rfl
  · have frame := post.frame
    cases accepted <;> simp only [out, Bool.false_eq_true, ↓reduceIte]
    all_goals
      generalize queued.owed_up = ring at frame ⊢
      generalize queued.owed_up_len = used at frame ⊢
      rw [frame]
  · cases accepted <;> exact post.len_le
  · by_cases room : s.owed_up_len.val < s.upward_notices.val
    · obtain ⟨_, withRoom⟩ := owe_up_spec s (.Parameters parameters) head limit room
      have reported := post.run
      rw [withRoom.run, ok.injEq, Prod.mk.injEq] at reported
      rw [ite_eq_left room]
      simp only [out, ← reported.1, ↓reduceIte]
      rfl
    · have notRoom : ¬ s.owed_up_len < s.upward_notices := room
      have reported := post.run
      unfold Link.owe_up Link.queue_up at reported
      rw [ite_eq_right notRoom, ok.injEq, Prod.mk.injEq] at reported
      rw [ite_eq_right room]
      simp only [out, ← reported.1, ← reported.2, Bool.false_eq_true, ↓reduceIte]
  · cases accepted <;> exact post.ring

/-- With room, the current router report occupies one place and records the
router named in that report. -/
theorem owe_parameters_with_room (s : ArrayLink)
    (head : s.owed_up_start.val < 32) (limit : s.upward_notices.val ≤ 32)
    (room : s.owed_up_len.val < s.upward_notices.val) (next : s.nd.router_next.val < 2) :
    ∃ out, discovery.Link.owe_parameters Mem s = ok out ∧
      out.owed_up_len.val = s.owed_up_len.val + 1 ∧
      out.nd.router_told = selectedRouter s.nd := by
  obtain ⟨out, run, _, outBound, told, ring⟩ :=
    owe_parameters_spec s head (by omega) limit next
  have len := congrArg List.length ring
  have notFull : ¬ s.upward_notices.val ≤ s.owed_up_len.val := by omega
  simp [_root_.Link.Calls.pushOwedUp, ringElems, notFull] at len
  exact ⟨out, run, len, by simpa only [ite_eq_left room] using told⟩

private def routerReportWaiting (s : ArrayLink) : Prop :=
  s.medium = .Ethernet ∧ 0 < s.upward_notices.val ∧
    s.upward_notices.val ≤ s.owed_up_len.val ∧ selectedRouter s.nd ≠ s.nd.router_told

open Classical in
/-- Count queued notices and the router report waiting for an ordinary slot. -/
noncomputable def noticesLeft (s : ArrayLink) : Nat :=
  s.owed_up_len.val + if routerReportWaiting s then 1 else 0

/-- After the head is removed, retrying preserves the other state and
consumes one notice even when the retry refills the slot. -/
theorem retryAfterPop_frame {before popped out : ArrayLink}
    (pop : popped = { before with
      owed_up_start := popped.owed_up_start, owed_up_len := popped.owed_up_len })
    (length : popped.owed_up_len.val + 1 = before.owed_up_len.val)
    (head : popped.owed_up_start.val < 32) (limit : before.upward_notices.val ≤ 32)
    (next : before.nd.router_next.val < 2)
    (run : LinkEffect.retryAfterPop Mem before popped = ok out) :
    out = { popped with
      nd := { popped.nd with router_told := out.nd.router_told },
      owed_up := out.owed_up, owed_up_len := out.owed_up_len } ∧
    noticesLeft out + 1 = noticesLeft before := by
  have media : popped.medium = before.medium := congrArg (·.medium) pop
  have cap : popped.upward_notices = before.upward_notices := congrArg (·.upward_notices) pop
  have ndEq : popped.nd = before.nd := congrArg (·.nd) pop
  have frame := LinkEffect.retryAfterPop_fields Mem media run
  refine ⟨frame, ?_⟩
  cases hmed : before.medium with
  | Ip =>
    rw [LinkEffect.retryAfterPop_bare Mem hmed media, ok.injEq] at run
    subst out
    simpa [noticesLeft, routerReportWaiting, media, hmed] using length
  | Ethernet =>
    rw [LinkEffect.retryAfterPop_ethernet Mem hmed media] at run
    by_cases full : before.owed_up_len = before.upward_notices
    · rw [ite_eq_left full, default_router_eq _ next, Std.bind_ok] at run
      by_cases changed : selectedRouter before.nd ≠ before.nd.router_told
      · have room : popped.owed_up_len.val < popped.upward_notices.val := by
          rw [cap, ← full]; omega
        have bound : popped.upward_notices.val ≤ 32 := by simpa only [cap] using limit
        obtain ⟨written, write, longer, told⟩ := owe_parameters_with_room popped head bound room
          (by rw [ndEq]; exact next)
        simp [changed, write] at run
        subst out
        have outRouter : selectedRouter written.nd = selectedRouter popped.nd := by
          rw [frame]
          rfl
        have capPos : 0 < before.upward_notices.val := by rw [← full]; omega
        have wasFull : before.upward_notices.val ≤ before.owed_up_len.val := by rw [full]
        have waiting : routerReportWaiting before := ⟨hmed, capPos, wasFull, changed⟩
        have reported : ¬ routerReportWaiting written :=
          fun pending => pending.2.2.2 (outRouter.trans told.symm)
        rw [noticesLeft, noticesLeft, ite_eq_right reported, ite_eq_left waiting]
        omega
      · have same : selectedRouter before.nd = before.nd.router_told := Classical.not_not.mp changed
        simp [same] at run
        subst out
        simpa [noticesLeft, routerReportWaiting, ndEq, same] using length
    · rw [ite_eq_right full, ok.injEq] at run
      subst out
      have fullVal : before.owed_up_len.val ≠ before.upward_notices.val :=
        fun same => full (UScalar.eq_of_val_eq same)
      have capacity : before.upward_notices.val ≤ popped.owed_up_len.val ↔
          before.upward_notices.val ≤ before.owed_up_len.val := by omega
      have pending : routerReportWaiting popped ↔ routerReportWaiting before := by
        unfold routerReportWaiting
        rw [media, cap, capacity, ndEq]
      rw [noticesLeft, noticesLeft]
      by_cases waiting : routerReportWaiting before
      · rw [ite_eq_left waiting, ite_eq_left (pending.mpr waiting)]
        omega
      · rw [ite_eq_right waiting, ite_eq_right (fun h => waiting (pending.mp h))]
        omega

/-- Updating the router generation succeeds with a well-formed notice ring. -/
theorem routers_changed_spec (s : ArrayLink) (count : U64)
    (head : s.owed_up_start.val < 32) (length : s.owed_up_len.val ≤ 32)
    (limit : s.upward_notices.val ≤ 32) (next : s.nd.router_next.val < 2) :
    ∃ s', RoutersChangedPost s count s' := by
  let base : ArrayLink := { s with nd := { s.nd with generation := core.num.U64.wrapping_add s.nd.generation count } }
  let router := selectedRouter s.nd
  have choose : nd.Nd.default_router Mem base.nd = ok router := default_router_eq base.nd next
  by_cases changed : router ≠ s.nd.router_told
  · obtain ⟨out, wrote, frame, len, told, ring⟩ := owe_parameters_spec base head length limit next
    refine ⟨out, ⟨?_, ?_, len, ?_, ?_⟩⟩
    · have active : (router != s.nd.router_told) = true := bne_iff_ne.mpr changed
      dsimp only [base] at choose
      unfold discovery.Link.routers_changed
      simp only [lift, Std.bind_ok, choose, active, ↓reduceIte]
      exact wrote
    · exact frame
    · change out.nd.router_told =
        (if s.owed_up_len.val < s.upward_notices.val then router else s.nd.router_told) at told
      change out.nd.router_told =
        (if router ≠ s.nd.router_told ∧ s.owed_up_len.val < s.upward_notices.val then router else s.nd.router_told)
      by_cases room : s.owed_up_len.val < s.upward_notices.val
      · rw [ite_eq_left ⟨changed, room⟩]
        rw [ite_eq_left room] at told
        exact told
      · rw [ite_eq_right (fun both => room both.2)]
        rw [ite_eq_right room] at told
        exact told
    · change _ =
        _root_.Link.Calls.pushOwedUp (some s.upward_notices.val)
          ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp)
          (if router ≠ s.nd.router_told then [.parameters (readParameters
            { link_mtu := s.nd.link_mtu, cur_hop_limit := s.nd.cur_hop_limit, router := router })] else [])
      rw [ite_eq_left changed]
      exact ring
  · refine ⟨base, ⟨?_, rfl, length, ?_, ?_⟩⟩
    · dsimp only [base] at choose
      unfold discovery.Link.routers_changed
      simp only [lift, Std.bind_ok, choose, bne_iff_ne, changed, ↓reduceIte, base]
    · change s.nd.router_told = if router ≠ s.nd.router_told ∧ s.owed_up_len.val < s.upward_notices.val then router else _
      rw [ite_eq_right (fun candidate => changed candidate.1)]
    · change (ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp =
        _root_.Link.Calls.pushOwedUp (some s.upward_notices.val)
          ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp)
          (if router ≠ s.nd.router_told then [.parameters (readParameters
            { link_mtu := s.nd.link_mtu, cur_hop_limit := s.nd.cur_hop_limit, router := router })] else [])
      rw [ite_eq_right changed]
      simp [_root_.Link.Calls.pushOwedUp]

/-- The RFC state after a change of the router list when the link selects
`d`: told of `d` when IP was not (`NdState.RoutersChanged`). -/
def toldOf (cap : Option Nat) (n : _root_.Link.Calls.NdState) (d : Option _root_.Link.Nd.Ip6) :
    _root_.Link.Calls.NdState :=
  if d = n.routerTold then n else n.tell cap d

theorem routersChanged_toldOf {n : _root_.Link.Calls.NdState} {cap : Option Nat}
    {d : Option _root_.Link.Nd.Ip6} (hd : n.DefaultRouter d) : n.RoutersChanged cap d (toldOf cap n d) :=
  ⟨hd, rfl⟩

theorem toldOf_eq (cap : Option Nat) (n : _root_.Link.Calls.NdState) (d : Option _root_.Link.Nd.Ip6) :
    ∃ o r, toldOf cap n d = { n with owedUp := o, routerTold := r } :=
  _root_.Link.Calls.NdState.eq_of_tellUnless rfl

/-- `routers_changed`, read off its effect: from `s₀` related to `q`, a
state `s₁` that changed only the generation, the router told of and the
notices up, as `routers_changed` changes them, is related to `q` told of
the native default router. -/
theorem stateInv_told {c : _root_.Link.Calls.Config} {s₀ s₁ : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s₀ q)
    (same : ∀ p, p ∉ [LinkRecord.Part.ndGeneration, .ndRouterTold, .owedUp, .owedUpLen] → p.Same s₀ s₁)
    (len_le : s₁.owed_up_len.val ≤ 32)
    (told : s₁.nd.router_told =
      if selectedRouter s₀.nd ≠ s₀.nd.router_told ∧ s₀.owed_up_len.val < s₀.upward_notices.val then
        selectedRouter s₀.nd
      else s₀.nd.router_told)
    (ring : (ringElems s₁.owed_up.val s₁.owed_up_start.val s₁.owed_up_len.val 32).map readOwedUp =
      _root_.Link.Calls.pushOwedUp (some s₀.upward_notices.val)
        ((ringElems s₀.owed_up.val s₀.owed_up_start.val s₀.owed_up_len.val 32).map readOwedUp)
        (if selectedRouter s₀.nd ≠ s₀.nd.router_told then
          [.parameters (readParameters
            { link_mtu := s₀.nd.link_mtu, cur_hop_limit := s₀.nd.cur_hop_limit, router := selectedRouter s₀.nd })]
        else [])) :
    StateInv c s₁ { q with nd := toldOf c.maxOwedUp q.nd (routerOf (selectedRouter s₀.nd)) } := by
  have length : q.nd.owedUp.length = s₀.owed_up_len.val := by
    rw [inv.owed_up_eq]; simp [ringElems]
  have sameRouter : routerOf (selectedRouter s₀.nd) = q.nd.routerTold ↔
      selectedRouter s₀.nd = s₀.nd.router_told := by
    rw [inv.router_told]
    exact ⟨routerOf_inj, fun h => by rw [h]⟩
  have params : q.nd.vars.parameters (routerOf (selectedRouter s₀.nd)) =
      readParameters
        { link_mtu := s₀.nd.link_mtu, cur_hop_limit := s₀.nd.cur_hop_limit, router := selectedRouter s₀.nd } := by
    rw [readParameters_eq, inv.vars_eq]
    rfl
  exact LinkStateFrame.inv_frame inv [.ndGeneration, .ndRouterTold, .owedUp, .owedUpLen]
    [.ndOwedUp, .ndRouterTold] same
    (LinkRecord.spec_same_of_told (toldOf_eq _ _ _))
    (by
      state_frame_rest
      case owedUpLenLe => exact len_le
      case routerTold =>
        rw [told]
        unfold toldOf
        by_cases eq : selectedRouter s₀.nd = s₀.nd.router_told
        · rw [ite_eq_left (sameRouter.mpr eq), ite_eq_right (fun h => h.1 eq)]
          exact inv.router_told
        · rw [ite_eq_right (fun h => eq (sameRouter.mp h))]
          unfold _root_.Link.Calls.NdState.tell
          rw [inv.maxOwedUp_eq, length]
          by_cases room : s₀.owed_up_len.val < s₀.upward_notices.val
          · rw [ite_eq_right (by simpa using room), ite_eq_left ⟨eq, room⟩]
          · rw [ite_eq_left (by simpa using Nat.le_of_not_lt room), ite_eq_right (fun h => room h.2)]
            exact inv.router_told
      case owedUpEq =>
        have start : s₁.owed_up_start = s₀.owed_up_start := same .owedUpStart (by decide)
        have upward : s₁.upward_notices = s₀.upward_notices := same .upwardNotices (by decide)
        rw [ring, ← inv.owed_up_eq, ← inv.maxOwedUp_eq]
        unfold toldOf
        by_cases eq : selectedRouter s₀.nd = s₀.nd.router_told
        · rw [ite_eq_left (sameRouter.mpr eq), ite_eq_right (not_not.mpr eq), _root_.Link.Calls.pushOwedUp_nil]
        · rw [ite_eq_right (fun h => eq (sameRouter.mp h)), ite_eq_left eq, ← params]
          unfold _root_.Link.Calls.NdState.tell _root_.Link.Calls.pushOwedUp
          split <;> rfl)

/-- Retry a router report when a pull has made room in the notice queue. -/
theorem retry_router_report_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (room : s.owed_up_len.val < s.upward_notices.val) :
    let chosen := selectedRouter s.nd
    ∃ out, (if chosen != s.nd.router_told then discovery.Link.owe_parameters Mem s else ok s) = ok out ∧
      out = { s with
        nd := { s.nd with router_told := chosen },
        owed_up := out.owed_up, owed_up_len := out.owed_up_len } ∧
      StateInv c out { q with nd := toldOf c.maxOwedUp q.nd (routerOf chosen) } := by
  dsimp only
  by_cases changed : selectedRouter s.nd ≠ s.nd.router_told
  · obtain ⟨out, run, frame, len, told, ring⟩ :=
      owe_parameters_spec s inv.owed_up_start_lt inv.owed_up_len_le (by
        have := inv.upward_notices_le
        omega) inv.router_next.2
    rw [ite_eq_left room] at told
    refine ⟨out, ?_, by simpa only [told] using frame, ?_⟩
    · simpa [changed] using run
    · apply stateInv_told inv (by frame_same [frame]) len
      · rw [ite_eq_left ⟨changed, room⟩]
        exact told
      · simpa only [ite_eq_left changed] using ring
  · have same : selectedRouter s.nd = s.nd.router_told := Classical.not_not.mp changed
    rw [same]
    have named : routerOf s.nd.router_told = q.nd.routerTold := inv.router_told.symm
    refine ⟨s, by simp, rfl, ?_⟩
    rw [toldOf, ite_eq_left named]
    exact inv

/-- A change of the router list keeps the state relation: the RFC state is
told of the native default router. -/
theorem RoutersChangedPost.stateInv {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} {count : U64} (inv : StateInv c s q)
    (post : RoutersChangedPost s count s') :
    StateInv c s' { q with nd := toldOf c.maxOwedUp q.nd (routerOf (selectedRouter s.nd)) } :=
  stateInv_told inv (by frame_same [post.frame]) post.len_le post.router_told post.ring

/-- The same, as the RFC state's `RoutersChanged`. -/
theorem RoutersChangedPost.stateInv_changed {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} {count : U64} (inv : StateInv c s q)
    (post : RoutersChangedPost s count s') :
    ∃ n', q.nd.RoutersChanged c.maxOwedUp (routerOf (selectedRouter s.nd)) n' ∧
      StateInv c s' { q with nd := n' } :=
  ⟨_, routersChanged_toldOf (selectedRouter_default inv), post.stateInv inv⟩

/-- What `victim_loop_spec` gives about `idx`. -/
structure VictimLoopSpecPost (n : ArrayNd) (most : U8) (best : Usize) (best_rank : U8)
    (best_since : U64) (at' : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.victim_loop Mem n.own n.own_len n.cache n.routers n.base_reachable_ms
    n.reachable_ms n.retrans_ms n.cur_hop_limit n.link_mtu n.dad_transmits
    n.solicitations n.solicit_at n.random n.nonces n.generation n.router_told n.router_next n.dests n.enabled n.enabled_at
    n.rs_delay n.last_rs n.ns_unheld n.dest_next 8#usize most n.cache.to_slice
    best best_rank best_since at' = ok idx
  idx_le : idx.val ≤ 8
  found : idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧
    nd.Nd.is_router Mem n nb.address = ok false ∧
    (LinkEffect.placeRankValue nb).val ≤ most.val
  all_miss : idx.val = 8 → best.val = 8 ∧
    ∀ j, at'.val ≤ j → j < 8 → ∀ nb, n.cache.val[j]? = some nb →
      nd.Nd.is_router Mem n nb.address = ok true ∨ most.val < (LinkEffect.placeRankValue nb).val

private theorem placeRankValue_lt_six (n : nd.Neighbour6) :
    (LinkEffect.placeRankValue n).val < 6 := by
  unfold LinkEffect.placeRankValue
  cases n.failed
  · cases n.entry.reach
    · simp
    · simp
    · cases n.want_ns <;> simp
    · simp
    · simp
  · simp

theorem victim_loop_spec (n : ArrayNd) (most : U8) :
    ∀ (k : Nat) (best : Usize) (best_rank : U8) (best_since : U64) (at' : Usize),
      8 - at'.val = k → at'.val ≤ 8 → best.val ≤ 8 →
      (best.val = 8 → best_rank.val = 6) →
      (best.val < 8 → ∃ nb, n.cache.val[best.val]? = some nb ∧
        nd.Nd.is_router Mem n nb.address = ok false ∧
        (LinkEffect.placeRankValue nb).val ≤ most.val) →
      ∃ idx, VictimLoopSpecPost n most best best_rank best_since at' idx := by
  intro k
  induction k with
  | zero =>
    intro best best_rank best_since at' hk hle hble _ hbest
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    refine ⟨best, { run := ?_, idx_le := hble, found := hbest,
                    all_miss := fun h8 => ⟨h8, fun _ h1 h2 => by omega⟩ }⟩
    rw [nd.Nd.victim_loop.eq_1, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ k ih =>
    intro best best_rank best_since at' hk hle hble hbr6 hbest
    have hlt_nat : at'.val < 8 := by omega
    have hlt : at' < 8#usize := by scalar_tac
    obtain ⟨nb, hnb, hnbv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.cache.to_slice at' (by simp [Slice.length, Array.val_to_slice]; omega))
    have hget : n.cache.val[at'.val]? = some nb := by
      rw [List.getElem?_eq_getElem (by rw [cache_len_8]; omega)]
      exact congrArg some (by simpa [Array.val_to_slice] using hnbv.symm)
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have h1v : (1#usize).val = 1 := rfl
    have hat1e : at1.val = at'.val + 1 := by rw [hat1v, h1v]
    have hat1_le : at1.val ≤ 8 := by rw [hat1e]; exact hlt_nat
    have hat1_sub : 8 - at1.val = k := by
      have h8eq : 8 = (k + 1) + at'.val := Nat.eq_add_of_sub_eq hle hk
      rw [hat1e]
      exact Nat.sub_eq_of_eq_add (by rw [h8eq, Nat.add_assoc, Nat.add_comm 1 at'.val])
    have hrank := LinkEffect.place_rank_eq nb
    have hrank_lt6 := placeRankValue_lt_six nb
    set rank := LinkEffect.placeRankValue nb
    have hrouter_eq : nd.Nd.is_router Mem
        { own := n.own, own_len := n.own_len, cache := n.cache, routers := n.routers,
          base_reachable_ms := n.base_reachable_ms, reachable_ms := n.reachable_ms,
          retrans_ms := n.retrans_ms, cur_hop_limit := n.cur_hop_limit,
          link_mtu := n.link_mtu, dad_transmits := n.dad_transmits,
          solicitations := n.solicitations,
          solicit_at := n.solicit_at, random := n.random, nonces := n.nonces, generation := n.generation,
          router_told := n.router_told, router_next := n.router_next, dests := n.dests, enabled := n.enabled, enabled_at := n.enabled_at,
          rs_delay := n.rs_delay, last_rs := n.last_rs, ns_unheld := n.ns_unheld,
          dest_next := n.dest_next } nb.address = nd.Nd.is_router Mem n nb.address := rfl
    obtain ⟨listed, hlisted⟩ : ∃ listed, nd.Nd.is_router Mem n nb.address = ok listed :=
      ⟨_, is_router_spec n nb.address⟩
    set cond : Bool :=
      ((!listed) && decide (rank <= most)) &&
      (decide (rank < best_rank) || (decide (rank = best_rank) && decide (nb.since < best_since)))
    by_cases hcond : cond = true
    · have hc := hcond
      simp only [cond, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
      have hlisted_f : listed = false := hc.1.1
      have hle_most : rank.val ≤ most.val := hc.1.2
      obtain ⟨idx, hpost⟩ := ih at' rank nb.since at1 hat1_sub hat1_le hle
        (fun h => absurd h (Nat.ne_of_lt hlt_nat))
        (fun _ => ⟨nb, hget, hlisted_f ▸ hlisted, hle_most⟩)
      have h8 := hpost.all_miss
      refine ⟨idx, { run := ?_, idx_le := hpost.idx_le, found := hpost.found,
                     all_miss := fun heq => absurd (h8 heq).1 (Nat.ne_of_lt hlt_nat) }⟩
      have hite : ((((¬ listed = true) && (rank <= most)) &&
          ((rank < best_rank) || ((rank = best_rank) && (nb.since < best_since)))) = true) := by
        simpa [cond] using hcond
      rw [nd.Nd.victim_loop.eq_1]
      simp only [hlt, ↓reduceIte, hnb, hrank, hrouter_eq, hlisted, hite, hat1, Std.bind_ok]
      exact hpost.run
    · have hcond_f : cond = false := Bool.eq_false_iff.mpr hcond
      obtain ⟨idx, hpost⟩ := ih best best_rank best_since at1 hat1_sub hat1_le hble hbr6 hbest
      have h8 := hpost.all_miss
      refine ⟨idx, { run := ?_, idx_le := hpost.idx_le, found := hpost.found,
                     all_miss := fun heq => ⟨(h8 heq).1, fun j h1 h2 nb' hnb' => ?_⟩ }⟩
      · have hite : ¬ ((((¬ listed = true) && (rank <= most)) &&
            ((rank < best_rank) || ((rank = best_rank) && (nb.since < best_since)))) = true) := by
          simpa [cond] using hcond
        rw [nd.Nd.victim_loop.eq_1]
        simp only [hlt, ↓reduceIte, hnb, hrank, hrouter_eq, hlisted, hite, Bool.false_eq_true, hat1, Std.bind_ok]
        exact hpost.run
      · by_cases hje : j = at'.val
        · subst hje
          rw [hget] at hnb'; cases hnb'
          have hbr : best_rank.val = 6 := hbr6 (h8 heq).1
          have hr_lt_br : rank < best_rank := by scalar_tac
          cases hl : listed with
          | true => exact Or.inl (hl ▸ hlisted)
          | false =>
            right
            by_contra hnot_gt
            have hle_m : rank <= most := by
              change rank.val ≤ most.val
              dsimp only [rank]
              omega
            apply hcond
            simp [cond, hl, hle_m, hr_lt_br]
        · exact (h8 heq).2 j (by omega) h2 nb' hnb'

/-- What `victim_spec` gives about `idx`. -/
structure VictimSpecPost (n : ArrayNd) (claim : nd.Claim) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.victim Mem n claim = ok idx
  idx_le : idx.val ≤ 8
  found : idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧
    (nb.address = 0#u128 ∨
      (nd.Nd.is_router Mem n nb.address = ok false ∧
        (LinkEffect.placeRankValue nb).val ≤ (LinkEffect.claimMostValue claim).val))
  full : idx.val = 8 → ∀ nb ∈ n.cache.val,
    nb.address ≠ 0#u128 ∧
    (nd.Nd.is_router Mem n nb.address = ok true ∨
      (LinkEffect.claimMostValue claim).val < (LinkEffect.placeRankValue nb).val)

theorem victim_spec (n : ArrayNd) (claim : nd.Claim) :
    ∃ idx, VictimSpecPost n claim idx := by
  obtain ⟨emp, hemp_post⟩ := first_empty_spec n
  have hemp_lt := hemp_post.found
  have hemp_ne := hemp_post.none_before
  by_cases he : emp < 8#usize
  · have hlt : emp.val < 8 := by scalar_tac
    obtain ⟨nb, hnb, hz⟩ := hemp_lt hlt
    refine ⟨emp, { run := ?_, idx_le := hemp_post.idx_le, found := fun _ => ⟨nb, hnb, Or.inl hz⟩,
                   full := fun h => by omega }⟩
    unfold nd.Nd.victim
    rw [cache_len_eq, Std.bind_ok, hemp_post.run, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true he)]
  · have hemp8 : emp.val = 8 := by
      have : ¬ (emp.val < 8) := fun hc => he (by scalar_tac)
      have := hemp_post.idx_le
      omega
    have hpr6 : nd.PLACE_RANKS.val = 6 := by
      unfold nd.PLACE_RANKS; rfl
    obtain ⟨idx, hpost⟩ := victim_loop_spec n (LinkEffect.claimMostValue claim) 8 8#usize
      nd.PLACE_RANKS core.num.U64.MAX 0#usize (by decide) (by decide) (by decide)
      (fun _ => hpr6) (fun h => by scalar_tac)
    have h8 := hpost.all_miss
    refine ⟨idx, { run := ?_, idx_le := hpost.idx_le,
                   found := fun h => let ⟨nb, hget, hnr, hle⟩ := hpost.found h; ⟨nb, hget, Or.inr ⟨hnr, hle⟩⟩,
                   full := fun hidx8 nb hnb => ?_ }⟩
    · unfold nd.Nd.victim
      rw [cache_len_eq, Std.bind_ok, hemp_post.run, Std.bind_ok,
        ite_eq_right_of_eq_false _ _ (eq_false he), LinkEffect.claim_most_eq, Std.bind_ok]
      simp only [array_as_ref_eq, Std.bind_ok]
      exact hpost.run
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
      have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
      exact ⟨hemp_ne j (by omega) _ (List.getElem?_eq_getElem hj),
        (h8 hidx8).2 j (Nat.zero_le _) hj8 _ (List.getElem?_eq_getElem hj)⟩

/-- A listed router can take any unlisted cache row. The neighbour cache
has more rows than the Default Router List. -/
theorem victim_router_has_place {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {idx : Usize}
    (victim : VictimSpecPost s.nd .Router idx) : idx.val < 8 := by
  by_contra hmissing
  have atEnd : idx.val = 8 := by have := victim.idx_le; omega
  have listed (nb : nd.Neighbour6) (member : nb ∈ s.nd.cache.val) :
      nb.address ≠ 0#u128 ∧ ∃ rt ∈ s.nd.routers.val, rt.address = nb.address := by
    obtain ⟨nonzero, known | tooHigh⟩ := victim.full atEnd nb member
    · rw [is_router_spec, ok.injEq, decide_eq_true_eq] at known
      exact known
    · exfalso
      cases hf : nb.failed <;> cases hr : nb.entry.reach <;> cases hs : nb.want_ns <;>
        simp [LinkEffect.placeRankValue, LinkEffect.claimMostValue, hf, hr, hs] at tooHigh
  let peers := s.nd.cache.val.map nd.Neighbour6.address
  have distinct : peers.Nodup := by
    rw [List.nodup_iff_eq_of_getElem_eq]
    intro i j hi hj equal
    have hi' : i < s.nd.cache.val.length := by simpa [peers] using hi
    have hj' : j < s.nd.cache.val.length := by simpa [peers] using hj
    let a := s.nd.cache.val[i]'hi'
    let b := s.nd.cache.val[j]'hj'
    have presentA : a ∈ s.nd.cache.val := List.getElem_mem hi'
    have presentB : b ∈ s.nd.cache.val := List.getElem_mem hj'
    by_contra different
    apply inv.cache_nodup i j (cache_len_8 s.nd ▸ hi') (cache_len_8 s.nd ▸ hj') different a b
      (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hj')
      (listed a presentA).1 (listed b presentB).1
    simpa [peers, a, b] using equal
  have subset : peers ⊆ s.nd.routers.val.map nd.Router6.address := by
    intro addr member
    obtain ⟨nb, hnb, rfl⟩ := List.mem_map.mp member
    obtain ⟨_, rt, hrt, eqAddr⟩ := listed nb hnb
    exact List.mem_map.mpr ⟨rt, hrt, eqAddr⟩
  have length := distinct.length_le_of_subset subset
  simp [peers] at length

/-- What `dest_place_loop_spec` gives about `idx`. -/
structure DestPlaceLoopSpecPost (n : ArrayNd) (dst : U128) (at' : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.dest_place_in_loop n.dests.to_slice dst at' = ok idx
  ge : at'.val ≤ idx.val
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → ∃ d, n.dests.val[idx.val]? = some d ∧ d.destination = dst)
  before : (∀ j, at'.val ≤ j → j < idx.val → ∀ d, n.dests.val[j]? = some d → d.destination ≠ dst)

end LinkLayerNdCore
