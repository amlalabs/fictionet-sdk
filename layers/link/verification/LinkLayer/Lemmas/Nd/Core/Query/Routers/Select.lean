import LinkLayer.Effect.Discovery.Parameters
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Schedule

/-! # Neighbor Discovery active-count, empty-slot, and default-router selection proofs -/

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
  · exact LinkEffect.parameters_run Mem (default_router_eq _ inv.router_next.2)
  · rw [readParameters_eq, inv.vars_eq]
    rfl


end LinkLayerNdCore
