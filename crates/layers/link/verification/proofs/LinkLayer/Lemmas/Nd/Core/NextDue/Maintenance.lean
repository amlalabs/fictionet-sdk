import LinkLayer.Lemmas.Nd.Core.NextDue.Scheduling
import LinkLayer.Effect.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer

/-- Pure spec for `discovery.Link.found_duplicate` (marks `own[at']` as `Duplicate` with
`deadline = U64.MAX`, increments `generation` with `wrapping_add`, pushes `AddressReport.Duplicate`, and takes
the next deadline of what is left). -/
theorem found_duplicate_spec (s : lm.State) (at' : Usize) (o : nd.Own)
    (hat : at'.val < 4) (ho : s.nd.own.val[at'.val]? = some o) (small : s.nd.own_len.val ≤ 4)
    (hup_st : s.owed_up_start.val < s.owed_up.val.length) (hup_len : s.owed_up_len.val ≤ s.owed_up.val.length)
    (hcap : s.upward_notices.val ≤ s.owed_up.val.length) :
    ∃ s', FoundDuplicateSpecPost s at' o s' := by
  have hat_len : at'.val < s.nd.own.val.length := by rw [own_len_4]; exact hat
  obtain ⟨o0, ho0, ho0v⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice]; exact hat))
  have ho0_eq : o0 = o := by
    have h := List.getElem?_eq_getElem hat_len; rw [ho] at h
    simp only [Array.val_to_slice] at ho0v; rw [ho0v]; exact Option.some.inj h.symm
  obtain ⟨⟨o1, back1⟩, hmut1, ho1v, hback1⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice]; exact hat))
  have ho1_eq : o1 = o := by
    simp only [Array.val_to_slice] at ho0v ho1v; rw [ho1v, ← ho0v, ho0_eq]
  rw [ho0_eq] at ho0
  rw [ho1_eq] at hmut1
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
  let s0 : lm.State := { s with nd := { s.nd with own := t1, generation := core.num.U64.wrapping_add s.nd.generation 1#u64 } }
  obtain ⟨_, s', owe_post⟩ :=
    owe_up_any_spec s0 (OwedUp.Address (.Duplicate o.address false)) hup_st hup_len hcap
  have hs' := owe_post.run
  have hs'_eq := owe_post.frame
  obtain ⟨due, next, bound, -⟩ := next_due_spec s' (by rw [hs'_eq]; exact small)
  refine ⟨{ s' with due }, { run := ?_, frame := ?_, bound, own_set := ?_, len_le := owe_post.len_le, ring := owe_post.ring,
                             places := owe_post.places }⟩
  · unfold discovery.Link.found_duplicate
    rw [mem_own_ref, Std.bind_ok, ho0, Std.bind_ok, mem_own_mut, array_as_mut_eq, Std.bind_ok]
    change (do
      let (o1, index_mut_back) ← s.nd.own.to_slice.index_mut_usize at'
      let s2 := index_mut_back { o1 with state := .Duplicate }
      let t_ := arrayMutBack s.nd.own s2
      let (s3, as_mut_back1) ← lm.mem.coreconvertAsMutSelf_OwnSliceOwnInst.as_mut t_
      let (o2, index_mut_back1) ← s3.index_mut_usize at'
      let g ← lift (core.num.U64.wrapping_add s.nd.generation 1#u64)
      let s4 := index_mut_back1 { o2 with deadline := core.num.U64.MAX }
      let t1_ := as_mut_back1 s4
      let (_, self1) ← Link.owe_up lm.mem { s with nd := { s.nd with own := t1_, generation := g } } (OwedUp.Address (.Duplicate o.address false))
      let due ← discovery.Link.next_due lm.mem self1
      ok { self1 with due }) = ok { s' with due }
    rw [hmut1, Std.bind_ok]
    change (do
      let (s3, as_mut_back1) ← lm.mem.coreconvertAsMutSelf_OwnSliceOwnInst.as_mut t
      let (o2, index_mut_back1) ← s3.index_mut_usize at'
      let g ← lift (core.num.U64.wrapping_add s.nd.generation 1#u64)
      let s4 := index_mut_back1 { o2 with deadline := core.num.U64.MAX }
      let t1_ := as_mut_back1 s4
      let (_, self1) ← Link.owe_up lm.mem { s with nd := { s.nd with own := t1_, generation := g } } (OwedUp.Address (.Duplicate o.address false))
      let due ← discovery.Link.next_due lm.mem self1
      ok { self1 with due }) = ok { s' with due }
    rw [mem_own_mut, array_as_mut_eq, Std.bind_ok]
    change (do
      let (o2, index_mut_back1) ← t.to_slice.index_mut_usize at'
      let g ← lift (core.num.U64.wrapping_add s.nd.generation 1#u64)
      let s4 := index_mut_back1 { o2 with deadline := core.num.U64.MAX }
      let t1_ := arrayMutBack t s4
      let (_, self1) ← Link.owe_up lm.mem { s with nd := { s.nd with own := t1_, generation := g } } (OwedUp.Address (.Duplicate o.address false))
      let due ← discovery.Link.next_due lm.mem self1
      ok { self1 with due }) = ok { s' with due }
    rw [hmut2, Std.bind_ok]; simp only [lift, Std.bind_ok]
    change (do let (_, self1) ← Link.owe_up lm.mem s0 (OwedUp.Address (.Duplicate o.address false))
               let due ← discovery.Link.next_due lm.mem self1
               ok { self1 with due }) = ok { s' with due }
    rw [hs', Std.bind_ok, uncurry_apply_pair, next, Std.bind_ok]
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
    rw [hdlv, Library.u64_saturating_add_val]; unfold activeAt; omega
  | Never =>
    by_cases h0 : o.dad.sent = 0#u32
    · have h0v : o.dad.sent.val = 0 := by rw [h0]; rfl
      simp only [h0, ↓reduceIte]
      exact ⟨o.deadline, rfl, rfl⟩
    · have h0v : o.dad.sent.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
      simp only [h0, ↓reduceIte, h0v, lift, Std.bind_ok]
      obtain ⟨dl, hdl, hdlv, -⟩ := active_at_val (core.num.U64.saturating_add o.last retrans_ms)
      refine ⟨dl, hdl, ?_⟩
      rw [hdlv, Library.u64_saturating_add_val]; unfold activeAt; omega

theorem refresh_deadlines_loop0_spec (retrans_ms : U64) (own_len : Usize) (hlen : own_len.val ≤ 4) :
    ∀ (k : Nat) (arr : Std.Array nd.Own 4#usize) (at' : Usize),
      own_len.val - at'.val = k → at'.val ≤ own_len.val →
      ∃ arr', discovery.Link.refresh_deadlines_loop0 lm.mem arr retrans_ms own_len at' = ok arr' ∧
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
    simp only [link_places, Std.bind_ok]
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
        rw [hmut1, bind_pair_ok_nd, hat1, Std.bind_ok]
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
      simp only [Std.bind_ok, hat1]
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
    ∀ (k : Nat) (arr : lm.Neighbours6) (place : Usize),
      arr.val.length - place.val = k → place.val ≤ arr.val.length →
      ∃ arr', discovery.Link.refresh_deadlines_loop1 lm.mem arr retrans_ms reachable_ms arr.to_slice.len place = ok arr' ∧
        arr'.val.length = arr.val.length ∧
        ∀ j < arr.val.length, ∀ n, arr.val[j]? = some n →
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
    have hnot : ¬ (place < arr.to_slice.len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨arr, rfl, rfl, fun j hj n hn => ⟨n, hn, rfl, fun h => by omega, fun _ => rfl⟩⟩
  | succ k ih =>
    intro arr place hk hle
    rw [discovery.Link.refresh_deadlines_loop1.eq_1]
    have hlt : place < arr.to_slice.len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    simp only [link_places, Std.bind_ok]
    have hpl8 : place.val < arr.val.length := by omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec arr.to_slice place (by simp [Slice.length, link_places]; omega))
    rw [hn, Std.bind_ok]
    have hget : arr.val[place.val]? = some n := by
      rw [List.getElem?_eq_getElem hpl8]; simp only [cache_slice_val] at hnv; rw [hnv]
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
          dsimp only; rw [hdlv, Library.u64_saturating_add_val]; unfold activeAt; have := u64_max_nat; omega
        | Delay =>
          obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add n.since nd.DELAY_FIRST_PROBE_TIME_MS)
          refine ⟨dl, by simp [lift, hdl], ?_⟩
          dsimp only; rw [hdlv, Library.u64_saturating_add_val]; unfold activeAt
          have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [LinkEffect.delay_first_probe_time_ms_eq]
          have := u64_max_nat; omega
        | Incomplete | Probe =>
          cases hwn : n.want_ns with
          | Nothing =>
            obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add n.since retrans_ms)
            refine ⟨dl, by simp [lift, hdl], ?_⟩
            dsimp only; rw [hdlv, Library.u64_saturating_add_val]; unfold activeAt; have := u64_max_nat; omega
          | Multicast | Unicast =>
            exact ⟨core.num.U64.MAX, by simp, u64_max_val⟩
      obtain ⟨dl, hdl_eq, hdl_val⟩ := hdl
      obtain ⟨⟨n1, back1⟩, hmut1, hn1v, hback1⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec arr.to_slice place (by simp [Slice.length, link_places]; omega))
      have hn1_eq : n1 = n := by simp only [cache_slice_val] at hnv hn1v; rw [hn1v, ← hnv]
      let arr1 : lm.Neighbours6 := arr.back (back1 { n1 with deadline := dl })
      have harr1_val : arr1.val = arr.val.set place.val { n with deadline := dl } := by
        have hb : (back1 { n1 with deadline := dl }).val = arr.val.set place.val { n1 with deadline := dl } := by
          rw [hback1, slice_set_val, cache_slice_val]
        exact (Neighbours6.back_val arr _ (by rw [hb, List.length_set])).trans (by rw [hb, hn1_eq])
      have size1 : arr1.val.length = arr.val.length := by rw [harr1_val, List.length_set]
      have lenEq : arr1.to_slice.len = arr.to_slice.len := UScalar.eq_of_val_eq (by simpa using size1)
      obtain ⟨arr', harr', size', hgets⟩ := ih arr1 p1 (by omega) (by omega)
      refine ⟨arr', ?_, size'.trans size1, fun j hj m hm => ?_⟩
      · refine (congrArg (· >>= _) hdl_eq).trans ((Std.bind_ok _ _).trans ?_)
        simp only [link_places, uncurry_apply_pair, hmut1, hp1, Std.bind_ok]
        rw [lenEq] at harr'
        exact harr'
      · by_cases hjeq : j = place.val
        · subst hjeq
          rw [hget] at hm; have hmn : m = n := Option.some.inj hm.symm; subst m
          have hm1 : arr1.val[place.val]? = some { n with deadline := dl } := by
            rw [harr1_val, List.getElem?_set_self hpl8]
          obtain ⟨m', hm', hm'_eq, _, hm'_id⟩ := hgets place.val (by rw [size1]; exact hj) { n with deadline := dl } hm1
          have hmeq : m' = { n with deadline := dl } := hm'_id (by omega)
          subst m'
          exact ⟨{ n with deadline := dl }, hm', rfl, fun _ => hdl_val, fun h => absurd ⟨le_refl _, normal.1, normal.2⟩ h⟩
        · have hm1 : arr1.val[j]? = some m := by rw [harr1_val, List.getElem?_set_ne (Ne.symm hjeq), hm]
          obtain ⟨m', hm', hm'_eq, hupd, hkeep⟩ := hgets j (by rw [size1]; exact hj) m hm1
          exact ⟨m', hm', hm'_eq, fun ⟨hge, hnz, live⟩ => hupd ⟨by omega, hnz, live⟩,
            fun hnot => hkeep (fun ⟨hge, hnz, live⟩ => hnot ⟨by omega, hnz, live⟩)⟩
    · have guard : ¬ (((n.address != 0#u128) && decide (¬ n.failed = true)) = true) := by simpa using normal
      rw [ite_eq_right_of_eq_false _ _ (eq_false guard), hp1, Std.bind_ok]
      obtain ⟨arr', harr', size', hgets⟩ := ih arr p1 (by omega) (by omega)
      refine ⟨arr', harr', size', fun j hj m hm => ?_⟩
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
theorem refresh_deadlines_spec (s : lm.State) (hown : s.nd.own_len.val ≤ 4) :
    ∃ s', RefreshDeadlinesSpecPost s s' := by
  obtain ⟨own', hown', hown'_gets⟩ :=
    refresh_deadlines_loop0_spec s.nd.retrans_ms s.nd.own_len hown s.nd.own_len.val s.nd.own 0#usize (by simp) (Nat.zero_le _)
  obtain ⟨cache', hcache', size, hcache'_gets⟩ :=
    refresh_deadlines_loop1_spec s.nd.retrans_ms s.nd.reachable_ms s.nd.cache.val.length s.nd.cache 0#usize (by simp) (by simp)
  refine ⟨{ s with nd := { s.nd with own := own', cache := cache' } },
    { run := ?_, frame := rfl, cache_size := size, own_deadlines := ?_, cache_deadlines := ?_ }⟩
  · unfold discovery.Link.refresh_deadlines
    rw [hown', Std.bind_ok, cache_len_eq, Std.bind_ok, hcache', Std.bind_ok]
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
theorem refresh_deadlines_cooldown {s s' : lm.State} {before after : _root_.Link.Calls.NdState}
    (hown : s.nd.own_len.val ≤ 4) (run : discovery.Link.refresh_deadlines lm.mem s = ok s')
    (inv : NdCooldownInv s.nd.cache.val s.now.val before)
    (kept : after.failedUntil = before.failedUntil) :
    NdCooldownInv s'.nd.cache.val s'.now.val after := by
  obtain ⟨refresh, refresh_deadlines_post⟩ := refresh_deadlines_spec s hown
  have hrun := refresh_deadlines_post.run
  have hframe := refresh_deadlines_post.frame
  have hcache := refresh_deadlines_post.cache_deadlines
  rw [run, ok.injEq] at hrun
  subst refresh
  have hclock : s'.now = s.now := by rw [hframe]
  rw [hclock]
  intro address valid deadline live
  rw [kept, inv address valid deadline live]
  constructor
  · rintro ⟨row, member, same, failed, time⟩
    obtain ⟨i, inside, hrow⟩ := List.getElem_of_mem member
    have hi : i < s.nd.cache.val.length := by simpa using inside
    obtain ⟨row', hrow', _, _, skip⟩ :=
      hcache i hi row (List.getElem?_eq_some_iff.mpr ⟨inside, hrow⟩)
    have exactRow := skip (Or.inr failed)
    rw [exactRow] at hrow'
    exact ⟨row, List.mem_of_getElem? hrow', same, failed, time⟩
  · rintro ⟨row', member, same, failed, time⟩
    obtain ⟨i, inside, hrow'⟩ := List.getElem_of_mem member
    have hi : i < s.nd.cache.val.length := refresh_deadlines_post.cache_size ▸ inside
    let row := s.nd.cache.val[i]
    have hrow : s.nd.cache.val[i]? = some row := List.getElem?_eq_getElem hi
    obtain ⟨row'', hrow'', changes, _, skip⟩ := hcache i hi row hrow
    have eq : row'' = row' := Option.some.inj (hrow''.symm.trans
      (List.getElem?_eq_some_iff.mpr ⟨inside, hrow'⟩))
    subst row''
    have sameFlag := congrArg (fun n : nd.Neighbour6 => n.failed) changes
    change row'.failed = row.failed at sameFlag
    have oldFailed : row.failed = true := sameFlag.symm.trans failed
    have exactRow := skip (Or.inr oldFailed)
    exact ⟨row, List.mem_of_getElem? hrow, exactRow ▸ same, oldFailed, exactRow ▸ time⟩

/-- What `router_place_loop_spec` gives about `idx`. -/
structure RouterPlaceLoopSpecPost (sl : Slice nd.Router6) (router : U128) (at' : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : discovery.Link.router_place_loop router sl at' = ok idx
  ge : at'.val ≤ idx.val
  le : idx.val ≤ 2
  found : (idx.val < 2 → ∃ r, sl.val[idx.val]? = some r ∧ r.address = router)
  skipped : (∀ j, at'.val ≤ j → j < idx.val → ∀ r, sl.val[j]? = some r → r.address ≠ router)

theorem router_place_loop_spec (sl : Slice nd.Router6) (router : U128) (hlen : sl.val.length = 2) :
    ∀ (k : Nat) (at' : Usize), 2 - at'.val = k → at'.val ≤ 2 →
      ∃ idx, RouterPlaceLoopSpecPost sl router at' idx := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    have hsl : sl.len = 2#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, hlen]
    have hnot : ¬ (at' < 2#usize) := by scalar_tac
    have h2v : (2#usize).val = 2 := rfl
    exact ⟨2#usize, { run := (by rw [discovery.Link.router_place_loop.eq_1, hsl, ite_eq_right_of_eq_false _ _ (eq_false hnot)]),
                      ge := by omega, le := by omega, found := fun h => by omega, skipped := fun j h1 h2 => by omega }⟩
  | succ k ih =>
    intro at' hk hle
    have hsl : sl.len = 2#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, hlen]
    have hlt : at' < 2#usize := by scalar_tac
    have hat2 : at'.val < sl.val.length := by omega
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl at' (by simp [Slice.length]; omega))
    have hget : sl.val[at'.val]? = some r := by rw [List.getElem?_eq_getElem hat2, hrv]
    by_cases heq : r.address = router
    · exact ⟨at', { run := (by rw [discovery.Link.router_place_loop.eq_1, hsl, ite_eq_left_of_eq_true _ _ (eq_true hlt),
                        hr, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true heq)]),
                    ge := le_refl _, le := hle, found := fun _ => ⟨r, hget, heq⟩, skipped := fun j h1 h2 => by omega }⟩
    · have h1v : (1#usize).val = 1 := rfl
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      have hat1e : at1.val = at'.val + 1 := by rw [hat1v, h1v]
      obtain ⟨idx, idx_post⟩ := ih at1 (by omega) (by omega)
      have h1 := idx_post.ge
      have h4 := idx_post.skipped
      refine ⟨idx, { run := ?_, ge := by omega, le := idx_post.le, found := idx_post.found,
                     skipped := fun j hj1 hj2 r' hr' => ?_ }⟩
      · rw [discovery.Link.router_place_loop.eq_1, hsl, ite_eq_left_of_eq_true _ _ (eq_true hlt),
          hr, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false heq), hat1, Std.bind_ok, idx_post.run]
      by_cases hj : j = at'.val
      · subst hj; rw [hget] at hr'; cases hr'; exact heq
      · exact h4 j (by omega) hj2 r' hr'

end LinkLayerNdCore
