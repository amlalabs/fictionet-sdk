import LinkLayer.Effect.Nd.DropRouter
import LinkLayer.Lemmas.Nd.Core.Query.Destinations
import LinkLayer.Lemmas.Nd.Recv.SilentAt

/-! # The router lifetime update with the advertised values installed

`withAdvertisedValues` and `router_lifetime_with_advertised_values`, used by
`router_advertised_spec`.
-/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open LinkLayerNdCore
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

variable {lm : _root_.Link.Calls.LinkMemory}

theorem drop_router_congr (n1 n2 : lm.NdState) (router : U128) (hdeq : n1.dests = n2.dests)
    {n1' : lm.NdState} (hok : nd.Nd.drop_router lm.mem n1 router = ok n1') :
    nd.Nd.drop_router lm.mem n2 router = ok { n2 with dests := n1'.dests } ∧
    n1' = { n1 with dests := n1'.dests } := by
  refine ⟨(LinkEffect.drop_router_effect lm.mem _ _ _).mpr ?_, LinkEffect.drop_router_frame lm.mem hok⟩
  cases (LinkEffect.drop_router_effect lm.mem _ _ _).mp hok with
  | none zero => rw [hdeq]; exact .none zero
  | cleared some read clear => exact .cleared some (hdeq ▸ read) clear

def withAdvertisedValues (s : lm.State) (values : lm.NdState) : lm.State :=
  { s with nd := { s.nd with
      base_reachable_ms := values.base_reachable_ms
      reachable_ms := values.reachable_ms
      retrans_ms := values.retrans_ms
      cur_hop_limit := values.cur_hop_limit
      link_mtu := values.link_mtu
      random := values.random } }

theorem lifetime_before_notice (s : lm.State) (values : lm.NdState)
    (now : U64) (router : U128) (seconds : U16) {out : lm.State}
    (run : discovery.Link.router_lifetime lm.mem s now router seconds = ok out) :
    ∃ (ready : lm.State) (changed : Bool) (deadline : Option U64),
      (do
        let reported ← if changed then discovery.Link.routers_changed lm.mem ready 1#u64 else ok ready
        match (generalizing := false) deadline with
        | none => ok reported
        | some due => Link.schedule lm.mem reported due) = ok out ∧
      discovery.Link.router_lifetime lm.mem (withAdvertisedValues s values) now router seconds = (do
        let base := withAdvertisedValues ready values
        let reported ← if changed then discovery.Link.routers_changed lm.mem base 1#u64 else ok base
        match (generalizing := false) deadline with
        | none => ok reported
        | some due => Link.schedule lm.mem reported due) ∧
      ready = { s with nd := { s.nd with routers := ready.nd.routers, dests := ready.nd.dests } } := by
  let configured := withAdvertisedValues s values
  have place : ∀ x, discovery.Link.router_place lm.mem configured x = discovery.Link.router_place lm.mem s x := by
    intro x
    rfl
  have victim : discovery.Link.router_victim lm.mem configured now = discovery.Link.router_victim lm.mem s now := by
    unfold discovery.Link.router_victim
    rw [place]
    rfl
  unfold discovery.Link.router_lifetime at run ⊢
  rw [place]
  obtain ⟨slot, placed, run⟩ := Library.bind_ok_inv run
  rw [placed, Std.bind_ok]
  by_cases zero : seconds = 0#u16
  · simp only [zero, ↓reduceIte, routers_len_eq, Std.bind_ok] at run ⊢
    by_cases found : slot < 2#usize
    · simp only [found, ↓reduceIte, link_places, bind_ok_pair] at run ⊢
      obtain ⟨updated, write, run⟩ := Library.bind_ok_inv run
      rw [show configured.nd.routers = s.nd.routers from rfl, write, Std.bind_ok]
      let removed := arrayMutBack s.nd.routers updated
      obtain ⟨nd', dropped, run⟩ := Library.bind_ok_inv run
      obtain ⟨result, spec⟩ := drop_router_spec { s.nd with routers := removed } router
      rw [spec.run, ok.injEq] at dropped
      subst nd'
      have other := drop_router_congr
        { s.nd with routers := removed } { configured.nd with routers := removed } router rfl spec.run
      rw [other.1, Std.bind_ok]
      refine ⟨{ s with nd := result }, true, none, ?_, ?_, ?_⟩
      · simp only [↓reduceIte, run, Std.bind_ok]
      · rw [other.2]
        exact (bind_pure _).symm
      · rw [other.2]
    · simp only [found, ↓reduceIte] at run ⊢
      refine ⟨s, false, none, ?_, ?_, rfl⟩
      · simpa only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] using run
      · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  · simp only [zero, ↓reduceIte, lift, Std.bind_ok] at run ⊢
    obtain ⟨lifetime, scale, run⟩ := Library.bind_ok_inv run
    rw [scale, Std.bind_ok]
    obtain ⟨due, deadline, run⟩ := Library.bind_ok_inv run
    rw [deadline, Std.bind_ok, routers_len_eq, Std.bind_ok]
    rw [routers_len_eq, Std.bind_ok] at run
    let entry : nd.Router6 := { address := router, since := now, lifetime_ms := lifetime, «until» := due }
    by_cases added : slot = 2#usize
    · simp only [added, ↓reduceIte] at run ⊢
      rw [victim]
      obtain ⟨chosen, picked, run⟩ := Library.bind_ok_inv run
      rw [picked, Std.bind_ok]
      by_cases full : chosen = 2#usize
      · simp only [full, ↓reduceIte] at run ⊢
        refine ⟨s, false, none, ?_, ?_, rfl⟩
        · simpa only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] using run
        · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
      · simp only [full, ↓reduceIte, link_places, Std.bind_ok] at run ⊢
        rw [show configured.nd.routers = s.nd.routers from rfl]
        obtain ⟨evicted, fetched, run⟩ := Library.bind_ok_inv run
        rw [fetched, Std.bind_ok]
        obtain ⟨nd', dropped, run⟩ := Library.bind_ok_inv run
        obtain ⟨configuredNd, droppedOther, sameOld, sameNew⟩ :
            ∃ configuredNd,
              (if evicted.address != 0#u128 then nd.Nd.drop_router lm.mem configured.nd evicted.address
                else ok configured.nd) = ok configuredNd ∧
              nd' = { s.nd with dests := nd'.dests } ∧
              configuredNd = { configured.nd with dests := nd'.dests } := by
          split at dropped
          · obtain ⟨other, old⟩ := drop_router_congr s.nd configured.nd evicted.address rfl dropped
            exact ⟨_, by rwa [ite_eq_left (by assumption)], old, rfl⟩
          · rw [ok.injEq] at dropped
            subst nd'
            refine ⟨configured.nd, ?_, rfl, rfl⟩
            rw [ite_eq_right (by assumption)]
        rw [droppedOther, Std.bind_ok]
        simp only [uncurry_apply_pair] at run ⊢
        have sameRouters : configuredNd.routers = nd'.routers := by
          rw [sameOld, sameNew]
          rfl
        rw [sameRouters]
        obtain ⟨⟨old, put⟩, indexed, run⟩ := Library.bind_ok_inv run
        rw [indexed, Std.bind_ok, uncurry_apply_pair]
        simp only [uncurry_apply_pair] at run
        let table := arrayMutBack nd'.routers (put entry)
        refine ⟨{ s with nd := { nd' with routers := table } }, true, some due, ?_, ?_, ?_⟩
        · exact run
        · dsimp only [table, entry]
          rw [sameOld, sameNew]
          rfl
        · rw [sameOld]
    · simp only [added, ↓reduceIte, link_places, bind_ok_pair] at run ⊢
      rw [show configured.nd.routers = s.nd.routers from rfl]
      obtain ⟨⟨old, put⟩, indexed, run⟩ := Library.bind_ok_inv run
      rw [indexed, Std.bind_ok, uncurry_apply_pair]
      simp only [uncurry_apply_pair, Std.bind_ok] at run
      let table := arrayMutBack s.nd.routers (put entry)
      refine ⟨{ s with nd := { s.nd with routers := table } }, false, some due, ?_, ?_, rfl⟩
      · simpa only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] using run
      · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
        rfl

theorem router_lifetime_with_advertised_values (s : lm.State) (values : lm.NdState)
    (now : U64) (router : U128) (seconds : U16) {original : lm.State}
    (head : s.owed_up_start.val < s.owed_up.val.length) (length : s.owed_up_len.val ≤ s.owed_up.val.length)
    (limit : s.upward_notices.val ≤ s.owed_up.val.length) (next : s.nd.router_next.val < 2)
    (run : discovery.Link.router_lifetime lm.mem s now router seconds = ok original) :
    ∃ out, discovery.Link.router_lifetime lm.mem (withAdvertisedValues s values) now router seconds = ok out ∧
      out = { withAdvertisedValues original values with owed_up := out.owed_up, owed_up_len := out.owed_up_len } ∧
      out.owed_up_len = original.owed_up_len ∧
      (ringElems out.owed_up.val out.owed_up_start.val out.owed_up_len.val out.owed_up.val.length).map readOwedUp =
        (ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length).map readOwedUp ++
          (if s.owed_up_len.val < original.owed_up_len.val then [.parameters (readParameters
            { link_mtu := values.link_mtu, cur_hop_limit := values.cur_hop_limit,
              router := selectedRouter original.nd })] else []) := by
  obtain ⟨ready, changed, deadline, originalRun, configuredRun, readyFrame⟩ :=
    lifetime_before_notice s values now router seconds run
  let finish (x : lm.State) := { x with due := match (generalizing := false) deadline with
    | none => x.due
    | some due => if due < x.due then due else x.due }
  have finishes (x : lm.State) : (match (generalizing := false) deadline with
    | none => ok x
    | some due => Link.schedule lm.mem x due) = ok (finish x) := by
    cases deadline with
    | none => rfl
    | some due => exact schedule_spec x due
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, finishes, ok.injEq] at originalRun
    subst original
    refine ⟨finish (withAdvertisedValues ready values), ?_, rfl, rfl, ?_⟩
    · simpa only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, finishes] using configuredRun
    · rw [readyFrame]
      simp [finish, withAdvertisedValues]
  | true =>
    let configured := withAdvertisedValues ready values
    have selection : selectedRouter configured.nd = selectedRouter ready.nd := rfl
    obtain ⟨old, oldPost⟩ := routers_changed_spec ready 1#u64
      (by rw [readyFrame]; exact head) (by rw [readyFrame]; exact length) (by rw [readyFrame]; exact limit)
      (by rw [readyFrame]; exact next)
    obtain ⟨new, newPost⟩ := routers_changed_spec configured 1#u64
      (by change ready.owed_up_start.val < ready.owed_up.val.length; rw [readyFrame]; exact head)
      (by change ready.owed_up_len.val ≤ ready.owed_up.val.length; rw [readyFrame]; exact length)
      (by change ready.upward_notices.val ≤ ready.owed_up.val.length; rw [readyFrame]; exact limit)
      (by change ready.nd.router_next.val < 2; rw [readyFrame]; exact next)
    simp only [↓reduceIte, oldPost.run, Std.bind_ok, finishes, ok.injEq] at originalRun
    subst original
    have told : new.nd.router_told = old.nd.router_told := by
      rw [newPost.router_told, oldPost.router_told, selection]
      rfl
    have sameDue : new.due = old.due := by
      have h1 := congrArg Link.due newPost.frame
      have h2 := congrArg Link.due oldPost.frame
      exact h1.trans h2.symm
    have modelOld := oldPost.ring
    have modelNew := newPost.ring
    rw [selection] at modelNew
    let readBefore (x : lm.State) :=
      (ringElems x.owed_up.val x.owed_up_start.val x.owed_up_len.val x.owed_up.val.length).map readOwedUp
    have hOld : readBefore old = _ := modelOld
    have hNew : readBefore new = _ := modelNew
    have sameLengths : new.owed_up_len = old.owed_up_len := by
      apply UScalar.eq_of_val_eq
      have h1 := congrArg List.length hNew
      have h2 := congrArg List.length hOld
      dsimp only [readBefore] at h1 h2
      by_cases reports : selectedRouter ready.nd ≠ ready.nd.router_told
      · by_cases room : ready.owed_up_len.val < ready.upward_notices.val
        · have full : ¬ ready.upward_notices.val ≤ ready.owed_up_len.val := by omega
          simp [configured, withAdvertisedValues, _root_.Link.Calls.pushOwedUp, ringElems, reports, full] at h1 h2
          omega
        · have full : ready.upward_notices.val ≤ ready.owed_up_len.val := by omega
          simp [configured, withAdvertisedValues, _root_.Link.Calls.pushOwedUp, ringElems, full] at h1 h2
          omega
      · simp [configured, withAdvertisedValues, _root_.Link.Calls.pushOwedUp, ringElems, reports] at h1 h2
        omega
    refine ⟨finish new, ?_, ?_, sameLengths, ?_⟩
    · have native : discovery.Link.routers_changed lm.mem (withAdvertisedValues ready values) 1#u64 = ok new :=
        newPost.run
      simpa only [↓reduceIte, native, Std.bind_ok, finishes] using configuredRun
    · have frameNew := newPost.frame
      have frameOld := oldPost.frame
      have beforeFinish : new = { withAdvertisedValues old values with
          owed_up := new.owed_up
          owed_up_len := new.owed_up_len } := by
        generalize new.owed_up = ring at frameNew ⊢
        generalize new.owed_up_len = len at frameNew ⊢
        rw [frameNew, frameOld, told]
        rfl
      conv_lhs => rw [beforeFinish]
      rfl
    · have selected : selectedRouter (finish old).nd = selectedRouter ready.nd := by
        rw [oldPost.frame]
        rfl
      rw [selected]
      change readBefore new = readBefore s ++ _
      have sameSource : readBefore ready = readBefore s := by rw [readyFrame]
      have sourceLen : ready.owed_up_len.val = s.owed_up_len.val := by rw [readyFrame]
      have capEq : ready.upward_notices.val = s.upward_notices.val := by rw [readyFrame]
      have beforeLen : (readBefore s).length = s.owed_up_len.val := by simp [readBefore, ringElems]
      have oldLen := congrArg List.length hOld
      change readBefore new = readBefore s ++ (if s.owed_up_len.val < old.owed_up_len.val then _ else [])
      rw [hNew]
      change _root_.Link.Calls.pushOwedUp (some ready.upward_notices.val) (readBefore ready)
        (if selectedRouter ready.nd ≠ ready.nd.router_told then [.parameters (readParameters
          { link_mtu := values.link_mtu, cur_hop_limit := values.cur_hop_limit, router := selectedRouter ready.nd })] else []) = _
      rw [sameSource, capEq]
      by_cases reports : selectedRouter ready.nd ≠ ready.nd.router_told
      · rw [ite_eq_left reports]
        by_cases room : ready.owed_up_len.val < ready.upward_notices.val
        · have full : ¬ ready.upward_notices.val ≤ ready.owed_up_len.val := by omega
          have grows : s.owed_up_len.val < old.owed_up_len.val := by
            simp [readBefore, _root_.Link.Calls.pushOwedUp, ringElems, reports, full] at oldLen
            omega
          have enough : ¬ s.upward_notices.val ≤ s.owed_up_len.val := by omega
          simp only [_root_.Link.Calls.pushOwedUp, Option.any_some, beforeLen, decide_eq_false enough,
            Bool.false_eq_true, ↓reduceIte, ite_eq_left grows]
        · have full : ready.upward_notices.val ≤ ready.owed_up_len.val := by omega
          have noGrowth : ¬ s.owed_up_len.val < old.owed_up_len.val := by
            simp [readBefore, _root_.Link.Calls.pushOwedUp, ringElems, full] at oldLen
            omega
          have fullSource : s.upward_notices.val ≤ s.owed_up_len.val := by omega
          simp only [_root_.Link.Calls.pushOwedUp, Option.any_some, beforeLen, decide_eq_true fullSource,
            ↓reduceIte, ite_eq_right noGrowth, List.append_nil]
      · have noGrowth : ¬ s.owed_up_len.val < old.owed_up_len.val := by
          have afterLen : (readBefore old).length = old.owed_up_len.val := by
            simp [readBefore, ringElems]
          rw [afterLen] at oldLen
          simp [ringElems, reports] at oldLen
          omega
        rw [ite_eq_right reports, ite_eq_right noGrowth, _root_.Link.Calls.pushOwedUp_nil, List.append_nil]

end LinkLayerNdRecv
