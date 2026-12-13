import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Recv.Advertised
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.Lift
import LinkLayer.Lemmas.Nd.Recv.OweNd
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Record.Clause.Calls
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Effect.Discovery.RouterAdvertised
import LinkLayer.Lemmas.Nd.Recv.AdvertisedTime
import LinkLayer.Inv.State.DeferredNowFresh

/-! # Link layer Neighbor Discovery receive path

This file: `router_advertised_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open LinkLayerNdCore
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

theorem drop_router_congr (n1 n2 : ArrayNd) (router : U128) (hdeq : n1.dests = n2.dests)
    {n1' : ArrayNd} (hok : nd.Nd.drop_router Mem n1 router = ok n1') :
    nd.Nd.drop_router Mem n2 router = ok { n2 with dests := n1'.dests } ∧
    n1' = { n1 with dests := n1'.dests } := by
  unfold nd.Nd.drop_router at hok ⊢
  by_cases h0 : router = 0#u128
  · simp only [h0, ↓reduceIte, ok.injEq] at hok ⊢
    subst hok
    exact ⟨by cases n2; simp [hdeq], rfl⟩
  · simp only [h0, ↓reduceIte, array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair] at hok ⊢
    cases hloop : nd.Nd.drop_router_loop router 0#usize n1.dests.to_slice with
    | div => simp [hloop] at hok
    | vis _ _ => simp [hloop] at hok
    | ret d1 =>
      rw [hloop, Std.bind_ok, ok.injEq] at hok
      subst hok
      rw [← hdeq, hloop, Std.bind_ok]
      exact ⟨rfl, rfl⟩

private def withAdvertisedValues (s : ArrayLink) (values : ArrayNd) : ArrayLink :=
  { s with nd := { s.nd with
      base_reachable_ms := values.base_reachable_ms
      reachable_ms := values.reachable_ms
      retrans_ms := values.retrans_ms
      cur_hop_limit := values.cur_hop_limit
      link_mtu := values.link_mtu
      random := values.random } }

private theorem lifetime_before_notice (s : ArrayLink) (values : ArrayNd)
    (now : U64) (router : U128) (seconds : U16) {out : ArrayLink}
    (run : discovery.Link.router_lifetime Mem s now router seconds = ok out) :
    ∃ (ready : ArrayLink) (changed : Bool) (deadline : Option U64),
      (do
        let reported ← if changed then discovery.Link.routers_changed Mem ready 1#u64 else ok ready
        match (generalizing := false) deadline with
        | none => ok reported
        | some due => Link.schedule Mem reported due) = ok out ∧
      discovery.Link.router_lifetime Mem (withAdvertisedValues s values) now router seconds = (do
        let base := withAdvertisedValues ready values
        let reported ← if changed then discovery.Link.routers_changed Mem base 1#u64 else ok base
        match (generalizing := false) deadline with
        | none => ok reported
        | some due => Link.schedule Mem reported due) ∧
      ready = { s with nd := { s.nd with routers := ready.nd.routers, dests := ready.nd.dests } } := by
  let configured := withAdvertisedValues s values
  have place : ∀ x, discovery.Link.router_place Mem configured x = discovery.Link.router_place Mem s x := by
    intro x
    rfl
  have victim : discovery.Link.router_victim Mem configured now = discovery.Link.router_victim Mem s now := by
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
    · simp only [found, ↓reduceIte, array_as_mut_eq, bind_ok_pair] at run ⊢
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
      · simp only [full, ↓reduceIte, array_as_ref_eq, Std.bind_ok] at run ⊢
        rw [show configured.nd.routers = s.nd.routers from rfl]
        obtain ⟨evicted, fetched, run⟩ := Library.bind_ok_inv run
        rw [fetched, Std.bind_ok]
        obtain ⟨nd', dropped, run⟩ := Library.bind_ok_inv run
        obtain ⟨configuredNd, droppedOther, sameOld, sameNew⟩ :
            ∃ configuredNd,
              (if evicted.address != 0#u128 then nd.Nd.drop_router Mem configured.nd evicted.address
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
        simp only [array_as_mut_eq, bind_ok_pair] at run ⊢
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
    · simp only [added, ↓reduceIte, array_as_mut_eq, bind_ok_pair] at run ⊢
      rw [show configured.nd.routers = s.nd.routers from rfl]
      obtain ⟨⟨old, put⟩, indexed, run⟩ := Library.bind_ok_inv run
      rw [indexed, Std.bind_ok, uncurry_apply_pair]
      simp only [uncurry_apply_pair, Std.bind_ok] at run
      let table := arrayMutBack s.nd.routers (put entry)
      refine ⟨{ s with nd := { s.nd with routers := table } }, false, some due, ?_, ?_, rfl⟩
      · simpa only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] using run
      · simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
        rfl

private theorem router_lifetime_with_advertised_values (s : ArrayLink) (values : ArrayNd)
    (now : U64) (router : U128) (seconds : U16) {original : ArrayLink}
    (head : s.owed_up_start.val < 32) (length : s.owed_up_len.val ≤ 32)
    (limit : s.upward_notices.val ≤ 32) (next : s.nd.router_next.val < 2)
    (run : discovery.Link.router_lifetime Mem s now router seconds = ok original) :
    ∃ out, discovery.Link.router_lifetime Mem (withAdvertisedValues s values) now router seconds = ok out ∧
      out = { withAdvertisedValues original values with owed_up := out.owed_up, owed_up_len := out.owed_up_len } ∧
      out.owed_up_len = original.owed_up_len ∧
      (ringElems out.owed_up.val out.owed_up_start.val out.owed_up_len.val 32).map readOwedUp =
        (ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp ++
          (if s.owed_up_len.val < original.owed_up_len.val then [.parameters (readParameters
            { link_mtu := values.link_mtu, cur_hop_limit := values.cur_hop_limit,
              router := selectedRouter original.nd })] else []) := by
  obtain ⟨ready, changed, deadline, originalRun, configuredRun, readyFrame⟩ :=
    lifetime_before_notice s values now router seconds run
  let finish (x : ArrayLink) := { x with due := match (generalizing := false) deadline with
    | none => x.due
    | some due => if due < x.due then due else x.due }
  have finishes (x : ArrayLink) : (match (generalizing := false) deadline with
    | none => ok x
    | some due => Link.schedule Mem x due) = ok (finish x) := by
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
      (by change ready.owed_up_start.val < 32; rw [readyFrame]; exact head)
      (by change ready.owed_up_len.val ≤ 32; rw [readyFrame]; exact length)
      (by change ready.upward_notices.val ≤ 32; rw [readyFrame]; exact limit)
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
    let readBefore (x : ArrayLink) :=
      (ringElems x.owed_up.val x.owed_up_start.val x.owed_up_len.val 32).map readOwedUp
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
    · have native : discovery.Link.routers_changed Mem (withAdvertisedValues ready values) 1#u64 = ok new :=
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


open _root_.Link.Calls in
private theorem ra_notice (n : NdState) (selected : Option Link.Nd.Ip6) (cap : Nat)
    (changed listed : Prop) [Decidable changed] [Decidable listed]
    (len : Nat) (told : Option Link.Nd.Ip6)
    (hLen : len = if (listed ∧ selected ≠ n.routerTold) ∧ n.owedUp.length < cap then
      n.owedUp.length + 1 else n.owedUp.length)
    (hTold : told = if (listed ∧ selected ≠ n.routerTold) ∧ n.owedUp.length < cap then
      selected else n.routerTold) :
    let message := .parameters (n.vars.parameters selected)
    let extra := if n.owedUp.length < len then [message] else []
    let report := changed ∧ told = n.routerTold
    { n with
      owedUp := pushOwedUp (some cap) (n.owedUp ++ extra) (if report then [message] else [])
      routerTold := if report ∧ len < cap then selected else told } =
      if changed ∨ (listed ∧ selected ≠ n.routerTold) then n.tell (some cap) selected else n := by
  by_cases requested : listed ∧ selected ≠ n.routerTold
  · by_cases room : n.owedUp.length < cap
    · have full : ¬ cap ≤ n.owedUp.length := by omega
      simp [hLen, hTold, requested, room, NdState.tell, pushOwedUp, full]
    · have full : cap ≤ n.owedUp.length := by omega
      simp [hLen, hTold, requested, room, NdState.tell, pushOwedUp, full]
  · by_cases room : n.owedUp.length < cap
    · have full : ¬ cap ≤ n.owedUp.length := by omega
      by_cases params : changed <;>
        simp [hLen, hTold, requested, room, params, NdState.tell, pushOwedUp, full]
    · have full : cap ≤ n.owedUp.length := by omega
      by_cases params : changed <;>
        simp [hLen, hTold, requested, room, params, NdState.tell, pushOwedUp, full]

private theorem advertisement_report (before s : ArrayLink) (told : U128)
    (head : s.owed_up_start.val < 32) (length : s.owed_up_len.val ≤ 32)
    (limit : s.upward_notices.val ≤ 32) (next : s.nd.router_next.val < 2) :
    let report := (((s.nd.cur_hop_limit != before.nd.cur_hop_limit) ||
      (s.nd.link_mtu != before.nd.link_mtu)) && (s.nd.router_told = told))
    let router := selectedRouter s.nd
    ∃ out, LinkEffect.RaReport Mem before told s out ∧
      out = { s with
        nd := { s.nd with router_told := out.nd.router_told }
        owed_up := out.owed_up
        owed_up_len := out.owed_up_len } ∧
      out.owed_up_len.val ≤ 32 ∧
      out.nd.router_told = (if report = true ∧ s.owed_up_len.val < s.upward_notices.val
        then router else s.nd.router_told) ∧
      (ringElems out.owed_up.val out.owed_up_start.val out.owed_up_len.val 32).map readOwedUp =
        _root_.Link.Calls.pushOwedUp (some s.upward_notices.val)
          ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp)
          (if report then [.parameters (readParameters
            { link_mtu := s.nd.link_mtu, cur_hop_limit := s.nd.cur_hop_limit, router := router })] else []) := by
  intro report router
  by_cases changed : report = true
  · obtain ⟨out, run, frame, len, notified, ring⟩ := owe_parameters_spec s head length limit next
    refine ⟨out, .report changed run, frame, len, ?_, ?_⟩
    · by_cases room : s.owed_up_len.val < s.upward_notices.val
      · rw [ite_eq_left ⟨changed, room⟩]
        rwa [ite_eq_left room] at notified
      · rw [ite_eq_right (fun both => room both.2)]
        rwa [ite_eq_right room] at notified
    · rw [ite_eq_left changed]
      exact ring
  · refine ⟨s, .quiet (Bool.eq_false_iff.mpr changed), rfl, length, ?_, ?_⟩
    · rw [ite_eq_right (fun both => changed both.1)]
    · rw [ite_eq_right changed, _root_.Link.Calls.pushOwedUp_nil]

/-- What `router_advertised_spec` gives about `s'`, `es`, `q'`. -/
structure RouterAdvertisedSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (b : _root_.Link.Bytes) (env : ndwire.Envelope) (rd : ndwire.Read) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.router_advertised Mem s s.now env rd = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  below_eq : es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b]
  above_nil : es.flatMap (_root_.Link.Calls.rfc c).above = []
  up_nil : es.flatMap (_root_.Link.Calls.rfc c).up = []
  down_nil : es.flatMap (_root_.Link.Calls.rfc c).down = []
  time_ok : (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some s.now.val)
  clean : (∀ e ∈ es, IsRecvCleanEv s.now.val e)
  preserved : RsFieldsPreserved s s'
  inv : StateInv c s' q'

/-- Refinement of `discovery.Link.router_advertised` against
`Step.nd (.accept (.ra ...) os)`. -/
theorem router_advertised_spec {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame)
    (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes)
    (env : ndwire.Envelope) (rd : ndwire.Read)
    (hop : U8) (managed other : Bool) (lifetime : U16) (reachable_time retrans_timer : U32)
    (os : List _root_.Link.Nd.Option')
    (_hup_len : s.owed_up_len.val ≤ 32)
    (hlive : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val)
    (hnoexp : NoExpiredAnycast s)
    (hcarries : _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst)
    (hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst)
    (hnlb : _root_.Link.Nd.isLoopback ip.src = false)
    (hnmc : _root_.Link.Nd.isMulticast ip.src = false)
    (hip_src : ip.src = ip6Of env.source)
    (hrd_hdr : rd.header = .RouterAdvertisement hop managed other lifetime reachable_time retrans_timer)
    (hrec : _root_.Link.Nd.ReceivesConfiguredFor true (q.nd.rx c s.now.val) ip icmp
      (.accept (LinkNdValidate.bodyView rd.header) os))
    (hslla : rd.slla.map macOf = _root_.Link.Calls.slla os)
    (hmtu_bound : rd.mtu ≠ 0#u32 → 1280 ≤ rd.mtu.val ∧ rd.mtu.val ≤ c.station.deviceMtu)
    (hmtu : ∀ cur : Nat,
      (_root_.Link.Calls.mtus os).foldl (fun m x => if 1280 ≤ x ∧ x ≤ c.station.deviceMtu then x else m) cur =
        if rd.mtu = 0#u32 then cur else rd.mtu.val) :
    ∃ s' es q', RouterAdvertisedSpecPost c s q b env rd s' es q' := by
  have hrec' : _root_.Link.Nd.ReceivesConfiguredFor true (q.nd.rx c s.now.val) ip icmp
      (.accept (.ra (if hop.val = 0 then none else some hop.val) managed other lifetime.val
        (if reachable_time.val = 0 then none else some reachable_time.val)
        (if retrans_timer.val = 0 then none else some retrans_timer.val)) os) := by
    simpa [hrd_hdr, LinkNdValidate.bodyView] using hrec
  have hll : _root_.Link.Nd.isLinkLocal (ip6Of env.source) = true := by
    rw [← hip_src]; exact receives_accept_ra hrec'
  obtain ⟨hsrc_nz, hsrc_nlb, hsrc_nm⟩ := isLinkLocal_props hll
  obtain ⟨m0, hm0⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hm0_mono : q.nd.missedDeadline = true → m0 = true := fun h => hm0.mpr (Or.inl h)
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  -- Step 1: `entry`, `ra_learn`, `apply6`
  obtain ⟨before, hbefore_ok, hbefore_eq⟩ := deps.entry_spec s.nd env.source
  have hbefore_map : before.map readEntry = q.nd.cache (ip6Of env.source) := by
    rw [hbefore_eq, inv.cache_eq]
    cases (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of env.source))) with
    | none => rfl
    | some nb => cases h : nb.failed <;> simp [h]
  obtain ⟨after, hra_ok, hra_eq⟩ := ra_learn_ok rd.slla before
  rw [hbefore_map, hslla] at hra_eq
  have inv_m0 : StateInv c s { q with nd := { q.nd with missedDeadline := m0 } } :=
    inv.with_missedDeadline m0 hm0_mono
  have hafter_existing : ∀ en, after = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) →
      ∃ nb ∈ s.nd.cache.val, nb.address = env.source ∧ nb.failed = false ∧ nb.entry.reach = en.reach := by
    apply active_existing_of_find
    intro en ha
    have hreach_inj : ∀ r1 r2 : nd.Reach, readReach r1 = readReach r2 → r1 = r2 := by
      intro r1 r2 h; cases r1 <;> cases r2 <;> simp [readReach] at h <;> rfl
    rw [ha, Option.map_some, ← hbefore_map] at hra_eq
    unfold _root_.Link.Nd.Host.raLearn at hra_eq
    cases hs : _root_.Link.Calls.slla os with
    | none =>
      rw [hs] at hra_eq
      cases hb : before with
      | none => rw [hb] at hra_eq; cases hra_eq
      | some en0 =>
        rw [hb] at hra_eq; simp only [Option.map_some, Option.some.injEq] at hra_eq
        exact Or.inr (Or.inr ⟨en0, by rw [← hbefore_eq, hb], (hreach_inj en.reach en0.reach (congrArg _root_.Link.Nd.Host.Entry.reach hra_eq)).symm⟩)
    | some mac =>
      rw [hs] at hra_eq
      cases hb : before with
      | none =>
        rw [hb] at hra_eq; simp only [Option.map_none, Option.map_some, Option.some.injEq] at hra_eq
        exact Or.inl (hreach_inj en.reach .Stale (by simpa [readEntry, readReach] using congrArg _root_.Link.Nd.Host.Entry.reach hra_eq))
      | some en0 =>
        rw [hb] at hra_eq; simp only [Option.map_some] at hra_eq
        split at hra_eq
        · exact Or.inr (Or.inr ⟨en0, by rw [← hbefore_eq, hb], (hreach_inj en.reach en0.reach (congrArg _root_.Link.Nd.Host.Entry.reach (Option.some.inj hra_eq))).symm⟩)
        · exact Or.inl (hreach_inj en.reach .Stale (by simpa [readEntry, readReach] using congrArg _root_.Link.Nd.Host.Entry.reach (Option.some.inj hra_eq)))
  obtain ⟨_, s1, es1, q1, _, happ_ok, hs1_eq, hs1_noact, hrun1, hkind1, htail1, _, inv1⟩ :=
    deps.apply6_spec inv_m0 (fun h => hm0.mpr (Or.inr h)) env.source after nd.NO_ACTIONS .No
      (fun _ => ⟨hsrc_nz, hsrc_nm⟩) (fun _ _ _ => hsrc_nlb)
      (by simp [LinkEffect.no_actions_eq]) (by simp [LinkEffect.no_actions_eq]) hafter_existing (fun _ _ _ => rfl)
      (by simp [LinkEffect.no_actions_eq])
  obtain ⟨declined, hdeclined, observationRun⟩ := apply6_observation_run (s := s) (s' := s1)
    (q := { q with nd := { q.nd with missedDeadline := m0 } }) (address := env.source) (after := after)
    (by simpa [_root_.Link.Calls.NdState.act] using hrun1)
  have canDecline (hd : declined = true) : q.nd.CanDecline c ip.src
      (_root_.Link.Nd.Host.raLearn (_root_.Link.Calls.slla os) (q.nd.cache ip.src)) := by
    rw [hip_src, ← hra_eq]
    exact (hdeclined hd).1
  obtain ⟨hs1_routers, hs1_dests, hs1_gen, -, -⟩ := hs1_noact rfl
  obtain ⟨hs1_now, hs1_hop, hs1_base, hs1_reach, hs1_retrans, hs1_mtu, hs1_own, hs1_own_len, hs1_solicit_at, hs1_solicitations, hs1_enabled, hs1_enabled_at, hs1_rs_delay, hs1_last_rs, hs1_dad, hs1_loopback, hs1_dest_next⟩ : s1.now = s.now ∧ s1.nd.cur_hop_limit = s.nd.cur_hop_limit ∧
      s1.nd.base_reachable_ms = s.nd.base_reachable_ms ∧ s1.nd.reachable_ms = s.nd.reachable_ms ∧
      s1.nd.retrans_ms = s.nd.retrans_ms ∧ s1.nd.link_mtu = s.nd.link_mtu ∧
      s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len ∧
      s1.nd.solicit_at = s.nd.solicit_at ∧ s1.nd.solicitations = s.nd.solicitations ∧
      s1.nd.enabled = s.nd.enabled ∧ s1.nd.enabled_at = s.nd.enabled_at ∧
      s1.nd.rs_delay = s.nd.rs_delay ∧ s1.nd.last_rs = s.nd.last_rs ∧
      s1.nd.dad_transmits = s.nd.dad_transmits ∧ s1.nd.nonces = s.nd.nonces ∧
      s1.nd.dest_next = s.nd.dest_next := by
    rw [hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlive1 : ∀ r ∈ s1.nd.routers.val, r.address ≠ 0#u128 → s1.now.val < r.since.val + r.lifetime_ms.val := by
    rw [hs1_routers, hs1_now]; exact hlive
  -- Step 2: Variable updates & `sample_reachable`
  have fromU64U32_val : ∀ x : U32, (core.convert.num.FromU64U32.from x).val = x.val := by
    intro x
    simp only [core.convert.num.FromU64U32.from, UScalar.val, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := x.hBounds; simp [UScalarTy.numBits] at this ⊢; omega)
  let hop_new : U8 := if hop != 0#u8 then hop else s1.nd.cur_hop_limit
  have hu32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits, UScalarTy.numBits]
  obtain ⟨adv, hadv⟩ : ∃ a, a = _root_.Link.Nd.Host.advertisedTime reachable_time.val
      _root_.Link.Nd.Host.maxReachableTime := ⟨_, rfl⟩
  have hadv_le : adv ≤ 3600000 := by
    rw [hadv]; exact advertisedTime_le _ (by decide)
  let reachable : U64 := LinkEffect.clampMs reachable_time nd.MAX_REACHABLE_TIME_MS
  have hreach_val : reachable.val = adv := by
    have hmax : nd.MAX_REACHABLE_TIME_MS.val = _root_.Link.Nd.Host.maxReachableTime := by
      simp [nd.MAX_REACHABLE_TIME_MS, _root_.Link.Nd.Host.maxReachableTime]
    rw [LinkEffect.clampMs_val, hmax, hadv]
  have hs1_rand : LinkEffect.Nd.StreamOk s1.nd.random := by rw [hs1_eq]; exact inv.random
  have hreach_changed_spec :
      ∃ base_new reach_new seed_new,
        LinkEffect.RaReachable Mem s1.nd hop_new reachable { s1.nd with
            base_reachable_ms := base_new, reachable_ms := reach_new, cur_hop_limit := hop_new,
            random := seed_new } ∧
        base_new.val = (if adv = 0 then s.nd.base_reachable_ms.val else adv) ∧
        0 < reach_new.val ∧ base_new.val ≤ U32.max ∧
        _root_.Link.Nd.Host.ReachableTimeOk base_new.val reach_new.val ∧
        (base_new.val = s.nd.base_reachable_ms.val → reach_new = s1.nd.reachable_ms) ∧
        LinkEffect.Nd.StreamOk seed_new := by
    by_cases hrc : ((reachable != 0#u64) && (reachable != s1.nd.base_reachable_ms)) = true
    · have hchanged : LinkEffect.raReachableChanged reachable s1.nd.base_reachable_ms = true := hrc
      simp only [Bool.and_eq_true, bne_iff_ne] at hrc
      have hrt_le : adv ≤ U32.max := by rw [hu32]; omega
      obtain ⟨sam, sd', hsr0, hsam_run⟩ := LinkEffect.Nd.sample_reachable_spec Mem
        { s1.nd with base_reachable_ms := reachable, cur_hop_limit := hop_new } reachable
        (by rw [hreach_val]; exact hrt_le) hs1_rand
      have hsam_ok_prop := hsam_run.inRange
      have hsr : nd.Nd.sample_reachable Mem
          { s1.nd with base_reachable_ms := reachable, cur_hop_limit := hop_new } reachable =
          ok (sam, { s1.nd with base_reachable_ms := reachable, cur_hop_limit := hop_new, random := sd' }) :=
        hsr0
      have hrt_nz : adv ≠ 0 := fun h => hrc.1 (UScalar.eq_of_val_eq (by rw [hreach_val, h]; rfl))
      have hsam_pos : 0 < sam.val := by
        unfold _root_.Link.Nd.Host.ReachableTimeOk at hsam_ok_prop
        omega
      refine ⟨reachable, sam, sd', .draw hchanged hsr, by simp [hreach_val, hrt_nz], hsam_pos,
        by rw [hreach_val]; exact hrt_le, hsam_ok_prop, ?_, hsam_run.ok⟩
      intro heq
      exfalso
      apply hrc.2
      exact UScalar.eq_of_val_eq (by rw [hs1_base]; exact heq)
    · have hsame : LinkEffect.raReachableChanged reachable s1.nd.base_reachable_ms = false :=
        Bool.eq_false_iff.mpr hrc
      have hcase : adv = 0 ∨ adv = s.nd.base_reachable_ms.val := by
        by_contra h
        push Not at h
        apply hrc
        simp only [Bool.and_eq_true, bne_iff_ne]
        exact ⟨fun e => h.1 (by rw [← hreach_val, e]; rfl),
               fun e => h.2 (by rw [← hreach_val, e, hs1_base])⟩
      have hbase_eq : s1.nd.base_reachable_ms.val =
          (if adv = 0 then s.nd.base_reachable_ms.val else adv) := by
        rw [hs1_base]
        rcases hcase with h0 | heq
        · simp [h0]
        · simp [heq]
      refine ⟨s1.nd.base_reachable_ms, s1.nd.reachable_ms, s1.nd.random, .keep hsame, hbase_eq,
        by rw [hs1_reach]; exact inv.reachable_bounds.1,
        by rw [hs1_base]; exact inv.reachable_bounds.2.1,
        by rw [hs1_base, hs1_reach]; exact inv.reachable_bounds.2.2,
        fun _ => rfl, hs1_rand⟩
  obtain ⟨base_new, reach_new, seed_new, hreach_run, hbase_val, hreach_pos, hbase_le, hreach_rok, hreach_same,
      hseed_ok⟩ :=
    hreach_changed_spec
  obtain ⟨advR, hadvR⟩ : ∃ a, a = _root_.Link.Nd.Host.advertisedTime retrans_timer.val
      _root_.Link.Nd.Host.maxRetransTimer := ⟨_, rfl⟩
  have hadvR0 : advR = 0 ↔ retrans_timer.val = 0 := by
    rw [hadvR]; exact advertisedTime_eq_zero (by decide)
  have hadvR_le : advR ≤ 4294967295 := by
    rw [hadvR]; exact advertisedTime_le _ (by decide)
  let retrans_most : U64 := core.convert.num.FromU64U32.from core.num.U32.MAX
  let retrans_new : U64 :=
    if retrans_timer != 0#u32 then LinkEffect.clampMs retrans_timer retrans_most else s1.nd.retrans_ms
  have hretrans_val : retrans_new.val = (if advR = 0 then s.nd.retrans_ms.val else advR) := by
    by_cases h0 : retrans_timer = 0#u32
    · have hz : advR = 0 := hadvR0.mpr (by rw [h0]; rfl)
      have hkeep : retrans_new = s1.nd.retrans_ms := by simp [retrans_new, h0]
      rw [hkeep, ite_eq_left hz, hs1_retrans]
    · have hnz : advR ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [hadvR0.mp h]; rfl))
      have hset : retrans_new = LinkEffect.clampMs retrans_timer retrans_most := by
        simp [retrans_new, h0]
      have hmost : retrans_most.val = _root_.Link.Nd.Host.maxRetransTimer := by
        rw [fromU64U32_val]; simp [core.num.U32.MAX, _root_.Link.Nd.Host.maxRetransTimer, U32.rMax]
      rw [hset, ite_eq_right hnz, LinkEffect.clampMs_val, hmost, hadvR]
  have hretrans_run : LinkEffect.RaRetrans retrans_timer s1.nd.retrans_ms retrans_new := by
    by_cases h0 : retrans_timer = 0#u32
    · have hkeep : retrans_new = s1.nd.retrans_ms := by simp [retrans_new, h0]
      rw [hkeep]; exact .kept h0
    · have hset : retrans_new = LinkEffect.clampMs retrans_timer retrans_most := by
        simp [retrans_new, h0]
      rw [hset]; exact .taken h0 (LinkEffect.clamp_ms_eq _ _)
  have hretrans_bounds' : 0 < retrans_new.val ∧ retrans_new.val ≤ U32.max := by
    rw [hretrans_val]
    split
    · exact inv.retrans_bounds
    · rename_i hnz
      exact ⟨by omega, by rw [hu32]; omega⟩
  let mtu_new : U32 :=
    if rd.mtu != 0#u32 then rd.mtu else s1.nd.link_mtu
  have hmtu_val : mtu_new.val =
      (_root_.Link.Calls.mtus os).foldl (fun m x => if 1280 ≤ x ∧ x ≤ c.station.deviceMtu then x else m) s.nd.link_mtu.val := by
    rw [hmtu s.nd.link_mtu.val]
    by_cases hz : rd.mtu = 0#u32
    · simp only [mtu_new, hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hs1_mtu]
    · simp only [mtu_new, hz, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
  have hmtu_bounds' : 1280 ≤ mtu_new.val ∧ mtu_new.val ≤ s.device_mtu.val := by
    by_cases hz : rd.mtu = 0#u32
    · simp only [mtu_new, hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hs1_mtu]
      exact inv.mtu_bounds
    · simp only [mtu_new, hz, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      have hb := hmtu_bound hz
      rw [inv.station_device_mtu_eq] at hb
      exact hb
  have hhop_val : hop_new.val = (if hop.val = 0 then s.nd.cur_hop_limit.val else hop.val) := by
    by_cases h0 : hop = 0#u8
    · subst h0; simp [hop_new, hs1_hop]
    · have h0v : hop.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
      simp [hop_new, h0, h0v]
  let vars' : _root_.Link.Nd.Host.Variables :=
    ⟨mtu_new.val, hop_new.val, base_new.val, reach_new.val, retrans_new.val⟩
  have hvars'_eq : vars' = _root_.Link.Nd.Host.raVariables q.nd.vars
      ((if hop.val = 0 then none else some hop.val).getD 0)
      ((if reachable_time.val = 0 then none else some reachable_time.val).getD 0)
      ((if retrans_timer.val = 0 then none else some retrans_timer.val).getD 0)
      (_root_.Link.Calls.mtus os) c.station.deviceMtu reach_new.val := by
    have hh : (if hop.val = 0 then none else some hop.val).getD 0 = hop.val := by
      split <;> simp [*]
    have hr : (if reachable_time.val = 0 then none else some reachable_time.val).getD 0 = reachable_time.val := by
      split <;> simp [*]
    have hrt : (if retrans_timer.val = 0 then none else some retrans_timer.val).getD 0 = retrans_timer.val := by
      split <;> simp [*]
    rw [hh, hr, hrt, inv.vars_eq]
    unfold _root_.Link.Nd.Host.raVariables _root_.Link.Nd.Host.raBaseReachableTime
      _root_.Link.Nd.minLinkMtu
    simp only [← hadv, ← hadvR]
    have hreach_field : reach_new.val =
        if (if adv = 0 then s.nd.base_reachable_ms.val else adv) =
            s.nd.base_reachable_ms.val then
          s.nd.reachable_ms.val
        else reach_new.val := by
      by_cases hbe : (if adv = 0 then s.nd.base_reachable_ms.val else adv) = s.nd.base_reachable_ms.val
      · simp only [hbe, ↓reduceIte]
        have := hreach_same (hbase_val.trans hbe)
        rw [this, hs1_reach]
      · simp only [hbe, ↓reduceIte]
    simp only [vars', _root_.Link.Nd.Host.Variables.mk.injEq]
    exact ⟨hmtu_val, hhop_val, hbase_val, hreach_field, hretrans_val⟩
  -- Install the advertised values before updating the router list.
  let nd_vars : ArrayNd :=
    { s1.nd with
      base_reachable_ms := base_new, reachable_ms := reach_new, retrans_ms := retrans_new,
      cur_hop_limit := hop_new, link_mtu := mtu_new, random := seed_new }
  obtain ⟨s1_rl, fullOmit, hrl1_ok, hs1_rl_eq, hfull_iff, inv1_rl⟩ :=
    deps.router_lifetime_spec inv1 env.source lifetime hsrc_nz hlive1
  obtain ⟨s2, hrl2_ok, hs2_eq, hs2_len, hs2_read⟩ :=
    router_lifetime_with_advertised_values s1 nd_vars s1.now env.source lifetime
      inv1.owed_up_start_lt inv1.owed_up_len_le (inv1.upward_notices_le.trans (by decide)) inv1.router_next.2 hrl1_ok
  have head2 : s2.owed_up_start.val < 32 := by rw [hs2_eq]; exact inv1_rl.owed_up_start_lt
  have len2 : s2.owed_up_len.val ≤ 32 := by rw [hs2_len]; exact inv1_rl.owed_up_len_le
  have limit2 : s2.upward_notices.val ≤ 32 := by
    rw [hs2_eq]
    exact inv1_rl.upward_notices_le.trans (by decide)
  have next2 : s2.nd.router_next.val < 2 := by
    rw [hs2_eq]
    exact inv1_rl.router_next.2
  obtain ⟨s3, hs_report, report_frame, hs3_up_le, hs3_told, hs3_read⟩ :=
    advertisement_report s1 s2 s1.nd.router_told head2 len2 limit2 next2
  have hs3_eq : s3 = { withAdvertisedValues s1_rl nd_vars with
      nd := { (withAdvertisedValues s1_rl nd_vars).nd with router_told := s3.nd.router_told }
      owed_up := s3.owed_up
      owed_up_len := s3.owed_up_len } := by
    conv_lhs => rw [report_frame]
    rw [hs2_eq]
  let q1_rl : _root_.Link.Calls.State :=
    if fullOmit then q1 else
      { q1 with nd := lifetimeTold c.maxOwedUp q1.nd env.source lifetime s1.now.val (selectedRouter s1_rl.nd) }
  -- Step 5: Construct `Step.nd` and lift `es1`
  let q_app0 : _root_.Link.Calls.State :=
    { q with nd :=
        (({ q with nd := { q.nd with missedDeadline := m0 } }).nd.observe s.now.val (ip6Of env.source)
          (after.map readEntry) declined) }
  have hrun1' : Machines.Rfc.Runs (fun x => x = q_app0) (_root_.Link.Calls.Step c) es1 q1 := by
    exact observationRun
  have hq1_rd : q1.nd.routers = q.nd.routers ∧ q1.nd.dest = q.nd.dest ∧ q1.nd.vars = q.nd.vars ∧
      q1.nd.ras = q.nd.ras ∧ q1.nd.retransChangedAt = q.nd.retransChangedAt ∧ q1.nd.routerTold = q.nd.routerTold ∧
      q1.nd.routerPlaces = q.nd.routerPlaces ∧ q1.nd.routerNext = q.nd.routerNext := by
    have haux : ∀ {qa qb : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev},
        Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) es qb →
        (∀ e ∈ es,
          (∃ cl a, a ≠ ip6Of env.source ∧ e = .evict s.now.val cl a) ∨
          (∃ act, e = .nsUnsendable s.now.val (ip6Of env.source) act) ∨
          (∃ sol mac, e = .retargetNa sol mac)) →
        qb.nd.routers = qa.nd.routers ∧ qb.nd.dest = qa.nd.dest ∧ qb.nd.vars = qa.nd.vars ∧
        qb.nd.ras = qa.nd.ras ∧ qb.nd.retransChangedAt = qa.nd.retransChangedAt ∧ qb.nd.routerTold = qa.nd.routerTold ∧
        qb.nd.routerPlaces = qa.nd.routerPlaces ∧ qb.nd.routerNext = qa.nd.routerNext := by
      intro qa qb es hr hk
      induction hr with
      | nil h => subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | snoc _ hst ih =>
        have hp := ih (fun e he => hk e (List.mem_append_left _ he))
        rcases hk _ (List.mem_append_right _ (List.mem_singleton_self _)) with
          ⟨cl, a, _, rfl⟩ | ⟨act, rfl⟩ | ⟨sol, mac, rfl⟩
        · replace hst := LinkStep.evict_iff.mp hst; obtain ⟨_, hst⟩ := hst; have hb := hst.body
          cases cl with
          | peer => obtain ⟨_, _, _, _, _, hq'⟩ := hb; subst hq'; exact hp
          | send => rcases hb with ⟨_, _, _, _, _, hq'⟩ | ⟨_, _, _, _, hq'⟩ <;> (subst hq'; exact hp)
          | router => rcases hb with ⟨_, _, _, _, hq'⟩ | ⟨_, _, _, hq'⟩ | ⟨_, _, hq'⟩ <;> (subst hq'; exact hp)
        · replace hst := LinkStep.nsUnsendable_iff.mp hst; obtain ⟨_, hst⟩ := hst; have hq' := hst.next; subst hq'; exact hp
        · replace hst := LinkStep.retargetNa_iff.mp hst; obtain ⟨_, _, hst⟩ := hst; have hq' := hst.next; subst hq'; exact hp
    cases declined <;> simpa [q_app0, _root_.Link.Calls.NdState.observe,
      _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry] using haux hrun1' hkind1
  have hq1_places := hq1_rd.2.2.2.2.2.2.1
  have hq1_next := hq1_rd.2.2.2.2.2.2.2
  have hfull_q : fullOmit = true ↔
      q.nd.routers (ip6Of env.source) = none ∧ 0 < lifetime.val ∧
      _root_.Link.Calls.routersFull c q.nd s.now.val := by
    simpa [hq1_rd.1, hs1_now, _root_.Link.Calls.routersFull] using hfull_iff
  let dl_ra := _root_.Link.Nd.Host.routerUpdate s.now.val lifetime.val (q.nd.routers (ip6Of env.source))
  let routers_ra : _root_.Link.Nd.Ip6 → Option Nat :=
    if fullOmit then q.nd.routers else fun x => if x = ip6Of env.source then dl_ra else q.nd.routers x
  let places_ra : List (Option _root_.Link.Nd.Ip6) :=
    if fullOmit then q.nd.routerPlaces
    else if dl_ra.isNone then _root_.Link.Calls.unlistRouter q.nd.routerPlaces (ip6Of env.source)
    else if (q.nd.routers (ip6Of env.source)).isNone then
      _root_.Link.Calls.listRouter q.nd.routerPlaces (ip6Of env.source)
    else q.nd.routerPlaces
  let dest_ra : _root_.Link.Nd.Host.DestinationCache :=
    if fullOmit then q.nd.dest
    else if (q.nd.routers (ip6Of env.source)).isSome && dl_ra = none then
      q.nd.dest.dropRouter (ip6Of env.source)
    else q.nd.dest
  let ras_ra : List Nat := if lifetime.val = 0 then q.nd.ras else q.nd.ras ++ [s.now.val]
  let rca_ra : Nat :=
    if vars'.retransTimer ≠ q.nd.vars.retransTimer then
      s.now.val
    else q.nd.retransChangedAt
  let selected := routerOf (selectedRouter s3.nd)
  let routerTold := routerOf s3.nd.router_told
  let owedUp_ra : List _root_.Link.Calls.Up :=
    (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val 32).map readOwedUp
  have hlisted_eq : lifetimeListed q1.nd env.source lifetime s1.now.val =
      { q1.nd with
        routers := fun x => if x = ip6Of env.source then dl_ra else q.nd.routers x
        routerPlaces := if dl_ra.isNone then _root_.Link.Calls.unlistRouter q.nd.routerPlaces (ip6Of env.source)
          else if (q.nd.routers (ip6Of env.source)).isNone then
            _root_.Link.Calls.listRouter q.nd.routerPlaces (ip6Of env.source)
          else q.nd.routerPlaces
        dest := if (q.nd.routers (ip6Of env.source)).isSome && dl_ra = none then
          q.nd.dest.dropRouter (ip6Of env.source) else q.nd.dest } := by
    by_cases h0 : lifetime = 0#u16
    · subst h0
      have hdl : dl_ra = none := by
        simp only [dl_ra, _root_.Link.Nd.Host.routerUpdate, show (0#u16).val = 0 from rfl, ↓reduceIte]
        cases q.nd.routers (ip6Of env.source) <;> rfl
      simp only [lifetimeListed, ↓reduceIte, hdl, hq1_rd.1, hq1_rd.2.1, hq1_places, decide_true, Bool.and_true,
        Option.isNone_none]
    · have h0v : lifetime.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
      have hdl : dl_ra = some (s.now.val + 1000 * lifetime.val) := by
        simp only [dl_ra, _root_.Link.Nd.Host.routerUpdate, h0v, ↓reduceIte]
        cases q.nd.routers (ip6Of env.source) <;> rfl
      simp only [lifetimeListed, h0, ↓reduceIte, hdl, hq1_rd.1, hq1_rd.2.1, hq1_places, hs1_now,
        reduceCtorEq, decide_false, Bool.and_false, Option.isNone_some, Bool.false_eq_true]
  have hframe : ∃ o r, q1_rl =
      { q1 with nd := { q1.nd with routers := routers_ra, routerPlaces := places_ra, dest := dest_ra, owedUp := o, routerTold := r } } := by
    cases hfo : fullOmit
    · simp only [q1_rl, hfo, Bool.false_eq_true, ↓reduceIte, lifetimeTold, routers_ra, places_ra, dest_ra]
      split
      · refine ⟨q1.nd.owedUp, q1.nd.routerTold, ?_⟩
        rw [hlisted_eq]
      · obtain ⟨o, r, eq⟩ := toldOf_eq c.maxOwedUp
          (lifetimeListed q1.nd env.source lifetime s1.now.val) (routerOf (selectedRouter s1_rl.nd))
        exact ⟨o, r, by rw [eq, hlisted_eq]⟩
    · exact ⟨q1.nd.owedUp, q1.nd.routerTold, by
        simp only [q1_rl, hfo, ↓reduceIte, routers_ra, places_ra, dest_ra, ← hq1_rd.1, ← hq1_rd.2.1,
          ← hq1_places]⟩
  obtain ⟨o_rl, r_rl, hq1_rl_eq⟩ := hframe
  have hselected : selected = routerOf (selectedRouter s1_rl.nd) := by
    unfold selected
    rw [hs3_eq]
    rfl
  have hdefault : q1_rl.nd.DefaultRouter selected := hselected.symm ▸ selectedRouter_default inv1_rl
  have hdefault_of_cache (n : _root_.Link.Calls.NdState)
      (routers : n.routers = routers_ra) (cache : n.cache = q1.nd.cache)
      (places : n.routerPlaces = places_ra) (next : n.routerNext = q1.nd.routerNext) :
      n.DefaultRouter selected :=
    defaultRouter_congr hdefault (routers.trans (by rw [hq1_rl_eq]))
      (fun a _ => congrFun (cache.trans (by rw [hq1_rl_eq])) a)
      (places.trans (by rw [hq1_rl_eq])) (next.trans (by rw [hq1_rl_eq]))
  let changed := vars'.linkMtu ≠ q.nd.vars.linkMtu ∨ vars'.curHopLimit ≠ q.nd.vars.curHopLimit
  let listed := fullOmit = false ∧ (q.nd.routers (ip6Of env.source)).isSome ≠ dl_ra.isSome
  have hq1_told := hq1_rd.2.2.2.2.2.1
  have hlen1 : q1.nd.owedUp.length = s1.owed_up_len.val := by
    rw [inv1.owed_up_eq]
    simp [ringElems]
  have hlenRl : q1_rl.nd.owedUp.length = s1_rl.owed_up_len.val := by
    rw [inv1_rl.owed_up_eq]
    simp [ringElems]
  have hbefore : (s2.owed_up_len.val, routerOf s2.nd.router_told) =
      if (listed ∧ selected ≠ q1.nd.routerTold) ∧ q1.nd.owedUp.length < s1.upward_notices.val then
        (q1.nd.owedUp.length + 1, selected) else (q1.nd.owedUp.length, q1.nd.routerTold) := by
    have ht : s2.nd.router_told = s1_rl.nd.router_told := by rw [hs2_eq]; rfl
    rw [hs2_len, ← hlenRl, ht, ← inv1_rl.router_told]
    change (q1_rl.nd.owedUp.length, q1_rl.nd.routerTold) = _
    by_cases hfo : fullOmit = false
    · by_cases roster : (q.nd.routers (ip6Of env.source)).isSome = dl_ra.isSome
      · simp [q1_rl, hfo, lifetimeTold, hq1_rd.1, roster, hlisted_eq, listed]
      · by_cases same : selected = q1.nd.routerTold
        · simp [q1_rl, hfo, lifetimeTold, hq1_rd.1, roster, hlisted_eq, listed,
            toldOf, ← hselected, same]
        · by_cases room : q1.nd.owedUp.length < s1.upward_notices.val
          · have full : ¬ s1.upward_notices.val ≤ q1.nd.owedUp.length := by omega
            simp [q1_rl, hfo, lifetimeTold, hq1_rd.1, roster, listed, toldOf, ← hselected,
              same, hlisted_eq, inv1.maxOwedUp_eq, _root_.Link.Calls.NdState.tell, room, full]
          · have full : s1.upward_notices.val ≤ q1.nd.owedUp.length := by omega
            simp [q1_rl, hfo, lifetimeTold, hq1_rd.1, roster, listed, toldOf, ← hselected,
              same, hlisted_eq, inv1.maxOwedUp_eq, _root_.Link.Calls.NdState.tell, room, full]
    · have kept : fullOmit = true := Bool.eq_true_of_not_eq_false hfo
      simp [q1_rl, kept, listed]
  let report := (((s2.nd.cur_hop_limit != s1.nd.cur_hop_limit) ||
    (s2.nd.link_mtu != s1.nd.link_mtu)) && (s2.nd.router_told = s1.nd.router_told))
  have report_iff : report = true ↔ changed ∧ routerOf s2.nd.router_told = q1.nd.routerTold := by
    have hhop : s2.nd.cur_hop_limit = hop_new := by rw [hs2_eq]; rfl
    have hmtu : s2.nd.link_mtu = mtu_new := by rw [hs2_eq]; rfl
    have eq_router : ∀ a b : U128, (a = b) ↔ routerOf a = routerOf b :=
      fun _ _ => ⟨congrArg routerOf, routerOf_inj⟩
    have eq_hop : (hop_new = s1.nd.cur_hop_limit) ↔ hop_new.val = s1.nd.cur_hop_limit.val :=
      ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    have eq_mtu : (mtu_new = s1.nd.link_mtu) ↔ mtu_new.val = s1.nd.link_mtu.val :=
      ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    simp only [report, changed, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, hhop, hmtu,
      decide_eq_true_eq, eq_router, inv1.router_told]
    rw [eq_hop, eq_mtu]
    simp only [inv.vars_eq, hs1_hop, hs1_mtu, vars']
    exact and_congr or_comm Iff.rfl
  have hcap2 : s2.upward_notices = s1.upward_notices := by rw [hs2_eq, hs1_rl_eq]; rfl
  have hselect2 : routerOf (selectedRouter s2.nd) = selected := by
    rw [hselected, hs2_eq]
    rfl
  have hmessage2 : readParameters
      { link_mtu := s2.nd.link_mtu, cur_hop_limit := s2.nd.cur_hop_limit, router := selectedRouter s2.nd } = vars'.parameters selected := by
    rw [readParameters_eq, hselect2, hs2_eq]
    rfl
  have hnotice (n : _root_.Link.Calls.NdState)
      (hnvars : n.vars = vars') (hnup : n.owedUp = q1.nd.owedUp)
      (hntold : n.routerTold = q1.nd.routerTold) :
      { n with owedUp := owedUp_ra, routerTold := routerTold } =
        if changed ∨ (listed ∧ selected ≠ n.routerTold) then n.tell c.maxOwedUp selected else n := by
    let requested := (listed ∧ selected ≠ n.routerTold) ∧ n.owedUp.length < s1.upward_notices.val
    have before : (s2.owed_up_len.val, routerOf s2.nd.router_told) =
        (if requested then n.owedUp.length + 1 else n.owedUp.length,
         if requested then selected else n.routerTold) := by
      rw [hbefore, ← hnup, ← hntold]
      unfold requested
      split <;> rfl
    have notice := ra_notice n selected s1.upward_notices.val changed listed s2.owed_up_len.val
      (routerOf s2.nd.router_told) (congrArg Prod.fst before) (congrArg Prod.snd before)
    dsimp only at notice
    have ring := hs3_read
    change owedUp_ra = _root_.Link.Calls.pushOwedUp (some s2.upward_notices.val)
      ((ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 32).map readOwedUp)
      (if report then [.parameters (readParameters
        { link_mtu := s2.nd.link_mtu, cur_hop_limit := s2.nd.cur_hop_limit, router := selectedRouter s2.nd })]
        else []) at ring
    have last := hs3_told
    change s3.nd.router_told = (if report = true ∧ s2.owed_up_len.val < s2.upward_notices.val then
      selectedRouter s2.nd else s2.nd.router_told) at last
    have message1 : readParameters
        { link_mtu := nd_vars.link_mtu, cur_hop_limit := nd_vars.cur_hop_limit, router := selectedRouter s1_rl.nd } = n.vars.parameters selected := by
      rw [hnvars, readParameters_eq, hselected]
      rfl
    rw [hs2_read, hcap2, hmessage2, message1, ← inv1.owed_up_eq, ← hlen1, ← hnup, ← hs2_len, ← hnvars] at ring
    simp only [report_iff, ← hntold] at ring
    have toldEq : routerTold = if (changed ∧ routerOf s2.nd.router_told = n.routerTold) ∧
        s2.owed_up_len.val < s1.upward_notices.val then selected else routerOf s2.nd.router_told := by
      unfold routerTold
      rw [last, apply_ite routerOf]
      simp only [hcap2, hselect2, report_iff, ← hntold]
    rwa [← ring, ← toldEq, ← inv1.maxOwedUp_eq] at notice
  have hm0_or : (q.nd.missedDeadline || m0) = m0 := by
    cases hqm : q.nd.missedDeadline
    · simp
    · simp [hm0_mono hqm]
  have deviceMtuMatch : c.station.deviceMtu = c.deviceMtu :=
    inv.station_device_mtu_eq.trans inv.device_mtu_eq.symm
  have hbase_match : _root_.Link.Nd.Host.raBaseReachableTime q.nd.vars
      ((if reachable_time.val = 0 then none else some reachable_time.val).getD 0) = base_new.val := by
    have hr : (if reachable_time.val = 0 then none else some reachable_time.val).getD 0 =
        reachable_time.val := by
      split <;> simp [*]
    rw [inv.vars_eq, hbase_val, hr]
    unfold _root_.Link.Nd.Host.raBaseReachableTime
    simp only [← hadv]
  have hov_app0 : q_app0.nd.Overdue c s.now.val → m0 = true := by
    intro hov
    by_cases hd : declined = true
    · apply hm0.mpr ∘ Or.inr
      simpa [q_app0, _root_.Link.Calls.NdState.observe, hd, _root_.Link.Calls.NdState.Overdue,
        _root_.Link.Calls.NdState.test] using hov
    by_cases hm0t : m0 = true
    · exact hm0t
    · exfalso
      have hm0f : m0 = false := Bool.eq_false_iff.mpr hm0t
      have hq_nm : q.nd.missedDeadline = false := by
        cases h : q.nd.missedDeadline with
        | false => rfl
        | true => rw [hm0_mono h] at hm0f; cases hm0f
      have hq_nod : ¬ q.nd.Overdue c s.now.val := fun h => by
        have ht : m0 = true := hm0.mpr (Or.inr h); rw [ht] at hm0f; cases hm0f
      have hov_q : (q.nd.setObservedEntry s.now.val (ip6Of env.source)
          (_root_.Link.Nd.Host.raLearn (_root_.Link.Calls.slla os) (q.nd.cache (ip6Of env.source))) false).Overdue c s.now.val := by
        simpa [q_app0, hra_eq, _root_.Link.Calls.NdState.observe, hd, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.Overdue,
          _root_.Link.Calls.NdState.test] using hov
      rcases overdue_after_raLearn_or_na inv hov_q with hq_ov | hna
      · exact hq_nod hq_ov
      · obtain ⟨-, s0, hs0, hanyc, -, hexp, hmv⟩ := hna
        have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
        rcases no_expired_of_clean_noExpiredAnycast inv hnoexp hq_nm hq_nod s0 hs0 hanyc with hle | hm
        · omega
        · exact hmv hm
  have hmd_app0 : q_app0.nd.missedDeadline = m0 := by simp [q_app0]
  have hov_app0' : q_app0.nd.Overdue c s.now.val → q_app0.nd.missedDeadline = true ∨ OverdueAnycastNa q_app0.nd s.now.val :=
    fun hov => Or.inl (hmd_app0.trans (hov_app0 hov))
  -- Helper: a run with no `.evict` preserves `owedUp` and lifts across RA fields.
  have hno_evict_fields : ∀ {qa qb : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev},
      Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) es qb →
      (∀ e ∈ es,
        (∃ act, e = .nsUnsendable s.now.val (ip6Of env.source) act) ∨
        (∃ sol mac, e = .retargetNa sol mac)) →
      qb.nd.owedUp = qa.nd.owedUp ∧ qb.nd.cache = qa.nd.cache ∧ qb.nd.routerTold = qa.nd.routerTold := by
    intro qa qb es hr hk
    induction hr with
    | nil h => subst h; exact ⟨rfl, rfl, rfl⟩
    | snoc _ hst ih =>
      have hp := ih (fun e he => hk e (List.mem_append_left _ he))
      rcases hk _ (List.mem_append_right _ (List.mem_singleton_self _)) with
        ⟨act, rfl⟩ | ⟨sol, mac, rfl⟩
      · replace hst := LinkStep.nsUnsendable_iff.mp hst; obtain ⟨_, hst⟩ := hst; have hq' := hst.next; subst hq'; exact hp
      · replace hst := LinkStep.retargetNa_iff.mp hst; obtain ⟨_, _, hst⟩ := hst; have hq' := hst.next; subst hq'; exact hp
  have hruns_cons : ∀ {qa qb : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev} {es : List _root_.Link.Calls.Ev},
      Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) (e :: es) qb →
      ∃ qm, _root_.Link.Calls.Step c qa e qm ∧ Machines.Rfc.Runs (fun x => x = qm) (_root_.Link.Calls.Step c) es qb := by
    intro qa qb e es hr
    generalize hls : e :: es = ls at hr
    induction hr generalizing es with
    | nil _ => cases hls
    | @snoc es_p qm_p qn_p e_last hpre hst ih =>
      cases es_p with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hls
        obtain ⟨rfl, rfl⟩ := hls
        have hqeq : qm_p = qa := by
          generalize hl0 : ([] : List _root_.Link.Calls.Ev) = l0 at hpre
          cases hpre with
          | nil h => exact h
          | snoc _ _ => simp at hl0
        subst hqeq
        exact ⟨qn_p, hst, .nil rfl⟩
      | cons e0 es0 =>
        simp only [List.cons_append, List.cons.injEq] at hls
        obtain ⟨rfl, rfl⟩ := hls
        obtain ⟨qm, hst0, hrun0⟩ := ih rfl
        exact ⟨qm, hst0, .snoc hrun0 hst⟩
  let ev_nd := _root_.Link.Calls.Ev.nd b f s.now.val ip icmp
    (.accept (LinkNdValidate.bodyView rd.header) os) false declined selected
  have hnd_and_lift :
      ∃ es_pre m1_ra,
        (q1.nd.missedDeadline = true → m1_ra = true) ∧
        (q1.nd.Overdue c s.now.val → q1.nd.missedDeadline = true ∨ OverdueAnycastNa q1.nd s.now.val) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre
          { q1 with nd := { q1.nd with
            vars := vars', routers := routers_ra, routerPlaces := places_ra, dest := dest_ra,
            ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, routerTold := routerTold, missedDeadline := m1_ra } } ∧
        es_pre.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∧
        es_pre.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
        es_pre.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
        es_pre.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
        (∀ e ∈ es_pre, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
        (∀ e ∈ es_pre, IsRecvCleanEv s.now.val e) := by
    have hno_ev_branch : (∀ e ∈ es1,
          (∃ act, e = .nsUnsendable s.now.val (ip6Of env.source) act) ∨
          (∃ sol mac, e = .retargetNa sol mac)) →
        ∃ es_pre m1_ra,
          (q1.nd.missedDeadline = true → m1_ra = true) ∧
          (q1.nd.Overdue c s.now.val → q1.nd.missedDeadline = true ∨ OverdueAnycastNa q1.nd s.now.val) ∧
          Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre
            { q1 with nd := { q1.nd with
              vars := vars', routers := routers_ra, routerPlaces := places_ra, dest := dest_ra,
              ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, routerTold := routerTold, missedDeadline := m1_ra } } ∧
          es_pre.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∧
          es_pre.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
          es_pre.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
          es_pre.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
          (∀ e ∈ es_pre, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
          (∀ e ∈ es_pre, IsRecvCleanEv s.now.val e) := by
      intro hnoev
      obtain ⟨hq1_up_app, hq1_cache, _⟩ := hno_evict_fields hrun1' hnoev
      have hq1_up : q1.nd.owedUp = q.nd.owedUp := by
        cases declined <;> simpa [q_app0, _root_.Link.Calls.NdState.observe,
          _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry] using hq1_up_app
      let n_nd : _root_.Link.Calls.NdState :=
        { q.nd.observe s.now.val (ip6Of env.source) (after.map readEntry) declined with
          vars := vars', routers := routers_ra, routerPlaces := places_ra, dest := dest_ra,
          ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, routerTold := routerTold }
      have n_nd_default : n_nd.DefaultRouter selected := hdefault_of_cache n_nd rfl
        ((by rw [hq1_cache]; cases declined <;> rfl)) rfl (by rw [hq1_next]; cases declined <;> rfl)
      let n_base := { n_nd with owedUp := q.nd.owedUp, routerTold := q.nd.routerTold }
      have hreported := hnotice n_base rfl hq1_up.symm hq1_told.symm
      change n_nd = _ at hreported
      let q_nd : _root_.Link.Calls.State := { q with nd := { n_nd with missedDeadline := m0 } }
      have hstep_nd : _root_.Link.Calls.Step c q ev_nd q_nd := by
        refine LinkStep.nd_iff.mpr ⟨m0, { clock_le := by rw [inv.clock_eq], ethernet := inv.bareIp_false, carries := hcarries, recognized := hrecog, receives := ?_, missed := hm0, outcome := ⟨n_nd, ?_, ?_, ?_⟩ }⟩
        · simp only [inv.ipv6_enabled, inv.configured_mtu_bound, inv.enhancedDad_c, Bool.true_or, hident, hnlb, hnmc, and_self, ↓reduceIte]; exact hrec
        · simp only [hrd_hdr, LinkNdValidate.bodyView, _root_.Link.Calls.Accepts,
            inv.configured_mtu_bound, ↓reduceIte]
          refine ⟨reach_new.val, vars', hbase_match ▸ hreach_rok, deviceMtuMatch ▸ hvars'_eq, ?_⟩
          rw [_root_.Link.Calls.NdState.WithObservation]
          refine ⟨canDecline, ?_⟩
          cases hfo : fullOmit
          · right
            have hnot : ¬ (q.nd.routers ip.src = none ∧ 0 < lifetime.val ∧
                _root_.Link.Calls.routersFull c q.nd s.now.val) := by
              rw [hip_src]; intro h; have := hfull_q.mpr h; rw [hfo] at this; cases this
            refine ⟨hnot, ?_, ?_⟩
            · apply defaultRouter_congr n_nd_default
              · simp [n_nd, hip_src, routers_ra, dl_ra, hfo]
              · intro a _
                simp only [n_nd, hip_src, hra_eq]
              · simp [n_nd, hip_src, places_ra, dl_ra, hfo]
              · cases declined <;> rfl
            · cases declined <;>
                simpa [n_base, n_nd, hip_src, hra_eq, dl_ra, routers_ra, places_ra, dest_ra, ras_ra, rca_ra, hfo, listed,
                changed, _root_.Link.Calls.NdState.observe, _root_.Link.Calls.NdState.setObservedEntry,
                _root_.Link.Calls.NdState.setEntry] using! hreported
          · left
            obtain ⟨hnone, hpos, hrf⟩ := hfull_q.mp hfo
            refine ⟨hip_src ▸ hnone, hpos, hrf, ?_, ?_⟩
            · apply defaultRouter_congr n_nd_default
              · simp [n_nd, routers_ra, hfo]
              · intro a _
                simp only [n_nd, hip_src, hra_eq]
              · cases declined <;> simp [n_nd, places_ra, hfo, _root_.Link.Calls.NdState.observe,
                  _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
              · cases declined <;> rfl
            · cases declined <;>
                simpa [n_base, n_nd, hip_src, hra_eq, routers_ra, places_ra, dest_ra, ras_ra, rca_ra, hfo, listed, changed,
                _root_.Link.Calls.NdState.observe, _root_.Link.Calls.NdState.setObservedEntry,
                _root_.Link.Calls.NdState.setEntry] using! hreported
        · cases declined <;> simp [n_nd, _root_.Link.Calls.NdState.observe,
          _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
        · simp only [hrd_hdr, LinkNdValidate.bodyView, q_nd, hqat]
          cases declined <;> simp [n_nd, _root_.Link.Calls.NdState.observe,
            _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hm0_or]
      obtain ⟨m1_ra, hm1_ra, hov1_ra, hrun1_lift⟩ :=
        lift_runs_ra_fields vars' routers_ra places_ra dest_ra ras_ra rca_ra owedUp_ra routerTold m0 (hmd_app0 ▸ id) hov_app0' hrun1'
          (fun e he => by
            rcases hnoev e he with ⟨act, rfl⟩ | ⟨sol, mac, rfl⟩
            · exact Or.inl ⟨ip6Of env.source, act, rfl⟩
            · exact Or.inr ⟨sol, mac, rfl⟩)
      have hq_nd : { q_app0 with nd := { q_app0.nd with
          vars := vars', routers := routers_ra, routerPlaces := places_ra, dest := dest_ra, ras := ras_ra,
          retransChangedAt := rca_ra, owedUp := owedUp_ra, routerTold := routerTold, missedDeadline := m0 } } = q_nd := by
        cases declined <;> rfl
      rw [hq_nd] at hrun1_lift
      have hsil1 : ∀ e ∈ es1, SilentAt c s.now.val e := fun e he => by
        rcases hnoev e he with ⟨act, rfl⟩ | ⟨sol, mac, rfl⟩
        · exact nd_step_silent_of_nsUnsendable
        · exact nd_step_silent_of_retargetNa
      refine ⟨[ev_nd] ++ es1, m1_ra, hm1_ra, hov1_ra,
        runs_append (runs_single hstep_nd) hrun1_lift,
        by rw [List.flatMap_append, flatMap_silent_below hsil1]; rfl,
        by rw [List.flatMap_append, flatMap_silent_above hsil1]; rfl,
        by rw [List.flatMap_append, flatMap_silent_up hsil1]; rfl,
        by rw [List.flatMap_append, flatMap_silent_down hsil1]; rfl, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · simp only [List.mem_singleton] at h1; subst h1; exact Or.inr rfl
        · exact (hsil1 e h2).time_eq
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · simp only [List.mem_singleton] at h1; subst h1; rfl
        · rcases hnoev e h2 with ⟨act, rfl⟩ | ⟨sol, mac, rfl⟩ <;> first | rfl | trivial
    cases hes1 : es1 with
    | nil => exact hno_ev_branch (fun _ h => by rw [hes1] at h; cases h)
    | cons e0 es_rest =>
      have hk0 := hkind1 e0 (by rw [hes1]; exact List.mem_cons_self)
      have hrest_noev : ∀ e ∈ es_rest,
          (∃ act, e = .nsUnsendable s.now.val (ip6Of env.source) act) ∨
          (∃ sol mac, e = .retargetNa sol mac) := by
        intro e he
        rcases hkind1 e (by rw [hes1]; exact List.mem_cons_of_mem _ he) with ⟨cl, a, _, evict⟩ | rest
        · exact absurd ⟨cl, a, evict⟩ (htail1 e (by rw [hes1]; exact he))
        · exact rest
      rcases hk0 with ⟨cl, v, hv_ne, rfl⟩ | rest
      · -- Leading `.evict s.now.val cl v`: commute before `Step.nd` so `owedUp` matches Rust order!
        rw [hes1] at hrun1'
        obtain ⟨q_mid, hstep_ev, hrun_rest⟩ := hruns_cons hrun1'
        have hdeclinedFalse : declined = false := by
          cases hd : declined
          · rfl
          · have empty := (hdeclined hd).2
            rw [hes1] at empty
            cases empty
        subst declined
        obtain ⟨hq1_up_mid, hq1_cache_mid, hq1_told_mid⟩ := hno_evict_fields hrun_rest hrest_noev
        obtain ⟨q_ev, hstep_ev0, hqev_arp, _, _, _, hqev_own, hqev_routers, hqev_dest, hqev_vars,
          _, hqev_ras, hqev_rca, hqev_dis, hqev_cache_src, hqev_up, hqev_md, hqev_next, hqev_places, hcomm⟩ :=
          commute_evict_before_setObserved inv.clock_eq hm0 hv_ne hstep_ev
        obtain ⟨m_nd, hm_nd⟩ := _root_.Link.Calls.exists_missedAt c q_ev.nd s.now.val
        have hm0_to_mnd : m0 = true → m_nd = true := fun h => hm_nd.mpr (Or.inl (hqev_md.symm ▸ h))
        have hqmid_md_to_mnd : q_mid.nd.missedDeadline = true → m_nd = true := by
          intro hmd
          replace hstep_ev' := LinkStep.evict_iff.mp hstep_ev
          obtain ⟨m_ev, hstep_ev'⟩ := hstep_ev'
          have hmev_t : m_ev = true := by
            have hb := hstep_ev'.body
            cases cl with
            | peer => obtain ⟨_, _, _, _, _, hq⟩ := hb; rw [hq] at hmd; exact hmd
            | send => rcases hb with ⟨_, _, _, _, _, hq⟩ | ⟨_, _, _, _, hq⟩ <;> (rw [hq] at hmd; exact hmd)
            | router => rcases hb with ⟨_, _, _, _, hq⟩ | ⟨_, _, _, hq⟩ | ⟨_, _, hq⟩ <;> (rw [hq] at hmd; exact hmd)
          rcases hstep_ev'.missed.mp hmev_t with h1 | h2
          · exact hm0_to_mnd h1
          · exact hm0_to_mnd (hov_app0 h2)
        have hov_mid : q_mid.nd.Overdue c s.now.val → q_mid.nd.missedDeadline = true ∨ OverdueAnycastNa q_mid.nd s.now.val := by
          intro hov
          replace hstep_ev' := LinkStep.evict_iff.mp hstep_ev
          obtain ⟨m_ev, hstep_ev'⟩ := hstep_ev'
          have hb := hstep_ev'.body
          have hov_qapp : q_app0.nd.Overdue c s.now.val := by
            cases cl with
            | peer => obtain ⟨_, _, _, _, _, hq⟩ := hb; rw [hq] at hov; exact overdue_after_collect (m := m_ev) hov
            | send =>
              rcases hb with ⟨_, _, _, _, _, hq⟩ | ⟨_, _, _, _, hq⟩
              · rw [hq] at hov; exact overdue_after_collect (m := m_ev) hov
              · rw [hq] at hov
                have hov' : ({ (q_app0.nd.setEntry s.now.val v none false) with missedDeadline := m_ev } : _root_.Link.Calls.NdState).Overdue c s.now.val := hov
                exact overdue_after_collect (m := m_ev) hov'
            | router =>
              rcases hb with ⟨_, _, _, _, hq⟩ | ⟨_, _, _, hq⟩ | ⟨_, _, hq⟩
              · rw [hq] at hov; exact overdue_after_collect (m := m_ev) hov
              · rw [hq] at hov
                have hov' : ({ (q_app0.nd.setEntry s.now.val v none false) with missedDeadline := m_ev } : _root_.Link.Calls.NdState).Overdue c s.now.val := hov
                exact overdue_after_collect (m := m_ev) hov'
              · rw [hq] at hov; exact hov
          have hmev_t : m_ev = true := hstep_ev'.missed.mpr (Or.inr hov_qapp)
          left
          cases cl with
          | peer => obtain ⟨_, _, _, _, _, hq⟩ := hb; rw [hq]; exact hmev_t
          | send => rcases hb with ⟨_, _, _, _, _, hq⟩ | ⟨_, _, _, _, hq⟩ <;> (rw [hq]; exact hmev_t)
          | router => rcases hb with ⟨_, _, _, _, hq⟩ | ⟨_, _, _, hq⟩ | ⟨_, _, hq⟩ <;> (rw [hq]; exact hmev_t)
        have hqev_at : q_ev.at s.now.val = q_ev := state_at_eq (by rw [hqev_arp, inv.clock_eq])
        have hqev_rec : _root_.Link.Nd.ReceivesConfiguredFor true (q_ev.nd.rx c s.now.val) ip icmp
            (.accept (LinkNdValidate.bodyView rd.header) os) := by
          have hrx_parts : (q_ev.nd.rx c s.now.val).role = (q.nd.rx c s.now.val).role ∧
              (q_ev.nd.rx c s.now.val).valid = (q.nd.rx c s.now.val).valid ∧
              (q_ev.nd.rx c s.now.val).proxied = (q.nd.rx c s.now.val).proxied ∧
              (q_ev.nd.rx c s.now.val).tentative = (q.nd.rx c s.now.val).tentative ∧
              (q_ev.nd.rx c s.now.val).configuredMtu = (q.nd.rx c s.now.val).configuredMtu :=
            ⟨rfl, by funext a; simp [_root_.Link.Calls.NdState.rx, _root_.Link.Calls.NdState.assigned, hqev_own],
              rfl, by funext a; simp [_root_.Link.Calls.NdState.rx, _root_.Link.Calls.NdState.tentative,
                _root_.Link.Calls.NdState.test, hqev_own], rfl⟩
          obtain ⟨rxRole, rxValid, rxProxied, rxTentative, rxMtu⟩ := hrx_parts
          obtain ⟨hwf, hbody⟩ := hrec
          have hrole_h : (q.nd.rx c s.now.val).role = .host := rfl
          have hrole_ev : (q_ev.nd.rx c s.now.val).role = .host := rfl
          simp only [hrole_h, reduceCtorEq, false_and, ↓reduceIte] at hbody
          rcases hbody with ⟨_, hdisc⟩ | ⟨m, ⟨hwf_m, k, hk, hbr, hredir, hdec⟩, hrest⟩
          · cases hdisc
          · rcases hrest with ⟨ign, hign, hacc⟩ | ⟨_, hdisc⟩
            · have hm_body : m.body = LinkNdValidate.bodyView rd.header := by
                injection hacc with hbm _; exact hbm.symm
              have hbody_ra : ∃ a b c d e f, m.body = .ra a b c d e f := by
                rw [hm_body, hrd_hdr]; exact ⟨_, _, _, _, _, _, rfl⟩
              have hwf_ev : (q_ev.nd.rx c s.now.val).WellFormed := by
                simpa [_root_.Link.Nd.Receiver.WellFormed, rxRole, rxValid,
                  rxProxied, rxTentative, rxMtu] using hwf
              have hbr_ev : _root_.Link.Nd.broken (q_ev.nd.rx c s.now.val) k ip icmp = [] := by
                unfold _root_.Link.Nd.decodeFields at hdec
                split at hdec
                · cases hdec
                · rename_i hlen_ge
                  cases hpo : _root_.Link.Nd.parseOptions (icmp.drop k.fixedLen) with
                  | error _ => rw [hpo] at hdec; cases hdec
                  | ok opts =>
                    rw [hpo, Option.some.injEq] at hdec; subst hdec
                    obtain ⟨_, _, _, _, _, _, hba⟩ := hbody_ra
                    dsimp only at hba
                    unfold _root_.Link.Nd.broken at hbr ⊢
                    simp only [rxRole, hlen_ge, ↓reduceIte, hba] at hbr ⊢
                    exact hbr
              refine ⟨hwf_ev, ?_⟩
              simp only [hrole_ev, reduceCtorEq, false_and, ↓reduceIte]
              refine Or.inr ⟨m, ⟨hwf_ev, k, hk, hbr_ev, fun hr => by rw [rxRole]; exact hredir hr, hdec⟩,
                Or.inl ⟨ign, ?_, ?_⟩⟩
              · intro o ho; simpa [_root_.Link.Nd.mayIgnore, rxRole] using hign o ho
              · simpa [_root_.Link.Nd.mustIgnoreConfigured, rxRole, rxMtu] using hacc
            · cases hdisc
        let n_nd_ev : _root_.Link.Calls.NdState :=
          { q_ev.nd.setObservedEntry s.now.val (ip6Of env.source) (after.map readEntry) false with
            vars := vars', routers := routers_ra, routerPlaces := places_ra, dest := dest_ra,
            ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, routerTold := routerTold }
        have hcache_comm : (q_ev.nd.setObservedEntry s.now.val (ip6Of env.source)
            (after.map readEntry) false).cache = q_mid.nd.cache :=
          congrArg (fun st : _root_.Link.Calls.State => st.nd.cache)
            (hcomm vars' routers_ra places_ra dest_ra ras_ra rca_ra owedUp_ra m_nd)
        have n_nd_ev_default : n_nd_ev.DefaultRouter selected :=
          hdefault_of_cache n_nd_ev rfl (hcache_comm.trans hq1_cache_mid.symm) rfl
            (by rw [hq1_next]; exact hqev_next)
        have hqev_told_mid : q_ev.nd.routerTold = q_mid.nd.routerTold := by
          have ht := congrArg (fun st : _root_.Link.Calls.State => st.nd.routerTold)
            (hcomm vars' routers_ra places_ra dest_ra ras_ra rca_ra owedUp_ra m_nd)
          simpa [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry] using ht
        have hqev_told := hqev_told_mid.trans hq1_told_mid.symm
        let n_base_ev := { n_nd_ev with owedUp := q_ev.nd.owedUp, routerTold := q_ev.nd.routerTold }
        have hreported_ev := hnotice n_base_ev rfl (hqev_up.trans hq1_up_mid.symm) hqev_told
        change n_nd_ev = _ at hreported_ev
        let q_nd_ev : _root_.Link.Calls.State := { q_ev with nd := { n_nd_ev with missedDeadline := m_nd } }
        have hstep_nd_ev : _root_.Link.Calls.Step c q_ev ev_nd q_nd_ev := by
          refine LinkStep.nd_iff.mpr ⟨m_nd, { clock_le := by rw [hqev_arp, inv.clock_eq], ethernet := inv.bareIp_false, carries := hcarries, recognized := hrecog, receives := ?_, missed := hm_nd, outcome := ⟨n_nd_ev, ?_, ?_, ?_⟩ }⟩
          · simp only [hqev_dis, inv.ipv6_enabled, hqev_own, hident, hnlb, hnmc, and_self, inv.configured_mtu_bound, inv.enhancedDad_c, Bool.true_or, ↓reduceIte]; exact hqev_rec
          · simp only [hrd_hdr, LinkNdValidate.bodyView, _root_.Link.Calls.Accepts,
              inv.configured_mtu_bound, _root_.Link.Calls.NdState.WithObservation, _root_.Link.Calls.NdState.observe,
              Bool.false_eq_true, false_implies, true_and, ↓reduceIte]
            refine ⟨reach_new.val, vars', by rw [hqev_vars]; exact hbase_match ▸ hreach_rok,
              by rw [hqev_vars, ← deviceMtuMatch]; exact hvars'_eq, ?_⟩
            have hrf_ev : _root_.Link.Calls.routersFull c q_ev.nd s.now.val ↔ _root_.Link.Calls.routersFull c q.nd s.now.val := by
              simp [_root_.Link.Calls.routersFull, hqev_routers]
            cases hfo : fullOmit
            · right
              have hnot : ¬ (q_ev.nd.routers ip.src = none ∧ 0 < lifetime.val ∧
                  _root_.Link.Calls.routersFull c q_ev.nd s.now.val) := by
                rw [hip_src, hqev_routers, hrf_ev]; intro h; have := hfull_q.mpr h; rw [hfo] at this; cases this
              refine ⟨hnot, ?_, ?_⟩
              · apply defaultRouter_congr n_nd_ev_default
                · simp [n_nd_ev, hip_src, hqev_routers, routers_ra, dl_ra, hfo]
                · intro a _
                  simp only [n_nd_ev, hip_src, hqev_cache_src, hra_eq]
                · simp [n_nd_ev, hip_src, hqev_routers, hqev_places, places_ra, dl_ra, hfo,
                    _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
                · rfl
              · simpa [n_base_ev, n_nd_ev, hip_src, hra_eq, hqev_cache_src, hqev_routers, hqev_dest, hqev_places,
                  hqev_ras, hqev_rca, hqev_vars, dl_ra, routers_ra, places_ra, dest_ra, ras_ra, rca_ra, hfo, listed, changed,
                  hqev_told.trans hq1_told, _root_.Link.Calls.NdState.setObservedEntry,
                  _root_.Link.Calls.NdState.setEntry] using! hreported_ev
            · left
              obtain ⟨hnone, hpos, hrf⟩ := hfull_q.mp hfo
              refine ⟨by rw [hqev_routers, hip_src]; exact hnone, hpos, hrf_ev.mpr hrf, ?_, ?_⟩
              · apply defaultRouter_congr n_nd_ev_default
                · simp [n_nd_ev, hqev_routers, routers_ra, hfo]
                · intro a _
                  simp only [n_nd_ev, hip_src, hqev_cache_src, hra_eq]
                · simp [n_nd_ev, hqev_places, places_ra, hfo, _root_.Link.Calls.NdState.setObservedEntry,
                    _root_.Link.Calls.NdState.setEntry]
                · rfl
              · simpa [n_base_ev, n_nd_ev, hip_src, hra_eq, hqev_cache_src, hqev_routers, hqev_dest, hqev_places,
                  hqev_ras, hqev_rca, hqev_vars, routers_ra, places_ra, dest_ra, ras_ra, rca_ra, hfo, listed, changed,
                  _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry] using! hreported_ev
          · simp [n_nd_ev, hqev_dis, inv.ipv6_enabled, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
          · have hm_or_ev : (q_ev.nd.missedDeadline || m_nd) = m_nd := by
              rw [hqev_md]; cases hm0v : m0 with | false => simp | true => simp [hm0_to_mnd hm0v]
            simp only [hrd_hdr, LinkNdValidate.bodyView, q_nd_ev, hqev_at]
            simp [n_nd_ev, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hm_or_ev]
        have hqnd_eq_mid : q_nd_ev =
            { q_mid with nd := { q_mid.nd with
              vars := vars', routers := routers_ra, routerPlaces := places_ra, dest := dest_ra,
              ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, routerTold := routerTold, missedDeadline := m_nd } } :=
          congrArg (fun st : _root_.Link.Calls.State => { st with nd := { st.nd with routerTold := routerTold } })
            (hcomm vars' routers_ra places_ra dest_ra ras_ra rca_ra owedUp_ra m_nd)
        obtain ⟨m1_ra, hm1_ra, hov1_ra, hrun_rest_lift⟩ :=
          lift_runs_ra_fields vars' routers_ra places_ra dest_ra ras_ra rca_ra owedUp_ra routerTold m_nd hqmid_md_to_mnd hov_mid hrun_rest
            (fun e he => by
              rcases hrest_noev e he with ⟨act, rfl⟩ | ⟨sol, mac, rfl⟩
              · exact Or.inl ⟨ip6Of env.source, act, rfl⟩
              · exact Or.inr ⟨sol, mac, rfl⟩)
        have hsil_rest : ∀ e ∈ es_rest, SilentAt c s.now.val e := fun e he => by
          rcases hrest_noev e he with ⟨act, rfl⟩ | ⟨sol, mac, rfl⟩
          · exact nd_step_silent_of_nsUnsendable
          · exact nd_step_silent_of_retargetNa
        refine ⟨[.evict s.now.val cl v, ev_nd] ++ es_rest, m1_ra, hm1_ra, hov1_ra,
          runs_append (runs_append (runs_single hstep_ev0) (runs_single (hqnd_eq_mid ▸ hstep_nd_ev))) hrun_rest_lift,
          by rw [List.flatMap_append, flatMap_silent_below hsil_rest]; rfl,
          by rw [List.flatMap_append, flatMap_silent_above hsil_rest]; rfl,
          by rw [List.flatMap_append, flatMap_silent_up hsil_rest]; rfl,
          by rw [List.flatMap_append, flatMap_silent_down hsil_rest]; rfl, ?_, ?_⟩
        · intro e he
          rcases List.mem_append.mp he with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | h1'
            · exact Or.inr rfl
            · simp only [List.mem_singleton] at h1'; subst h1'; exact Or.inr rfl
          · exact (hsil_rest e h2).time_eq
        · intro e he
          rcases List.mem_append.mp he with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | h1'
            · rfl
            · simp only [List.mem_singleton] at h1'; subst h1'; rfl
          · rcases hrest_noev e h2 with ⟨act, rfl⟩ | ⟨sol, mac, rfl⟩ <;> first | rfl | trivial
      · exact hno_ev_branch fun e he => by
          rw [hes1] at he
          rcases List.mem_cons.mp he with rfl | ht
          · exact rest
          · exact hrest_noev e ht
  obtain ⟨es_pre, m1_ra, hm1_ra, -, hrun_pre, hpre_bel, hpre_ab, hpre_up, hpre_dn, hpre_tm, hpre_cl⟩ :=
    hnd_and_lift
  have hm_rl_mono : q1_rl.nd.missedDeadline = true → m1_ra = true := by
    rw [hq1_rl_eq]; exact hm1_ra
  let q_final : _root_.Link.Calls.State :=
    { q1_rl with nd := { q1_rl.nd with
      vars := vars', ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, routerTold := routerTold, missedDeadline := m1_ra } }
  have hrun_total : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre q_final := by
    simpa [q_final, hq1_rl_eq] using hrun_pre
  -- Step 6: `solicit_at` update + optional `refresh_deadlines` + `next_due`
  let s4 : ArrayLink :=
    if lifetime != 0#u16 then { s3 with nd := { s3.nd with solicit_at := core.num.U64.MAX } } else s3
  have hs4_fields : RouterRefreshFields s4 s1_rl s3 s4 base_new reach_new retrans_new hop_new mtu_new seed_new ∧
      s4.due = s1_rl.due ∧ s4.nd.own = s1_rl.nd.own ∧ s4.nd.cache = s1_rl.nd.cache := by
    by_cases h0 : (lifetime != 0#u16) = true <;>
      simp only [s4, h0, ↓reduceIte, Bool.false_eq_true] <;>
      rw [hs3_eq] <;> dsimp only [withAdvertisedValues, nd_vars] <;> exact ⟨by constructor <;> first | rfl | frame_same, rfl, rfl, rfl⟩
  obtain ⟨hs4_f, hs4_due, hs4_own, hs4_cache⟩ := hs4_fields
  have hbc4 : s4.ipv4_broadcasts = s1_rl.ipv4_broadcasts := by
    have h3 : s3.ipv4_broadcasts = s1_rl.ipv4_broadcasts := by
      rw [hs3_eq]
      rfl
    by_cases h0 : (lifetime != 0#u16) = true <;> simp only [s4, h0, ↓reduceIte, Bool.false_eq_true] <;> exact h3
  have hbcl4 : s4.broadcasts_len = s1_rl.broadcasts_len := by
    have h3 : s3.broadcasts_len = s1_rl.broadcasts_len := by
      rw [hs3_eq]
      rfl
    by_cases h0 : (lifetime != 0#u16) = true <;> simp only [s4, h0, ↓reduceIte, Bool.false_eq_true] <;> exact h3
  have hs4_sol : s4.nd.solicit_at = if lifetime != 0#u16 then core.num.U64.MAX else s1_rl.nd.solicit_at := by
    have hs3_sol : s3.nd.solicit_at = s1_rl.nd.solicit_at := by
      rw [hs3_eq]
      rfl
    by_cases h0 : (lifetime != 0#u16) = true <;> simp [s4, h0, hs3_sol]
  have hcool4 : NdCooldownInv s4.nd.cache.val s4.now.val q_final.nd := by
    rw [hs4_f.keeps.now, hs4_cache]
    exact inv1_rl.nd_cooldown
  have hs_final_exists :
      ∃ s_fin : ArrayLink,
        LinkEffect.RaDeadlines Mem s4
          (LinkEffect.raTimingChanged reachable s1.nd.base_reachable_ms retrans_timer) s_fin ∧
        RsFieldsPreserved s s_fin ∧
        StateInv c s_fin q_final := by
    -- Helper to assemble `StateInv c sf q_final` once deadlines & due_bound match
    have hmk_inv : ∀ (sf : ArrayLink),
        sf = { s4 with nd := { s4.nd with own := sf.nd.own, cache := sf.nd.cache }, due := sf.due } →
        (∀ j < 4, ∀ o, s4.nd.own.val[j]? = some o →
          ∃ o', sf.nd.own.val[j]? = some o' ∧
            o' = { o with deadline := o'.deadline } ∧
            (j < s4.nd.own_len.val ∧ o.state = .Tentative →
              o'.deadline.val = dadDeadlineVal o retrans_new) ∧
            (¬ (j < s4.nd.own_len.val ∧ o.state = .Tentative) → o' = o)) →
        (∀ j < 8, ∀ n, s4.nd.cache.val[j]? = some n →
          ∃ n', sf.nd.cache.val[j]? = some n' ∧
            n' = { n with deadline := n'.deadline } ∧
            (n.address ≠ 0#u128 ∧ n.failed = false → n'.deadline.val = cacheDeadline sf.nd n') ∧
            (n.address = 0#u128 ∨ n.failed = true → n' = n)) →
        dueBound sf →
        NdCooldownInv sf.nd.cache.val sf.now.val q_final.nd →
        StateInv c sf q_final := by
      intro sf hsf_eq hown_ref hcache_ref hdue_sf hcool
      have hsf_f : RouterRefreshFields sf s1_rl s3 s4 base_new reach_new retrans_new hop_new mtu_new seed_new := by
        rw [hsf_eq]
        exact {
          keeps := by frame_same using hs4_f.keeps
          owed_up := hs4_f.owed_up
          owed_up_len := hs4_f.owed_up_len
          router_told := hs4_f.router_told
          nd_base_reachable_ms := hs4_f.nd_base_reachable_ms
          nd_reachable_ms := hs4_f.nd_reachable_ms
          nd_retrans_ms := hs4_f.nd_retrans_ms
          nd_cur_hop_limit := hs4_f.nd_cur_hop_limit
          nd_link_mtu := hs4_f.nd_link_mtu
          nd_solicit_at := rfl
          nd_random := hs4_f.nd_random }
      have hown_get : ∀ j < 4, ∀ o', sf.nd.own.val[j]? = some o' →
          ∃ o, s1_rl.nd.own.val[j]? = some o ∧ o' = { o with deadline := o'.deadline } ∧
            (j < s1_rl.nd.own_len.val ∧ o.state = .Tentative →
              o'.deadline.val = dadDeadlineVal o retrans_new) ∧
            (¬ (j < s1_rl.nd.own_len.val ∧ o.state = .Tentative) → o' = o) := by
        intro j hj o' ho'
        have hlen4 : s4.nd.own.val.length = 4 := s4.nd.own.property
        let o := s4.nd.own.val[j]'(by omega)
        have ho : s4.nd.own.val[j]? = some o := List.getElem?_eq_getElem (by omega)
        obtain ⟨o'', ho'', heq1, h1, h2⟩ := hown_ref j hj o ho
        rw [ho'] at ho''; cases ho''
        rw [hs4_own] at ho
        rw [hs4_f.keeps.nd_own_len] at h1 h2
        exact ⟨o, ho, heq1, h1, h2⟩
      have hcache_get : ∀ j < 8, ∀ n', sf.nd.cache.val[j]? = some n' →
          ∃ n, s1_rl.nd.cache.val[j]? = some n ∧ n' = { n with deadline := n'.deadline } ∧
            (n.address ≠ 0#u128 ∧ n.failed = false → n'.deadline.val = cacheDeadline sf.nd n') ∧
            (n.address = 0#u128 ∨ n.failed = true → n' = n) := by
        intro j hj n' hn'
        have hlen8 : s4.nd.cache.val.length = 8 := s4.nd.cache.property
        let n := s4.nd.cache.val[j]'(by omega)
        have hn : s4.nd.cache.val[j]? = some n := List.getElem?_eq_getElem (by omega)
        obtain ⟨n'', hn'', heq1, h1, h2⟩ := hcache_ref j hj n hn
        rw [hn'] at hn''; cases hn''
        rw [hs4_cache] at hn
        exact ⟨n, hn, heq1, h1, h2⟩
      have hown_len_eq : sf.nd.own_len = s1_rl.nd.own_len := hsf_f.keeps.nd_own_len
      have hown_addr_map : (sf.nd.own.val.take sf.nd.own_len.val).map nd.Own.address =
          (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).map nd.Own.address := by
        apply List.ext_getElem
        · simp [hown_len_eq, sf.nd.own.property, s1_rl.nd.own.property]
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_take]
          have hi4 : i < 4 := by
            have := inv1_rl.own_len_le
            simp only [List.length_map, List.length_take, sf.nd.own.property, hown_len_eq] at h1; omega
          have ho' := List.getElem?_eq_getElem (by rw [sf.nd.own.property]; exact hi4)
          obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 _ ho'
          have ho_g := List.getElem?_eq_getElem (by rw [s1_rl.nd.own.property]; exact hi4)
          rw [ho] at ho_g; cases ho_g
          rw [heq]
      have hown_fm : (sf.nd.own.val.take sf.nd.own_len.val).filterMap ((fun o =>
            match o.state with
            | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
            | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
            | .Duplicate => none) : nd.Own → Option _root_.Link.Nd.Host.OwnAddress) =
          (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).filterMap ((fun o =>
            match o.state with
            | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
            | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
            | .Duplicate => none) : nd.Own → Option _root_.Link.Nd.Host.OwnAddress) := by
        have hlen_t : (sf.nd.own.val.take sf.nd.own_len.val).length =
            (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).length := by
          simp [hown_len_eq, sf.nd.own.property, s1_rl.nd.own.property]
        have hgen : ∀ (l1 l2 : List nd.Own), l1.length = l2.length →
            (∀ i (h1 : i < l1.length) (h2 : i < l2.length),
              (l1[i]'h1).address = (l2[i]'h2).address ∧
              (l1[i]'h1).anycast = (l2[i]'h2).anycast ∧
              (l1[i]'h1).state = (l2[i]'h2).state ∧
              (l1[i]'h1).dad = (l2[i]'h2).dad) →
            l1.filterMap ((fun o =>
              match o.state with
              | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
              | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
              | .Duplicate => none) : nd.Own → Option _root_.Link.Nd.Host.OwnAddress) =
            l2.filterMap ((fun o =>
              match o.state with
              | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
              | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
              | .Duplicate => none) : nd.Own → Option _root_.Link.Nd.Host.OwnAddress) := by
          intro l1
          induction l1 with
          | nil => intro l2 hl _; cases l2 <;> [rfl; simp at hl]
          | cons a1 t1 ih =>
            intro l2 hl hall
            cases l2 with
            | nil => simp at hl
            | cons a2 t2 =>
              have h0 := hall 0 (by simp) (by simp)
              simp only [List.getElem_cons_zero] at h0
              have htl := ih t2 (by simpa using hl) (fun i h1 h2 => by
                have h := hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
                simpa only [List.getElem_cons_succ] using h)
              simp only [List.filterMap_cons, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, htl]
        apply hgen _ _ hlen_t
        intro i h1 h2
        have hi4 : i < 4 := by
          have := inv1_rl.own_len_le
          simp only [List.length_take, sf.nd.own.property, hown_len_eq] at h1; omega
        have ho' := List.getElem?_eq_getElem (by rw [sf.nd.own.property]; exact hi4)
        obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 _ ho'
        have ho_g := List.getElem?_eq_getElem (by rw [s1_rl.nd.own.property]; exact hi4)
        rw [ho] at ho_g; cases ho_g
        simp only [List.getElem_take]; rw [heq]; exact ⟨rfl, rfl, rfl, rfl⟩
      have hcache_equiv : ∀ (f1 : nd.Neighbour6 → Bool), (∀ n d, f1 { n with deadline := d } = f1 n) →
          sf.nd.cache.val.countP f1 = s1_rl.nd.cache.val.countP f1 := by
        intro f1 hinv_d
        have hgen : ∀ (l1 l2 : List nd.Neighbour6), l1.length = l2.length →
            (∀ i (h1 : i < l1.length) (h2 : i < l2.length), f1 (l1[i]'h1) = f1 (l2[i]'h2)) →
            l1.countP f1 = l2.countP f1 := by
          intro l1
          induction l1 with
          | nil => intro l2 hl _; cases l2 <;> [rfl; simp at hl]
          | cons a1 t1 ih =>
            intro l2 hl hall
            cases l2 with
            | nil => simp at hl
            | cons a2 t2 =>
              have h0 := hall 0 (by simp) (by simp)
              simp only [List.getElem_cons_zero] at h0
              have htl := ih t2 (by simpa using hl) (fun i h1 h2 => by
                have h := hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
                simpa only [List.getElem_cons_succ] using h)
              simp only [List.countP_cons, h0, htl]
        apply hgen _ _ (by rw [sf.nd.cache.property, s1_rl.nd.cache.property])
        intro i h1 h2
        have hi8 : i < 8 := by rw [sf.nd.cache.property] at h1; exact h1
        have hn' := List.getElem?_eq_getElem h1
        obtain ⟨n, hn, heq, -, -⟩ := hcache_get i hi8 _ hn'
        have hn_g := List.getElem?_eq_getElem h2
        rw [hn] at hn_g; cases hn_g
        rw [heq, hinv_d]
      have hcache_find : ∀ a : _root_.Link.Nd.Ip6,
          (sf.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) =
          (s1_rl.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
        intro a
        have hgen : ∀ (l1 l2 : List nd.Neighbour6), l1.length = l2.length →
            (∀ i (h1 : i < l1.length) (h2 : i < l2.length),
              (l1[i]'h1).address = (l2[i]'h2).address ∧ (l1[i]'h1).entry = (l2[i]'h2).entry ∧
                (l1[i]'h1).failed = (l2[i]'h2).failed) →
            (l1.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) =
            (l2.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
          intro l1
          induction l1 with
          | nil => intro l2 hl _; cases l2 <;> [rfl; simp at hl]
          | cons a1 t1 ih =>
            intro l2 hl hall
            cases l2 with
            | nil => simp at hl
            | cons a2 t2 =>
              have h0 := hall 0 (by simp) (by simp)
              simp only [List.getElem_cons_zero] at h0
              simp only [List.find?_cons, h0.1]
              split
              · simp only [Option.bind_some, h0.2.1, h0.2.2]
              · exact ih t2 (by simpa using hl) (fun i h1 h2 => by
                  have h := hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
                  simpa only [List.getElem_cons_succ] using h)
        apply hgen _ _ (by rw [sf.nd.cache.property, s1_rl.nd.cache.property])
        intro i h1 h2
        have hi8 : i < 8 := by rw [sf.nd.cache.property] at h1; exact h1
        have hn' := List.getElem?_eq_getElem h1
        obtain ⟨n, hn, heq, -, -⟩ := hcache_get i hi8 _ hn'
        have hn_g := List.getElem?_eq_getElem h2
        rw [hn] at hn_g; cases hn_g
        rw [heq]; exact ⟨rfl, rfl, rfl⟩
      have hcache_owedNs :
          (sf.nd.cache.val.filterMap fun n =>
            if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) =
          (s1_rl.nd.cache.val.filterMap fun n =>
            if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
        have hgen : ∀ (l1 l2 : List nd.Neighbour6), l1.length = l2.length →
            (∀ i (h1 : i < l1.length) (h2 : i < l2.length),
              (l1[i]'h1).address = (l2[i]'h2).address ∧ (l1[i]'h1).want_ns = (l2[i]'h2).want_ns) →
            (l1.filterMap fun n =>
              if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) =
            (l2.filterMap fun n =>
              if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
          intro l1
          induction l1 with
          | nil => intro l2 hl _; cases l2 <;> [rfl; simp at hl]
          | cons a1 t1 ih =>
            intro l2 hl hall
            cases l2 with
            | nil => simp at hl
            | cons a2 t2 =>
              have h0 := hall 0 (by simp) (by simp)
              simp only [List.getElem_cons_zero] at h0
              have htl := ih t2 (by simpa using hl) (fun i h1 h2 => by
                have h := hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
                simpa only [List.getElem_cons_succ] using h)
              simp only [List.filterMap_cons, h0.1, h0.2, htl]
        apply hgen _ _ (by rw [sf.nd.cache.property, s1_rl.nd.cache.property])
        intro i h1 h2
        have hi8 : i < 8 := by rw [sf.nd.cache.property] at h1; exact h1
        have hn' := List.getElem?_eq_getElem h1
        obtain ⟨n, hn, heq, -, -⟩ := hcache_get i hi8 _ hn'
        have hn_g := List.getElem?_eq_getElem h2
        rw [hn] at hn_g; cases hn_g
        rw [heq]; exact ⟨rfl, rfl⟩
      have hnow_eq : sf.now = s.now := hsf_f.keeps.now.trans (by rw [hs1_rl_eq]; exact hs1_now)
      refine
        (LinkStateFrame.inv_frame inv1_rl [.medium, .ipv4Broadcasts, .owed, .owedStart, .owedLen, .owedUp, .owedUpStart, .owedUpLen, .due, .ndOwn, .ndOwnLen, .ndCache, .ndRouters, .ndBaseReachableMs, .ndReachableMs, .ndRetransMs, .ndCurHopLimit, .ndLinkMtu, .ndSolicitations, .ndSolicitAt, .ndRandom, .ndGeneration, .ndDests, .ndEnabled, .ndEnabledAt, .ndRsDelay, .ndLastRs, .ndNsUnheld, .ndDestNext, .ndRouterTold] [.ndCache, .ndOwn, .ndRouters, .ndVars, .ndRas, .ndEnabled, .ndOwedUp, .ndRetransChangedAt, .ndMissedDeadline, .ndRouterTold]
          (by frame_same using hsf_f.keeps)
          (by frame_same [hq1_rl_eq, hq1_rd.2.2.2.1])
          (by
            state_frame_rest
            case random =>
              rw [hsf_f.nd_random]; exact hseed_ok
            case medium =>
              exact hsf_f.keeps.medium.trans inv1_rl.medium
            case stationBroadcasts =>
              rw [hsf_eq]; show ArpBroadcastsAgree s4 c.station; unfold ArpBroadcastsAgree; rw [hbc4, hbcl4]
              exact inv1_rl.station_broadcasts
            case owedStartLt =>
              rw [hsf_f.keeps.owed_start]; exact inv1_rl.owed_start_lt
            case owedLenLe =>
              rw [hsf_f.keeps.owed_len]; exact inv1_rl.owed_len_le
            case deferredNowFresh =>
              exact deferredNowFresh_of_sublist inv1_rl.deferred_now_fresh hsf_f.keeps.now
                hsf_f.keeps.last_deferral hsf_f.keeps.prior_deferral
                (fun o ho => by rwa [hsf_f.keeps.owed, hsf_f.keeps.owed_start, hsf_f.keeps.owed_len] at ho)
            case owedArpRel =>
              rw [hsf_f.keeps.address, hsf_f.keeps.owed, hsf_f.keeps.owed_start, hsf_f.keeps.owed_len]
              exact inv1_rl.owed_arp_rel
            case owedNdRel =>
              obtain ⟨dr, lv, hperm, hdrop, hlive_nd⟩ := inv1_rl.owed_nd_rel
              refine ⟨dr, lv, hperm, ?_, ?_⟩
              · intro x hx
                rcases hdrop x hx with hmd | hright
                · exact Or.inl (hm_rl_mono hmd)
                · exact Or.inr (by rw [hsf_f.keeps.now]; exact hright)
              · rw [hsf_f.keeps.address, hsf_f.keeps.owed, hsf_f.keeps.owed_start, hsf_f.keeps.owed_len]
                exact hlive_nd.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h
            case owedUpStartLt =>
              rw [hsf_f.keeps.owed_up_start]; exact inv1_rl.owed_up_start_lt
            case owedUpLenLe =>
              rw [hsf_f.owed_up_len]; exact hs3_up_le
            case routerTold =>
              exact (congrArg routerOf hsf_f.router_told).symm
            case owedUpEq =>
              have hst_eq : sf.owed_up_start = s3.owed_up_start := by
                rw [hsf_f.keeps.owed_up_start, hs3_eq]
                rfl
              rw [hsf_f.owed_up, hsf_f.owed_up_len, hst_eq]
            case ownLenLe =>
              rw [hown_len_eq]; exact inv1_rl.own_len_le
            case ownNonzero =>
              intro i hi o' ho'
              rw [hown_len_eq] at hi
              have hi4 : i < 4 := by have := inv1_rl.own_len_le; omega
              obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 o' ho'
              rw [heq]; exact inv1_rl.own_nonzero i hi o ho
            case ownNodup =>
              rw [hown_addr_map]; exact inv1_rl.own_nodup
            case ownEq =>
              exact inv1_rl.own_eq.trans hown_fm.symm
            case dupsMem =>
              intro a
              rw [inv1_rl.dups_mem a]
              have hlen_t : (sf.nd.own.val.take sf.nd.own_len.val).length =
                  (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).length := by
                simp [hown_len_eq, sf.nd.own.property, s1_rl.nd.own.property]
              constructor
              · rintro ⟨o, hom, hst, ha⟩
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hom
                have hi4 : i < 4 := by
                  have := inv1_rl.own_len_le
                  simp only [List.length_take, s1_rl.nd.own.property] at hi; omega
                have ho_g : s1_rl.nd.own.val[i]? = some ((s1_rl.nd.own.val.take s1_rl.nd.own_len.val)[i]'hi) := by
                  rw [List.getElem_take, List.getElem?_eq_getElem (by rw [s1_rl.nd.own.property]; exact hi4)]
                have hi' : i < (sf.nd.own.val.take sf.nd.own_len.val).length := by omega
                let o' := (sf.nd.own.val.take sf.nd.own_len.val)[i]'hi'
                have ho'_g : sf.nd.own.val[i]? = some o' := by
                  simp only [o', List.getElem_take]
                  exact List.getElem?_eq_getElem (by rw [sf.nd.own.property]; exact hi4)
                obtain ⟨o0, ho0, heq, -, -⟩ := hown_get i hi4 o' ho'_g
                rw [ho_g] at ho0; cases ho0
                exact ⟨o', List.getElem_mem hi', by rw [heq]; exact hst, by rw [heq]; exact ha⟩
              · rintro ⟨o', hom', hst', ha'⟩
                obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hom'
                have hi4 : i < 4 := by
                  have := inv1_rl.own_len_le
                  simp only [List.length_take, sf.nd.own.property, hown_len_eq] at hi'; omega
                have ho'_g : sf.nd.own.val[i]? = some ((sf.nd.own.val.take sf.nd.own_len.val)[i]'hi') := by
                  rw [List.getElem_take, List.getElem?_eq_getElem (by rw [sf.nd.own.property]; exact hi4)]
                obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 _ ho'_g
                have hi : i < (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).length := by omega
                have ho_m : o ∈ s1_rl.nd.own.val.take s1_rl.nd.own_len.val := by
                  have hteq : (s1_rl.nd.own.val.take s1_rl.nd.own_len.val)[i]'hi = o := by
                    rw [List.getElem_take]
                    exact Option.some.inj (by rw [← ho, List.getElem?_eq_getElem (by rw [s1_rl.nd.own.property]; exact hi4)])
                  rw [← hteq]; exact List.getElem_mem hi
                exact ⟨o, ho_m, by rw [heq] at hst'; exact hst', by rw [heq] at ha'; exact ha'⟩
            case ownDadInv =>
              exact (own_inv_after_refresh inv1_rl retrans_new hown_len_eq
                  hsf_f.keeps.now hsf_f.nd_retrans_ms rfl rfl rfl
                  hown_get).1
            case ownRefusedInv =>
              exact (own_inv_after_refresh inv1_rl retrans_new hown_len_eq
                  hsf_f.keeps.now hsf_f.nd_retrans_ms rfl rfl rfl
                  hown_get).2
            case ownNonceInv =>
              intro i hi o' ho' htent'
              rw [hown_len_eq] at hi
              have hi4 : i < 4 := by have := inv1_rl.own_len_le; omega
              obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 o' ho'
              rw [heq] at htent' ⊢
              exact inv1_rl.own_nonce_inv i hi o ho htent'
            case activeCountLt =>
              unfold activeCount
              rw [hcache_equiv _ (fun _ _ => rfl)]
              exact inv1_rl.active_count_le
            case cacheNodup =>
              intro i j hi hj hij n1' n2' hn1' hn2' h1nz h2nz
              obtain ⟨n1, hn1, heq1, -, -⟩ := hcache_get i hi n1' hn1'
              obtain ⟨n2, hn2, heq2, -, -⟩ := hcache_get j hj n2' hn2'
              rw [heq1] at h1nz ⊢; rw [heq2] at h2nz ⊢
              exact inv1_rl.cache_nodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
            case cacheNonmcast =>
              intro n' hn' hnz
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
              have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
              obtain ⟨n, hn, heq, -, -⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
              rw [heq] at hnz ⊢
              exact inv1_rl.cache_nonmcast n (List.mem_of_getElem? hn) hnz
            case cacheEq =>
              intro a; rw [hcache_find a]; exact inv1_rl.cache_eq a
            case cacheFields =>
              intro n' hn' hnz
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
              have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
              obtain ⟨n, hn, heq, hdl, -⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
              have hnz0 : n.address ≠ 0#u128 := by rw [heq] at hnz; exact hnz
              have hcf := inv1_rl.cache_fields n (List.mem_of_getElem? hn) hnz0
              rw [hsf_f.keeps.now]
              refine { since_eq := ?_, since_le := ?_, sent_eq := ?_, sent_le := ?_, unicast_resolved := ?_,
                       multicast_incomplete := ?_, want_ns_sent := ?_, not_loopback := ?_, spaced_le := ?_,
                       deadline_eq := fun hnf => hdl ⟨hnz0, by rw [heq] at hnf; exact hnf⟩ } <;> rw [heq]
              exacts [hcf.since_eq, hcf.since_le, hcf.sent_eq, hcf.sent_le, hcf.unicast_resolved,
                hcf.multicast_incomplete, hcf.want_ns_sent, hcf.not_loopback, hcf.spaced_le]
            case cacheFailed =>
              intro n' hn' hnz hfl
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
              have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
              obtain ⟨n, hn, heq, -, hsame⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
              have hfl0 : n.failed = true := by rw [heq] at hfl; exact hfl
              rw [hsame (Or.inr hfl0)] at hnz ⊢
              exact inv1_rl.cache_failed n (List.mem_of_getElem? hn) hnz hfl0
            case ndCooldown =>
              exact hcool
            case owedNsPerm =>
              rw [hcache_owedNs]; exact inv1_rl.owedNs_perm
            case nsTimesBound =>
              intro a t ht
              rcases inv1_rl.nsTimes_bound a t ht with ⟨n, hn, hnz, ha, l, hl, hle⟩ | h2
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
                have hj8 : j < 8 := by rw [s1_rl.nd.cache.property] at hj; exact hj
                have hlt' : j < sf.nd.cache.val.length := by rw [sf.nd.cache.property]; exact hj8
                obtain ⟨n0, hn0, heq, -, -⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hlt')
                have hge := List.getElem?_eq_getElem hj
                rw [hn0] at hge; cases hge
                exact Or.inl ⟨sf.nd.cache.val[j]'hlt', List.getElem_mem hlt',
                  by rw [heq]; exact hnz, by rw [heq]; exact ha, l, by rw [heq]; exact hl, hle⟩
              · rw [hsf_f.keeps.nd_ns_unheld]
                refine Or.inr ⟨fun n' hn' hnz' => ?_, h2.2⟩
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
                have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
                obtain ⟨n, hn, heq, -, -⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
                rw [heq] at hnz' ⊢
                exact h2.1 n (List.mem_of_getElem? hn) hnz'
            case nsUnheldLe =>
              rw [hsf_f.keeps.now,
                hsf_f.keeps.nd_ns_unheld]
              exact inv1_rl.ns_unheld_le
            case cacheSpacedLeSince =>
              intro n' hn' hnz l hl
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
              have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
              obtain ⟨n, hn, heq, -, -⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
              rw [heq] at hnz hl ⊢
              exact inv1_rl.cache_spaced_le_since n (List.mem_of_getElem? hn) hnz l hl
            case retransChangedAtLe =>
              rw [hnow_eq]
              simp only [q_final, rca_ra]
              split
              · exact le_refl _
              · exact inv.retransChangedAt_le
            case routersNodup =>
              rw [hsf_f.keeps.nd_routers]; exact inv1_rl.routers_nodup
            case routersEq =>
              rw [hsf_f.keeps.nd_routers]; exact inv1_rl.routers_eq
            case routerPlaces =>
              rw [hsf_f.keeps.nd_routers]; exact inv1_rl.router_places
            case routersFields =>
              rw [hsf_f.keeps.nd_routers, hsf_f.keeps.now]
              exact inv1_rl.routers_fields
            case destsNodup =>
              rw [hsf_f.keeps.nd_dests]; exact inv1_rl.dests_nodup
            case destsNonmcast =>
              rw [hsf_f.keeps.nd_dests]; exact inv1_rl.dests_nonmcast
            case destNextLt =>
              rw [hsf_f.keeps.nd_dest_next]; exact inv1_rl.dest_next_lt
            case destsEq =>
              rw [hsf_f.keeps.nd_dests]; exact inv1_rl.dests_eq
            case varsEq =>
              simp only [q_final, vars']
              rw [hsf_f.nd_base_reachable_ms,
                hsf_f.nd_reachable_ms,
                hsf_f.nd_retrans_ms,
                hsf_f.nd_cur_hop_limit,
                hsf_f.nd_link_mtu]
            case mtuBounds =>
              rw [hsf_f.nd_link_mtu, hsf_f.keeps.device_mtu, hs1_rl_eq, hs1_eq]; exact hmtu_bounds'
            case retransBounds =>
              rw [hsf_f.nd_retrans_ms]; exact hretrans_bounds'
            case reachableBounds =>
              rw [hsf_f.nd_base_reachable_ms,
                hsf_f.nd_reachable_ms]
              exact ⟨hreach_pos, hbase_le, hreach_rok⟩
            case enabledEq =>
              rw [hsf_f.keeps.nd_enabled,
                hsf_f.keeps.nd_enabled_at]
              exact inv1_rl.enabled_eq
            case enabledInv =>
              rw [hsf_f.keeps.now,
                hsf_f.keeps.nd_solicitations,
                hsf_f.keeps.nd_enabled,
                hsf_f.keeps.nd_enabled_at,
                hsf_f.keeps.nd_rs_delay]
              exact inv1_rl.enabled_inv
            case rsLen =>
              rw [hsf_f.keeps.nd_solicitations, hnow_eq]
              refine ⟨inv1_rl.rs_len.1, inv1_rl.rs_len.2.1, ?_⟩
              intro a ha
              simp only [q_final, ras_ra] at ha
              split at ha
              · exact inv.rs_len.2.2 a ha
              · rcases List.mem_append.mp ha with h1 | h2
                · exact inv.rs_len.2.2 a h1
                · simp only [List.mem_singleton] at h2; omega
            case rsLast =>
              rw [hsf_f.keeps.now,
                hsf_f.keeps.nd_solicitations,
                hsf_f.keeps.nd_last_rs]
              exact inv1_rl.rs_last
            case rsSolicitAt =>
              intro hne
              rw [hsf_f.nd_solicit_at, hs4_sol] at hne
              by_cases h0 : lifetime = 0#u16
              · subst h0
                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hne
                have hras_eq : q_final.nd.ras = q1_rl.nd.ras := by
                  have h1 : q1_rl.nd.ras = q1.nd.ras := by rw [hq1_rl_eq]
                  rw [h1, hq1_rd.2.2.2.1]
                  simp only [q_final, ras_ra, show (0#u16).val = 0 from rfl, ↓reduceIte]
                rw [hras_eq,
                  hsf_f.keeps.nd_enabled,
                  hsf_f.keeps.nd_enabled_at,
                  hsf_f.keeps.nd_rs_delay]
                exact inv1_rl.rs_solicit_at hne
              · exfalso
                have ht : (lifetime != 0#u16) = true := bne_iff_ne.mpr h0
                simp [ht] at hne
            case dueBoundFld =>
              exact hdue_sf))
    have hs4_rs : RsFieldsPreserved s s4 := {
      solicitations := by rw [hs4_f.keeps.nd_solicitations, hs1_rl_eq, hs1_solicitations]
      enabled_at := by rw [hs4_f.keeps.nd_enabled_at, hs1_rl_eq, hs1_enabled_at]
      rs_delay := by rw [hs4_f.keeps.nd_rs_delay, hs1_rl_eq, hs1_rs_delay]
      last_rs := by rw [hs4_f.keeps.nd_last_rs, hs1_rl_eq, hs1_last_rs]
      solicit_at := by
        rw [hs4_sol]
        split
        · exact Or.inr rfl
        · exact Or.inl (by rw [hs1_rl_eq, hs1_solicit_at]) }
    by_cases htc : (((reachable != 0#u64) && (reachable != s1.nd.base_reachable_ms)) || (retrans_timer != 0#u32)) = true
    · have hown4 : s4.nd.own_len.val ≤ 4 := by rw [hs4_f.keeps.nd_own_len]; exact inv1_rl.own_len_le
      obtain ⟨s5, refresh_deadlines_post⟩ := deps.refresh_deadlines_spec s4 hown4
      have href_ok := refresh_deadlines_post.run
      have hs5_eq := refresh_deadlines_post.frame
      have hown5 := refresh_deadlines_post.own_deadlines
      have hcache5 := refresh_deadlines_post.cache_deadlines
      have hown5_le : s5.nd.own_len.val ≤ 4 := by rw [hs5_eq]; exact hown4
      obtain ⟨d_next, hnd_ok, hdue5, -⟩ := deps.next_due_spec s5 hown5_le
      have hcool5 : NdCooldownInv s5.nd.cache.val s5.now.val q_final.nd :=
        LinkLayerNdCore.refresh_deadlines_cooldown hown4 href_ok hcool4 rfl
      refine ⟨{ s5 with due := d_next }, .refresh htc href_ok hnd_ok, {
        solicitations := by dsimp only; rw [hs5_eq]; exact hs4_rs.solicitations
        enabled_at := by dsimp only; rw [hs5_eq]; exact hs4_rs.enabled_at
        rs_delay := by dsimp only; rw [hs5_eq]; exact hs4_rs.rs_delay
        last_rs := by dsimp only; rw [hs5_eq]; exact hs4_rs.last_rs
        solicit_at := by dsimp only; rw [hs5_eq]; exact hs4_rs.solicit_at },
        hmk_inv { s5 with due := d_next } (by rw [hs5_eq]) ?_ ?_ hdue5 hcool5⟩
      · intro j hj o ho
        obtain ⟨o', ho', heq, h1, h2⟩ := hown5 j hj o ho
        exact ⟨o', ho', heq, by rw [hs4_f.nd_retrans_ms] at h1; exact h1, h2⟩
      · intro j hj n hn
        obtain ⟨n', hn', heq, h1, h2⟩ := hcache5 j hj n hn
        refine ⟨n', hn', heq, ?_, h2⟩
        intro hnz
        have hdl := h1 hnz
        have hcd_eq : cacheDeadline s4.nd n = cacheDeadline s5.nd n' := by
          rw [hs5_eq, heq]; simp [cacheDeadline]
        rw [← hcd_eq]; exact hdl
    · have hno_rc : ¬ (((reachable != 0#u64) && (reachable != s1.nd.base_reachable_ms)) = true) := by
        intro h; apply htc; simp [h]
      have hrt0 : retrans_timer = 0#u32 := by
        by_contra hne; apply htc; simp [hne]
      have hreach_eq_old : reach_new = s1_rl.nd.reachable_ms := by
        have h1 : base_new.val = s.nd.base_reachable_ms.val := by
          rw [hbase_val]
          by_cases hz : adv = 0
          · simp [hz]
          · simp only [hz, ↓reduceIte]
            by_contra hne
            apply hno_rc
            simp only [Bool.and_eq_true, bne_iff_ne]
            exact ⟨fun e => hz (by rw [← hreach_val, e]; rfl),
                   fun e => hne (by rw [← hreach_val, e, hs1_base])⟩
        have := hreach_same h1
        rw [hs1_rl_eq]; exact this
      have hretrans_eq_old : retrans_new = s1_rl.nd.retrans_ms := by
        simp only [retrans_new, hrt0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [hs1_rl_eq]
      refine ⟨s4, .keep (Bool.eq_false_iff.mpr htc), hs4_rs,
        hmk_inv s4 rfl ?_ ?_ ?_ hcool4⟩
      · intro j hj o ho
        refine ⟨o, ho, rfl, ?_, fun _ => rfl⟩
        rintro ⟨hjlt, htent⟩
        rw [hs4_own] at ho
        rw [hs4_f.keeps.nd_own_len] at hjlt
        rw [hretrans_eq_old]; exact inv1_rl.own_deadline hjlt ho htent
      · intro j hj n hn
        refine ⟨n, hn, rfl, ?_, fun _ => rfl⟩
        rintro ⟨hnz, hnf⟩
        rw [hs4_cache] at hn
        have hcf := inv1_rl.cache_fields n (List.mem_of_getElem? hn) hnz
        have hcd_eq : cacheDeadline s4.nd n = cacheDeadline s1_rl.nd n := by
          simp [cacheDeadline, hs4_f.nd_reachable_ms,
            hs4_f.nd_retrans_ms, hreach_eq_old, hretrans_eq_old]
        rw [hcd_eq]; exact hcf.deadline_eq hnf
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hs4_due, hs4_sol]
          split
          · rw [u64_max_val]; exact s1_rl.due.hBounds.le |> fun _ => by
              have := s1_rl.due.hBounds; have := u64_max_nat; simp [UScalarTy.numBits] at *; omega
          · exact inv1_rl.due_bound.1
        · rw [hs4_due, hs4_own,
            hs4_f.keeps.nd_own_len]
          exact inv1_rl.due_bound.2.1
        · rw [hs4_due, hs4_cache,
            hs4_f.nd_retrans_ms,
            hretrans_eq_old]
          exact inv1_rl.due_bound.2.2.1
        · rw [hs4_due, hs4_f.keeps.nd_routers]
          exact inv1_rl.due_bound.2.2.2
  obtain ⟨s_fin, hs_fin_run, hrs_fin, inv_fin⟩ := hs_final_exists
  refine ⟨s_fin, es_pre, q_final,
    { run := ?_,
      runs := hrun_total,
      below_eq := hpre_bel,
      above_nil := hpre_ab,
      up_nil := hpre_up,
      down_nil := hpre_dn,
      time_ok := hpre_tm,
      clean := hpre_cl,
      preserved := hrs_fin,
      inv := inv_fin }⟩
  rw [hs1_now] at hrl2_ok
  exact (LinkEffect.router_advertised_effect Mem s s.now env rd s_fin).mpr (.advertised
    { header := hrd_hdr, entry := hbefore_ok, learn := hra_ok, apply6 := happ_ok,
      reachable := LinkEffect.clamp_ms_eq _ _,
      draw := hreach_run, retrans := hretrans_run, report := hs_report,
      lifetime := hrl2_ok, deadlines := hs_fin_run })

end LinkLayerNdRecv
