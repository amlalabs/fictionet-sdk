import LinkLayer.Lemmas.Nd.Core.Query.Routers.Select

/-! # Neighbor Discovery router-change parameter reports and notice-ring retries -/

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


end LinkLayerNdCore
