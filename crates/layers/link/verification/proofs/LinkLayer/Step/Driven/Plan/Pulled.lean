import LinkLayer.Step.Driven.Plan.Prepared
import LinkLayer.Step.Driven.Plan.DueReady
import LinkLayer.Effect.Pull
import LinkLayer.Effect.Constants
import LinkLayer.Effect.Lengths
import LinkLayer.Top.Deps.SolicitAtInv

/-! # A pull at the plan's instant keeps the plan

`pull` at the instant of a plan runs the link's timers when they are due,
then the ARP failure pass when it is due, then pops the owed-up ring
(`pull_rest`). From a plan almost at rest the timers' pass is quiet: it
only empties the failed rows whose hold runs out at that instant, which no
plan reads, and leaves the timers calm (`plan_timers`). The failure pass
and the pop touch nothing the plan reads; for an ARP request plan the
failure pass finds nothing spent (`plan_fail_pop`). So after a pull that
runs (`pull_owed`) the plan is at rest (`plan_pull`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdBridge LinkLayerNdCore LinkLayerNdWire LinkLayerTop Machines

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What a `pull` at a time not past the link's clock does: nothing while
nothing is owed up and the call is before either timer is due, else the due timers, the
due ARP failure pass, and a pop of the owed-up ring or none. -/
theorem pull_rest {y y' : lm.State} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (le : min now.val (U64.max - 1) ≤ y.now.val) (run : lm.takes.pull y now = ok (p, y')) :
    (y' = y ∧ y.owed_up_len = 0#usize) ∨
    ∃ z y2, (if y.now ≥ y.due then discovery.Link.timers lm.mem y y.now else ok y) = ok z ∧
      (y2 = z ∨ Link.fail_due_arp lm.mem z y.now = ok y2) ∧
      y' = { y2 with
        nd := { y2.nd with router_told := y'.nd.router_told },
        owed_up := y'.owed_up, owed_up_start := y'.owed_up_start, owed_up_len := y'.owed_up_len } ∧
      y'.owed_up.val.length = y2.owed_up.val.length := by
  change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    lm.mem y now = _ at run
  by_cases quiet : LinkEffect.Quiet y now
  · rw [LinkEffect.pull_quiet lm.mem quiet] at run
    simp only [LinkEffect.Quiet, Bool.and_eq_true, decide_eq_true_eq] at quiet
    exact .inl ⟨(Library.ok_pair_inj run).2.symm, quiet.1.1⟩
  · right
    rw [LinkEffect.pull_busy lm.mem quiet] at run
    have still : LinkEffect.advancedLink y now = y :=
      Library.ok_inj ((LinkEffect.advance_eq lm.mem y now).symm.trans (advance_noop y le))
    have read {timed swept : lm.State} (passes : LinkEffect.Swept lm.mem y now timed swept) :
        (if y.now ≥ y.due then discovery.Link.timers lm.mem y y.now else ok y) = ok timed ∧
          (swept = timed ∨ Link.fail_due_arp lm.mem timed y.now = ok swept) := by
      obtain ⟨timers, arp⟩ := passes
      rw [still] at timers arp
      refine ⟨timers, ?_⟩
      split at arp
      · exact .inr arp
      · exact .inl (Library.ok_inj arp).symm
    cases (LinkEffect.pull_owed_effect lm.mem _ _ _ _).mp run with
    | nothing passes => exact ⟨_, _, (read passes).1, (read passes).2, rfl, rfl⟩
    | up passes _ _ places next _ retry =>
      refine ⟨_, _, (read passes).1, (read passes).2, ?_,
        (tablePlaces_eq.mp (LinkLayerArp.pop_owed_up_step_kept places next retry).places).2.2⟩
      have frame := LinkEffect.retryAfterPop_fields lm.mem (by rfl) retry
      have start := congrArg Link.owed_up_start frame
      simpa only [start] using frame

/-- Rows that only lose their pending resolutions count no more. -/
theorem countP_rows_le {α : Type} (p : α → Bool) :
    ∀ (l' l : List α), l'.length = l.length →
      (∀ (j : Nat) (a : α), l'[j]? = some a → p a = true → l[j]? = some a) → l'.countP p ≤ l.countP p
  | [], _, _, _ => by simp
  | _ :: _, [], len, _ => by simp at len
  | a :: t, b :: u, len, rows => by
    have rest : t.countP p ≤ u.countP p :=
      countP_rows_le p t u (by simpa using len) (fun j x hx px => rows (j + 1) x hx px)
    by_cases pa : p a = true
    · have e : b = a := by have := rows 0 a rfl pa; simpa using this
      subst e
      simp [pa]
      exact rest
    · have pa' : p a = false := by simpa using pa
      simp only [List.countP_cons, pa', Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      split <;> omega

/-- `z` is `y`, planned again at the same clock and at rest: the reading's state `q` and the address tests stay. -/
structure Replanned (c : _root_.Link.Calls.Config) (y z : lm.State) (q : _root_.Link.Calls.State)
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device) : Prop where
  inv : StateInv c z q
  cap : ResolutionCapacity z
  plan : PlanAt AtRest z hd
  clock : z.now = y.now
  tests : ∀ now, discovery.Link.ready_dad lm.mem z now = discovery.Link.ready_dad lm.mem y now
  own_len : z.nd.own_len = y.nd.own_len
  due : z.now ≥ z.due → y.now ≥ y.due

/-- **The timers' pass at a plan almost at rest leaves it at rest.** -/
theorem plan_timers {c : _root_.Link.Calls.Config} {y z : lm.State} {q : _root_.Link.Calls.State}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (inv : StateInv c y q) (cap : ResolutionCapacity y)
    (sol : rsReadyPred y y.now → y.nd.solicit_at.val ≤ y.now.val)
    (plan : PlanAt AlmostRest y hd)
    (run : (if y.now ≥ y.due then discovery.Link.timers lm.mem y y.now else ok y) = ok z) :
    Replanned c y z q hd := by
  by_cases d : y.now ≥ y.due
  · rw [ite_eq_left d] at run
    obtain ⟨z', es, qz, post⟩ := timers_quiescent_full inv
    have ez : z' = z := by have := post.run; rw [run, ok.injEq] at this; exact this.symm
    subst ez
    have almost := plan.rest.calm d
    obtain ⟨frame, invz, rows⟩ := post.quiet almost.quiescent almost.goes_on
    have znd : z'.nd = { y.nd with cache := z'.nd.cache, ns_unheld := z'.nd.ns_unheld } := by
      have h1 := frame .ndOwn (by decide); have h2 := frame .ndOwnLen (by decide)
      have h3 := frame .ndRouters (by decide); have h4 := frame .ndBaseReachableMs (by decide)
      have h5 := frame .ndReachableMs (by decide); have h6 := frame .ndRetransMs (by decide)
      have h7 := frame .ndCurHopLimit (by decide); have h8 := frame .ndLinkMtu (by decide)
      have h9 := frame .ndDadTransmits (by decide); have h10 := frame .ndSolicitations (by decide)
      have h11 := frame .ndSolicitAt (by decide); have h12 := frame .ndRandom (by decide)
      have h13 := frame .ndNonces (by decide); have h14 := frame .ndGeneration (by decide)
      have h15 := frame .ndRouterTold (by decide); have h16 := frame .ndRouterNext (by decide)
      have h17 := frame .ndDests (by decide); have h18 := frame .ndEnabled (by decide)
      have h19 := frame .ndEnabledAt (by decide); have h20 := frame .ndRsDelay (by decide)
      have h21 := frame .ndLastRs (by decide); have h22 := frame .ndDestNext (by decide)
      cases hyn : y.nd; cases hzn : z'.nd
      simp only [LinkRecord.Part.Same, hyn, hzn] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22]
    have znow : z'.now = y.now := post.now_eq
    obtain ⟨-, size, ups⟩ := tablePlaces_eq.mp (LinkLayerArp.timers_step_kept post.run).places
    have zneigh : z'.neighbours = y.neighbours := post.neighbours_eq
    have zaddr : z'.addresses_len = y.addresses_len := post.addresses_len_eq
    have zarp : z'.arp_due = y.arp_due := post.arp_due_eq
    have zowed : z'.owed = y.owed := frame .owed (by decide)
    have zstart : z'.owed_start = y.owed_start := frame .owedStart (by decide)
    have zlen : z'.owed_len = y.owed_len := frame .owedLen (by decide)
    have zup : z'.owed_up_len = y.owed_up_len := frame .owedUpLen (by decide)
    have failed : ∀ nb ∈ z'.nd.cache.val, nb.address ≠ 0#u128 → nb.failed = true →
        z'.now.val < nb.deadline.val := by
      intro nb hnb hnz hf
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem hnb
      have hj8 := hj.trans_eq size
      have get : z'.nd.cache.val[j]? = some nb := by rw [List.getElem?_eq_getElem hj, e]
      rcases rows j hj8 with ⟨same, nondue⟩ | ⟨m, -, -, -, cleared⟩
      · rw [znow]; exact nondue nb (by rw [← same]; exact get) hnz hf
      · rw [cleared, Option.some.injEq] at get
        subst get
        exact absurd (by simp [LinkEffect.no_neighbour6_eq]) hnz
    have calm : TimersCalm z' :=
      ⟨post.quiescent, failed, post.goes_on, post.due_set⟩
    have rest : AtRest z' :=
      ⟨fun _ => calm, plan.rest.fresh.frame znow zowed zstart zlen
        (frame .lastDeferral (by decide)) (frame .priorDeferral (by decide))⟩
    have capz : ResolutionCapacity z' := by
      have nd : pendingNdCount z' ≤ pendingNdCount y := by
        unfold pendingNdCount
        refine countP_rows_le _ _ _ size ?_
        intro j a ha pa
        have hj8 := (List.getElem?_eq_some_iff.mp ha).1.trans_eq size
        rcases rows j hj8 with ⟨same, -⟩ | ⟨m, -, -, -, cleared⟩
        · rw [← same]; exact ha
        · rw [cleared, Option.some.injEq] at ha
          subst ha
          simp [isPendingNd, LinkEffect.no_neighbour6_eq] at pa
      unfold ResolutionCapacity at cap ⊢
      unfold pendingArpCount at cap ⊢
      rw [zneigh, zup, ups]
      omega
    have own := inv.own_len_le
    have zdef : z'.deferred = y.deferred := frame .deferred (by decide)
    have quiet (nd : NdQuiet y) : NdQuiet z' := fun _ => by
      obtain ⟨l, e, p⟩ := nd d
      exact ⟨l, by rw [znow]; exact nd_ready_len_quiet inv znd size rows e, p⟩
    refine ⟨invz, capz, ?_, znow, ready_dad_quiet znd, by rw [znd], fun _ => d⟩
    cases plan with
    | @nd len _ hu hdue hlen hpos =>
      have lenz : discovery.Link.nd_ready_len lm.mem z' z'.now = ok len := by
        rw [znow]; exact nd_ready_len_quiet inv znd size rows hlen
      have solz : rsReadyPred z' z'.now → z'.nd.solicit_at.val ≤ z'.now.val := by
        intro r
        have r' : rsReadyPred y y.now := by
          unfold rsReadyPred at r ⊢
          rw [znd, znow] at r
          exact r
        rw [znd, znow]; exact sol r'
      have dz := due_le_of_nd_ready invz solz lenz hpos post.due_set
      exact .nd rest (by rw [zdef, znow]; exact hu) dz lenz hpos
    | arp _ hu nd goes =>
      exact .arp rest (by rw [zdef, znow]; exact hu) (quiet nd) (goes.frame znow zarp zneigh zaddr)
    | owed _ hu nd arp h0 hs ho hl =>
      exact .owed rest (by rw [zdef, znow]; exact hu) (quiet nd) (arp.frame znow zarp zneigh zaddr) (by rw [zlen]; exact h0)
        (by rw [zowed]; exact hs) (by rw [zstart]; exact ho) hl
  · rw [ite_eq_right d, ok.injEq] at run
    subst run
    exact ⟨inv, cap, plan.mono ⟨fun h => absurd h d, plan.rest.fresh⟩, rfl, fun _ => rfl, rfl, id⟩

/-- **The ARP failure pass and a pop of the owed-up ring keep a plan at
rest**, from a link with the invariant and room reserved for every live
resolution. -/
theorem plan_fail_pop {c : _root_.Link.Calls.Config} {z y2 y' : lm.State}
    {q : _root_.Link.Calls.State}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (inv : StateInv c z q) (cap : ResolutionCapacity z) (plan : PlanAt AtRest z hd)
    (which : y2 = z ∨ Link.fail_due_arp lm.mem z z.now = ok y2)
    (ey : y' = { y2 with
      nd := { y2.nd with router_told := y'.nd.router_told },
      owed_up := y'.owed_up, owed_up_start := y'.owed_up_start, owed_up_len := y'.owed_up_len })
    (ups : y'.owed_up.val.length = y2.owed_up.val.length) :
    PlanAt AtRest y' hd ∧ y'.now = z.now := by
  obtain ⟨f2, f3⟩ : y2 = { z with
      neighbours := y2.neighbours, owed_up := y2.owed_up, owed_up_len := y2.owed_up_len } ∧
      y2.owed_up.val.length = z.owed_up.val.length := by
    rcases which with e | f
    · subst e; exact ⟨rfl, rfl⟩
    · have frame := fail_frame inv.owed_up_start_lt inv.owed_up_len_le f
      exact ⟨frame.1, frame.2.2⟩
  have ynow : y'.now = z.now := by rw [ey, f2]
  have ynd : y'.nd = { z.nd with router_told := y'.nd.router_told } := by rw [ey, f2]
  have ydue : y'.due = z.due := by rw [ey, f2]
  have yowed : y'.owed = z.owed := by rw [ey, f2]
  have ystart : y'.owed_start = z.owed_start := by rw [ey, f2]
  have ylen : y'.owed_len = z.owed_len := by rw [ey, f2]
  have yarp : y'.arp_due = z.arp_due := by rw [ey, f2]
  have ydef : y'.deferred = z.deferred := by rw [ey, f2]
  have rest' := plan.rest.frame ynow ynd ydue yowed ystart ylen inv.own_len_le (Or.inr cap)
    (by rw [ey, f2]) (by rw [ey, f2]) (ups.trans f3)
  have ready {len : Usize} (h : discovery.Link.nd_ready_len lm.mem z z.now = ok len) :
      discovery.Link.nd_ready_len lm.mem y' y'.now = ok len := by
    rw [ynow]
    exact nd_ready_len_told ynd inv.own_len_le h
  have ndQuiet (nd : NdQuiet z) : NdQuiet y' := fun h => by
    obtain ⟨l, e, pos⟩ := nd (by rw [← ynow, ← ydue]; exact h)
    exact ⟨l, ready e, pos⟩
  have yaddr : y'.addresses_len = z.addresses_len := by rw [ey, f2]
  have kept (unspent : NoSpent z z.now) : y'.neighbours = z.neighbours := by
    rcases which with rfl | f
    · rw [ey]
    · rw [ey, ← Library.ok_inj ((fail_rest unspent).symm.trans f)]
  refine ⟨?_, ynow⟩
  cases plan with
  | nd _ hu hdue hlen hpos =>
    exact .nd rest' (by rw [ydef, ynow]; exact hu) (by rw [ynow, ydue]; exact hdue) (ready hlen) hpos
  | arp _ hu nd goes =>
    exact .arp rest' (by rw [ydef, ynow]; exact hu) (ndQuiet nd) (goes.frame ynow yarp (kept goes.unspent) yaddr)
  | owed _ hu nd arp h0 hs ho hl =>
    refine .owed rest' (by rw [ydef, ynow]; exact hu) (ndQuiet nd) ?_ (by rw [ylen]; exact h0) (by rw [yowed]; exact hs)
      (by rw [ystart]; exact ho) hl
    cases arp with
    | early ahead => exact .early (by rw [ynow, yarp]; exact ahead)
    | idle due unspent wanted len next free again =>
      exact ArpQuiet.frame (.idle due unspent wanted len next free again) ynow yarp (kept unspent) yaddr

/-- **`prepare` at the plan's instant offers the plan's frame again**, and leaves the plan at rest. -/
theorem plan_again {c : _root_.Link.Calls.Config} {y : lm.State} {q : _root_.Link.Calls.State} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device} (inv : StateInv c y q) (cap : ResolutionCapacity y)
    (sol : rsReadyPred y y.now → y.nd.solicit_at.val ≤ y.now.val) (plan : PlanAt AlmostRest y hd)
    (le : min now.val (U64.max - 1) ≤ y.now.val) :
    ∃ z, lm.layer.prepare y now = ok (some hd, z) ∧ Replanned c y z q hd ∧ (SolicitAtInv y → SolicitAtInv z) := by
  obtain ⟨z, timers⟩ : ∃ z, (if y.now ≥ y.due then discovery.Link.timers lm.mem y y.now else ok y) = ok z := by
    by_cases due : y.now ≥ y.due
    · obtain ⟨z, _, _, post⟩ := timers_spec inv
      exact ⟨z, by rw [ite_eq_left due]; exact post.run⟩
    · exact ⟨y, ite_eq_right due⟩
  have same := plan_timers inv cap sol plan timers
  have reached : min now.val (U64.max - 1) ≤ z.now.val := by rw [same.clock]; exact le
  have again := plan_prepare same.inv same.plan reached
  have settle := settle_rest same.inv same.plan.rest reached
  refine ⟨z, (LinkEffect.prepare_effect lm.mem y now _ _).mpr ?_, same, fun timed => ?_⟩
  rotate_left
  · split at timers
    · exact (timers_now_solicit timers).2 timed
    · exact Library.ok_inj timers ▸ timed
  exact ((LinkEffect.prepare_effect lm.mem z now _ _).mp again).from_settle settle
    ⟨advance_noop y le, LinkEffect.timers_of_ite lm.mem timers, by rw [← same.clock]; exact settle.prune⟩

/-- **A pull at the plan's instant leaves it at rest, or does nothing.**
From a plan almost at rest at a link with the invariant, room reserved for
every live resolution and its Router Solicitation time past when one is
ready: a `pull` either changes nothing (nothing owed up, the call before
`due`), or leaves the plan at rest. -/
theorem plan_pull {c : _root_.Link.Calls.Config} {y y' : lm.State} {q : _root_.Link.Calls.State}
    {now : U64} {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (inv : StateInv c y q) (cap : ResolutionCapacity y)
    (sol : rsReadyPred y y.now → y.nd.solicit_at.val ≤ y.now.val) (plan : PlanAt AlmostRest y hd)
    (le : min now.val (U64.max - 1) ≤ y.now.val) (run : lm.takes.pull y now = ok (p, y')) :
    (y' = y ∧ y.owed_up_len = 0#usize) ∨ (PlanAt AtRest y' hd ∧ y'.now = y.now) := by
  rcases pull_rest le run with nothing | ⟨z, y2, hz, which, ey, ups⟩
  · exact Or.inl nothing
  · have same := plan_timers inv cap sol plan hz
    obtain ⟨plan', ynow⟩ := plan_fail_pop same.inv same.cap same.plan (by rw [same.clock]; exact which) ey ups
    exact Or.inr ⟨plan', ynow.trans same.clock⟩

end LinkDriven
