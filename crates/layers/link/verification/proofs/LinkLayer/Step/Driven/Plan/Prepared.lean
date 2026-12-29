import LinkLayer.Step.Driven.Plan.Rest
import LinkLayer.Step.Driven.Plan.ArpRest
import LinkLayer.Step.Driven.Plan.NdReady
import LinkLayer.Lemmas.Nd.Bridge.Base.TimersQuiet
import LinkLayer.Effect.RequestHeader
import LinkLayer.Lemmas.Nd.Core.PruneOwed

/-! # The frame `prepare` planned, at rest

`PlanAt R y hd`: the link `y` is at rest (as `R` says) at its clock and the frame of header
`hd` is the one `prepare` answers there, by one of its three answers: the
head of the owed ring, the Neighbor Discovery frame ready at a due timer,
or the ARP request that goes next with no resolution left spent. Then
`prepare` at that instant answers `hd` again and changes nothing
(`plan_prepare`). Every frame `prepare` plans from a link with the
invariant is planned almost at rest, every timer settled but failed holds
that may run out at that very instant, when its relation reserves room for
every live resolution (`plan_of_prepare`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdBridge LinkLayerNdCore Machines

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The frame of header `hd` is planned at the link's clock, the link at
rest as `R` says (`AtRest`, or `AlmostRest` as `prepare` leaves it). -/
inductive PlanAt (R : lm.State → Prop) (y : lm.State) :
    fictionet_core.layer.Header fictionet_interface_frames.Device → Prop
  /-- The head of the owed ring. -/
  | owed {slice : Slice Owed} {o : Owed} {len : Usize} :
      R y → LinkEffect.deferredAt y.deferred y.now = false → y.owed_len ≠ 0#usize →
      lm.mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref y.owed = ok slice →
      Slice.index_usize slice y.owed_start = ok o →
      Link.owed_len_of lm.mem o = ok len →
      PlanAt R y { len, requested := (), least := 0#usize }
  /-- The Neighbor Discovery frame ready at a due timer. -/
  | nd {len : Usize} :
      R y → LinkEffect.deferredAt y.deferred y.now = false → y.owed_len = 0#usize → y.now ≥ y.due →
      discovery.Link.nd_ready_len lm.mem y y.now = ok len → len > 0#usize →
      PlanAt R y { len, requested := (), least := 0#usize }
  /-- The ARP request that goes next, no resolution spent. -/
  | arp {index count : Usize} :
      R y → LinkEffect.deferredAt y.deferred y.now = false → y.owed_len = 0#usize →
      (y.now ≥ y.due → ∃ len, discovery.Link.nd_ready_len lm.mem y y.now = ok len ∧ ¬ len > 0#usize) →
      ¬ (y.now < y.arp_due) → NoSpent y y.now →
      Link.wanted lm.mem y y.now = ok index → Link.neighbours_len lm.mem y = ok count → index ≠ count →
      PlanAt R y { len := MIN_FRAME, requested := (), least := 0#usize }

theorem PlanAt.rest {R : lm.State → Prop} {y : lm.State}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (plan : PlanAt R y hd) : R y := by
  cases plan <;> assumption

theorem PlanAt.mono {R R' : lm.State → Prop} {y : lm.State}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (plan : PlanAt R y hd) (r : R' y) : PlanAt R' y hd := by
  cases plan with
  | owed _ u a b c d => exact .owed r u a b c d
  | nd _ u a b c d => exact .nd r u a b c d
  | arp _ u a b c d e f g => exact .arp r u a b c d e f g

/-- **A plan at rest is settled**: `prepare` at its instant answers the
same header and changes nothing. -/
theorem plan_prepare {c : _root_.Link.Calls.Config} {y : lm.State} {q : _root_.Link.Calls.State}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (inv : StateInv c y q) (plan : PlanAt AtRest y hd) {now : U64}
    (le : min now.val (U64.max - 1) ≤ y.now.val) :
    lm.layer.prepare y now = ok (some hd, y) := by
  apply (LinkEffect.prepare_effect lm.mem y now _ _).mpr
  have settle := settle_rest inv plan.rest le
  cases plan with
  | owed _ hu howed hslice ho hlen => exact .owed settle hu howed hslice ho hlen
  | nd _ hu hempty hdue hlen hpos => exact .nd settle hu hempty hdue hlen hpos
  | arp rest hu hempty hnd harp hnone hwanted hcount hfound =>
    have req : Link.request_header lm.mem y = ok (some { len := MIN_FRAME, requested := (), least := 0#usize }, y) :=
      (LinkEffect.request_header_effect lm.mem y _ _).mpr
        (.scanned harp (fail_rest hnone) (.ready hwanted hcount hfound))
    by_cases hdue : y.now ≥ y.due
    · obtain ⟨len, hlen, hpos⟩ := hnd hdue
      exact .due settle hu hempty hdue hlen hpos (rest.calm hdue).due (.request harp req)
    · exact .idle settle hu hempty hdue (.request harp req)

/-- No anycast advertisement is late in an empty owed ring. -/
theorem anycastOwedFresh_of_empty {s : lm.State} (empty : ¬ s.owed_len > 0#usize) :
    AnycastOwedFresh s := by
  intro out hout
  have z : s.owed_len.val = 0 := by
    have : ¬ 0 < s.owed_len.val := empty
    omega
  rw [z, ringElems_zero] at hout
  simp [owedNds] at hout

/-- `prepare`'s prefix leaves the link with the invariant at the advanced
clock, almost at rest: the timers it ran, run again, would only clear
failed holds. -/
theorem settle_almost {c : _root_.Link.Calls.Config} {x s1 s2 s3 : lm.State}
    {q : _root_.Link.Calls.State} {now : U64} (inv : StateInv c x q)
    (settle : LinkEffect.PrepareSettle lm.mem x now s1 s2 s3) :
    ∃ q3, StateInv c s3 q3 ∧ s3.now = s1.now ∧ AlmostRest s3 ∧
      min now.val (U64.max - 1) ≤ s1.now.val := by
  obtain ⟨adv, tim, pru⟩ := settle
  have e1 : s1 = { x with now := if callNow now > x.now then callNow now else x.now } := by
    rw [advance_spec, ok.injEq] at adv; exact adv.symm
  have inv1 : StateInv c s1 (q.at s1.now.val) := by
    rw [e1]; exact inv.tick _ (by rw [advance_now_val]; exact le_max_left _ _)
  have le1 : min now.val (U64.max - 1) ≤ s1.now.val := by
    rw [e1]; dsimp only; rw [advance_now_val]; exact le_max_right _ _
  have viaExpire : ∀ {u : lm.State} {qu : _root_.Link.Calls.State}, StateInv c u qu →
      (u.now ≥ u.due → TimersAlmost u) →
      discovery.Link.expire_anycast_owed lm.mem u u.now = ok s3 →
      ∃ q3, StateInv c s3 q3 ∧ s3.now = u.now ∧ AlmostRest s3 := by
    intro u qu invu alm run
    obtain ⟨v, _, qv, ex⟩ := expire_anycast_owed_spec invu
    have ev : v = s3 := by have := ex.run; rw [run, ok.injEq] at this; exact this.symm
    subst ev
    have vnow : v.now = u.now := by rw [ex.frame]
    have vnd : v.nd = u.nd := by rw [ex.frame]
    have vdue : v.due = u.due := by rw [ex.frame]
    have vup : v.owed_up_len = u.owed_up_len := by rw [ex.frame]
    refine ⟨qv, ex.inv, vnow, ⟨fun h => ?_, ?_⟩⟩
    · have a := alm (by rw [← vnow, ← vdue]; exact h)
      exact a.frame vnow (by rw [vnd]) vdue invu.own_len_le (Or.inl (by rw [vup])) (fun n hn hnz hl hw =>
        liveRowQuiet_mono (a.quiescent.2.1 n hn hnz hl hw) vnow (by rw [vnd]) (by rw [vnd])
          (by rw [vup]) (by rw [ex.frame])) (by rw [ex.frame])
    · intro out hout t0 h
      have vlast : v.last_deferral = u.last_deferral := by rw [ex.frame]
      have vprior : v.prior_deferral = u.prior_deferral := by rw [ex.frame]
      have hdb : LinkEffect.deferredBefore v v.now = LinkEffect.deferredBefore u u.now := by
        unfold LinkEffect.deferredBefore; rw [vnow, vlast, vprior]
      rw [hdb, vnow]; exact ex.anycast_fresh out hout t0 h
  cases tim with
  | due hdue run =>
    obtain ⟨t, es, qt, post⟩ := timers_quiescent_full inv1
    have et : t = s2 := by have := post.run; rw [run, ok.injEq] at this; exact this.symm
    subst et
    have tnow : t.now = s1.now := post.now_eq
    have almT : TimersAlmost t :=
      ⟨post.quiescent, post.goes_on, post.due_set⟩
    cases pru with
    | owed hpos run3 =>
      rw [LinkEffect.prune_owed_eq] at run3
      by_cases d : s1.now ≥ t.due
      · rw [ite_eq_left d] at run3
        obtain ⟨u, ut, run3⟩ := Library.bind_ok_inv run3
        obtain ⟨u', es', qu, post2⟩ := timers_quiescent_full post.inv
        have eu : u' = u := by have := post2.run; rw [tnow, ut, ok.injEq] at this; exact this.symm
        subst eu
        have unow : u'.now = s1.now := post2.now_eq.trans tnow
        obtain ⟨q3, inv3, e3, rest⟩ := viaExpire post2.inv
          (fun _ => ⟨post2.quiescent, post2.goes_on, post2.due_set⟩)
          (by rw [unow]; exact run3)
        exact ⟨q3, inv3, e3.trans unow, rest, le1⟩
      · rw [ite_eq_right d, Std.bind_ok] at run3
        obtain ⟨q3, inv3, e3, rest⟩ := viaExpire post.inv (fun _ => almT) (by rw [tnow]; exact run3)
        exact ⟨q3, inv3, e3.trans tnow, rest, le1⟩
    | empty hpos =>
      exact ⟨qt, post.inv, tnow, ⟨fun _ => almT, .of_fresh (anycastOwedFresh_of_empty hpos)⟩, le1⟩
  | early hdue =>
    cases pru with
    | owed hpos run3 =>
      rw [LinkEffect.prune_owed_eq, ite_eq_right hdue, Std.bind_ok] at run3
      obtain ⟨q3, inv3, e3, rest⟩ := viaExpire inv1 (fun h => absurd h hdue) run3
      exact ⟨q3, inv3, e3, rest, le1⟩
    | empty hpos =>
      exact ⟨_, inv1, rfl, ⟨fun h => absurd h hdue, .of_fresh (anycastOwedFresh_of_empty hpos)⟩, le1⟩

/-- The ARP request `request_header` answers from a link almost at rest is
planned almost at rest, when the link it leaves has room reserved for every
live resolution. -/
theorem plan_of_request {c : _root_.Link.Calls.Config} {t y : lm.State}
    {qt : _root_.Link.Calls.State}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (inv : StateInv c t qt) (rest : AlmostRest t)
    (undeferred : LinkEffect.deferredAt t.deferred t.now = false) (empty : t.owed_len = 0#usize)
    (nd : t.now ≥ t.due → ∃ len, discovery.Link.nd_ready_len lm.mem t t.now = ok len ∧ ¬ len > 0#usize)
    (due : ¬ (t.now < t.arp_due)) (run : Link.request_header lm.mem t = ok (some hd, y))
    (cap : ResolutionCapacity y) : PlanAt AlmostRest y hd ∧ y.now = t.now := by
  have r := (LinkEffect.request_header_effect lm.mem t _ _).mp run
  cases r with
  | scanned _ fail scan =>
    obtain ⟨ey, ehd, index, count, wanted, len, found⟩ :=
      LinkEffect.RequestHeaderScan.ready_of_some lm.mem scan
    subst ey ehd
    have frame := fail_frame inv.owed_up_start_lt inv.owed_up_len_le fail
    have ynow : y.now = t.now := by rw [frame.1]
    have ynd : y.nd = t.nd := by rw [frame.1]
    have ydue : y.due = t.due := by rw [frame.1]
    have yowed : y.owed = t.owed := by rw [frame.1]
    have ystart : y.owed_start = t.owed_start := by rw [frame.1]
    have ylen : y.owed_len = t.owed_len := by rw [frame.1]
    have yarp : y.arp_due = t.arp_due := by rw [frame.1]
    have ydef : y.deferred = t.deferred := by rw [frame.1]
    have ylast : y.last_deferral = t.last_deferral := by rw [frame.1]
    have yprior : y.prior_deferral = t.prior_deferral := by rw [frame.1]
    refine ⟨.arp (rest.frame ynow (by rw [ynd]) ydue yowed ystart ylen inv.own_len_le frame.2.1 ylast yprior frame.2.2)
      (by rw [ydef, ynow]; exact undeferred) (ylen.trans empty) ?_ (by rw [ynow, yarp]; exact due)
      (by rw [ynow]; exact no_spent_of_fail inv.owed_up_start_lt inv.owed_up_len_le fail cap)
      (by rw [ynow]; exact wanted) len found, ynow⟩
    intro h
    obtain ⟨l, e, p⟩ := nd (by rw [← ynow, ← ydue]; exact h)
    exact ⟨l, by rw [ynow]; exact nd_ready_len_congr ynd inv.own_len_le e, p⟩

/-- **Every frame `prepare` plans is planned almost at rest**, from a link
with the invariant, when the link it leaves has room reserved for every
live resolution. -/
theorem plan_of_prepare {c : _root_.Link.Calls.Config} {x y : lm.State}
    {q : _root_.Link.Calls.State} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (inv : StateInv c x q) (run : lm.layer.prepare x now = ok (some hd, y))
    (cap : ResolutionCapacity y) : PlanAt AlmostRest y hd ∧ min now.val (U64.max - 1) ≤ y.now.val := by
  have r := (LinkEffect.prepare_effect lm.mem x now _ _).mp run
  cases r with
  | owed settle hdef hreq hslice ho hlen =>
    obtain ⟨q3, -, e3, rest, le1⟩ := settle_almost inv settle
    exact ⟨.owed rest hdef hreq hslice ho hlen, by rw [e3]; exact le1⟩
  | nd settle hdef hreq hdue hlen hpos =>
    obtain ⟨q3, -, e3, rest, le1⟩ := settle_almost inv settle
    exact ⟨.nd rest hdef hreq (by rw [e3]; exact hdue) (by rw [e3]; exact hlen) hpos, by rw [e3]; exact le1⟩
  | @due s1 s2 s3 _ len d _ settle hdef hreq hdue hlen hpos hnext tail =>
    obtain ⟨q3, inv3, e3, rest3, le1⟩ := settle_almost inv settle
    have hdue3 : s3.now ≥ s3.due := by rw [e3]; exact hdue
    have dd : d = s3.due := by
      have := (rest3.calm hdue3).due; rw [hnext, ok.injEq] at this; exact this
    subst dd
    cases tail with
    | request harp req =>
      obtain ⟨plan, ynow⟩ := plan_of_request inv3 rest3 hdef hreq
        (fun _ => ⟨len, by rw [e3]; exact hlen, hpos⟩) (by rw [e3]; exact harp) req cap
      exact ⟨plan, by have e : y.now = s1.now := (by rw [ynow, ← e3]); rw [e]; exact le1⟩
  | @idle s1 s2 s3 _ _ settle hdef hreq hdue tail =>
    obtain ⟨q3, inv3, e3, rest3, le1⟩ := settle_almost inv settle
    cases tail with
    | request harp req =>
      obtain ⟨plan, ynow⟩ := plan_of_request inv3 rest3 hdef hreq
        (fun h => absurd (by rw [← e3]; exact h) hdue) (by rw [e3]; exact harp) req cap
      exact ⟨plan, by have e : y.now = s1.now := (by rw [ynow, ← e3]); rw [e]; exact le1⟩

end LinkDriven
