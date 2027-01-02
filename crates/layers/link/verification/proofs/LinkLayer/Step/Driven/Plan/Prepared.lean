import LinkLayer.Effect.Wanted
import LinkLayer.Effect.FreePlace
import LinkLayer.Step.Driven.Plan.Rest
import LinkLayer.Step.Driven.Plan.ArpRest
import LinkLayer.Step.Driven.Plan.NdReady
import LinkLayer.Lemmas.Nd.Bridge.Base.TimersQuiet
import LinkLayer.Effect.RequestHeader
import LinkLayer.Lemmas.Nd.Core.PruneOwed

/-! # The frame `prepare` planned, at rest

`PlanAt R y hd`: the link `y` is at rest (as `R` says) at its clock and the frame of header
`hd` is the one `prepare` answers there: the Neighbor Discovery frame ready at a due timer,
else the ARP request that goes next with no resolution left spent, else the
head of the owed ring. Then `prepare` at that instant answers `hd` again and changes nothing
(`plan_prepare`). Every frame `prepare` plans from a link with the
invariant is planned almost at rest, every timer settled but failed holds
that may run out at that very instant, when its relation reserves room for
every live resolution (`plan_of_prepare`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdBridge LinkLayerNdCore Machines

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- No frame of Neighbor Discovery goes at the link's clock. -/
def NdQuiet (y : lm.State) : Prop :=
  y.now ≥ y.due → ∃ len, discovery.Link.nd_ready_len lm.mem y y.now = ok len ∧ ¬ len > 0#usize

/-- An ARP request goes at the link's clock, no resolution spent. -/
structure ArpGoes (y : lm.State) (hd : fictionet_core.layer.Header fictionet_interface_frames.Device) : Prop where
  due : ¬ y.now < y.arp_due
  unspent : NoSpent y y.now
  wanted : ∃ index count, Link.wanted lm.mem y y.now = ok index ∧ Link.neighbours_len lm.mem y = ok count ∧ index ≠ count
  header : hd = { len := MIN_FRAME, requested := (), least := 0#usize }

/-- No ARP request goes at the link's clock, and `arp_due` says when to look again. -/
inductive ArpQuiet (y : lm.State) : Prop
  | early (ahead : y.now < y.arp_due)
  | idle {count place : Usize} {next : U64} (due : ¬ y.now < y.arp_due) (unspent : NoSpent y y.now)
      (wanted : Link.wanted lm.mem y y.now = ok count) (len : Link.neighbours_len lm.mem y = ok count)
      (nextArp : Link.next_arp lm.mem y = ok next) (free : Link.free_place lm.mem y y.now = ok place)
      (again : y.arp_due = LinkEffect.idleDue next y.now place count)

theorem ArpGoes.run {y : lm.State} {hd : fictionet_core.layer.Header fictionet_interface_frames.Device} (goes : ArpGoes y hd) :
    LinkEffect.PrepareArp lm.mem y.now y (some hd) y := by
  obtain ⟨due, unspent, ⟨_, _, wanted, len, found⟩, rfl⟩ := goes
  exact .request due ((LinkEffect.request_header_effect lm.mem y _ _).mpr
    (.scanned due (fail_rest unspent) (.ready wanted len found)))

theorem ArpQuiet.run {y : lm.State} (quiet : ArpQuiet y) : LinkEffect.PrepareArp lm.mem y.now y none y := by
  cases quiet with
  | early ahead => exact .quiet ahead
  | idle due unspent wanted len nextArp free again =>
    have scan := LinkEffect.RequestHeaderScan.idle wanted len rfl nextArp free
    rw [← again] at scan
    exact .request due ((LinkEffect.request_header_effect lm.mem y _ _).mpr (.scanned due (fail_rest unspent) scan))

theorem ArpGoes.frame {y z : lm.State} {hd : fictionet_core.layer.Header fictionet_interface_frames.Device} (goes : ArpGoes y hd)
    (now : z.now = y.now) (due : z.arp_due = y.arp_due) (rows : z.neighbours = y.neighbours)
    (addresses : z.addresses_len = y.addresses_len) : ArpGoes z hd := by
  obtain ⟨late, unspent, ⟨index, count, wanted, len, found⟩, header⟩ := goes
  have same := LinkEffect.neighbours_len_same lm.mem rows
  exact ⟨by rwa [now, due], by unfold NoSpent; rwa [now, rows],
    ⟨index, count, by rw [now]; exact LinkEffect.wanted_same lm.mem rows addresses wanted, same.trans len, found⟩, header⟩

theorem ArpQuiet.frame {y z : lm.State} (quiet : ArpQuiet y) (now : z.now = y.now) (due : z.arp_due = y.arp_due)
    (rows : z.neighbours = y.neighbours) (addresses : z.addresses_len = y.addresses_len) : ArpQuiet z := by
  cases quiet with
  | early ahead => exact .early (by rwa [now, due])
  | idle late unspent wanted len nextArp free again =>
    have same := LinkEffect.neighbours_len_same lm.mem rows
    exact .idle (by rwa [now, due]) (by unfold NoSpent; rwa [now, rows])
      (by rw [now]; exact LinkEffect.wanted_same lm.mem rows addresses wanted) (same.trans len)
      ((LinkLayerArp.next_arp_same rows addresses).trans nextArp)
      (by rw [now, LinkEffect.free_place_same lm.mem rows]; exact free) (by rw [now, due]; exact again)

/-- The frame of header `hd` is planned at the link's clock, the link at
rest as `R` says (`AtRest`, or `AlmostRest` as `prepare` leaves it). -/
inductive PlanAt (R : lm.State → Prop) (y : lm.State) :
    fictionet_core.layer.Header fictionet_interface_frames.Device → Prop
  /-- The Neighbor Discovery frame ready at a due timer. -/
  | nd {len : Usize} :
      R y → LinkEffect.deferredAt y.deferred y.now = false → y.now ≥ y.due →
      discovery.Link.nd_ready_len lm.mem y y.now = ok len → len > 0#usize →
      PlanAt R y { len, requested := (), least := 0#usize }
  /-- The ARP request that goes next, no resolution spent. -/
  | arp {hd : fictionet_core.layer.Header fictionet_interface_frames.Device} :
      R y → LinkEffect.deferredAt y.deferred y.now = false → NdQuiet y → ArpGoes y hd → PlanAt R y hd
  /-- The head of the owed ring. -/
  | owed {slice : Slice Owed} {o : Owed} {len : Usize} :
      R y → LinkEffect.deferredAt y.deferred y.now = false → NdQuiet y → ArpQuiet y → y.owed_len ≠ 0#usize →
      lm.mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref y.owed = ok slice →
      Slice.index_usize slice y.owed_start = ok o →
      Link.owed_len_of lm.mem o = ok len →
      PlanAt R y { len, requested := (), least := 0#usize }

theorem PlanAt.rest {R : lm.State → Prop} {y : lm.State}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (plan : PlanAt R y hd) : R y := by
  cases plan <;> assumption

theorem PlanAt.mono {R R' : lm.State → Prop} {y : lm.State}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (plan : PlanAt R y hd) (r : R' y) : PlanAt R' y hd := by
  cases plan with
  | nd _ u a b c => exact .nd r u a b c
  | arp _ u a b => exact .arp r u a b
  | owed _ u a b c d e f => exact .owed r u a b c d e f

/-- At rest with no frame of Neighbor Discovery ready, the host asks with what the ARP step answers. -/
private theorem ask_rest {y : lm.State} {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (rest : AtRest y) (nd : NdQuiet y) (tail : LinkEffect.PrepareArp lm.mem y.now y header y) :
    LinkEffect.PrepareAsk lm.mem y header y := by
  by_cases due : y.now ≥ y.due
  · obtain ⟨_, len, none_⟩ := nd due
    exact .due due len none_ (rest.calm due).due tail
  · exact .idle due tail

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
  | nd _ free due len some_ => exact .asks settle free (.nd due len some_)
  | arp rest free nd goes => exact .asks settle free (ask_rest rest nd goes.run)
  | owed rest free nd arp owes slice item len => exact .owed settle free (ask_rest rest nd arp.run) owes slice item len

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

/-- **The ARP step from a link almost at rest leaves it almost at rest**, when the link it leaves has room reserved for
every live resolution: a request goes, or none does and none would if it looked again. -/
private theorem arp_step_rest {c : _root_.Link.Calls.Config} {t y : lm.State} {qt : _root_.Link.Calls.State}
    {header : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (inv : StateInv c t qt) (rest : AlmostRest t) (nd : NdQuiet t) (tail : LinkEffect.PrepareArp lm.mem t.now t header y)
    (cap : ResolutionCapacity y) :
    AlmostRest y ∧ NdQuiet y ∧ y.now = t.now ∧ header.elim (ArpQuiet y) (ArpGoes y) := by
  cases tail with
  | quiet early => exact ⟨rest, nd, rfl, .early early⟩
  | request _ run =>
    cases (LinkEffect.request_header_effect lm.mem t _ _).mp run with
    | early early => exact ⟨rest, nd, rfl, .early early⟩
    | @scanned s1 _ _ due fail scan =>
      obtain ⟨frame, grows, places⟩ := fail_frame inv.owed_up_start_lt inv.owed_up_len_le fail
      have is := scan.frame
      rw [frame] at is
      have now : y.now = t.now := by rw [is]
      have ndSame : y.nd = t.nd := by rw [is]
      have dueSame : y.due = t.due := by rw [is]
      have capped : ResolutionCapacity s1 := by rw [scan.frame] at cap; exact cap
      have unspent := no_spent_of_fail inv.owed_up_start_lt inv.owed_up_len_le fail capped
      have clock : s1.now = t.now := by rw [frame]
      refine ⟨rest.frame now ndSame dueSame (by rw [is]) (by rw [is]) (by rw [is]) inv.own_len_le (by rw [scan.frame]; exact grows)
        (by rw [is]) (by rw [is]) (by rw [scan.frame]; exact places), fun late => ?_, now, ?_⟩
      · obtain ⟨len, ready, none_⟩ := nd (by rwa [← now, ← dueSame])
        exact ⟨len, by rw [now]; exact nd_ready_len_congr ndSame inv.own_len_le ready, none_⟩
      · cases scan with
        | ready wanted len found =>
          exact ⟨by rw [clock, frame]; exact due, clock ▸ unspent, ⟨_, _, by rw [clock]; exact wanted, len, found⟩, rfl⟩
        | @idle _ count next place wanted len missing nextArp free =>
          by_cases ahead : t.now < LinkEffect.idleDue next t.now place count
          · exact .early (by rw [now]; exact ahead)
          · refine .idle (by rw [now]; exact ahead) (by rw [now]; exact unspent) ?_ len
              ?_ ?_ (by rw [now])
            · rw [now, ← missing]; exact LinkEffect.wanted_same lm.mem (s := s1) (by rfl) (by rfl) wanted
            · exact (LinkLayerArp.next_arp_same (s := s1)
                (t := { s1 with arp_due := LinkEffect.idleDue next t.now place count }) rfl rfl).trans nextArp
            · refine (LinkEffect.free_place_same lm.mem (s := s1)
                (t := { s1 with arp_due := LinkEffect.idleDue next t.now place count }) rfl _).trans ?_
              rw [now]; exact free

/-- **Every frame `prepare` plans is planned almost at rest**, from a link
with the invariant, when the link it leaves has room reserved for every
live resolution. -/
theorem plan_of_prepare {c : _root_.Link.Calls.Config} {x y : lm.State}
    {q : _root_.Link.Calls.State} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (inv : StateInv c x q) (run : lm.layer.prepare x now = ok (some hd, y))
    (cap : ResolutionCapacity y) : PlanAt AlmostRest y hd ∧ min now.val (U64.max - 1) ≤ y.now.val := by
  have after {s1 s2 s3 : lm.State} {header} (settle : LinkEffect.PrepareSettle lm.mem x now s1 s2 s3)
      (ask : LinkEffect.PrepareAsk lm.mem s3 header y) :
      (AlmostRest y ∧ min now.val (U64.max - 1) ≤ y.now.val) ∧
        ((∃ len, header = some { len, requested := (), least := 0#usize } ∧ y.now ≥ y.due ∧
          discovery.Link.nd_ready_len lm.mem y y.now = ok len ∧ len > 0#usize) ∨
        NdQuiet y ∧ header.elim (ArpQuiet y) (ArpGoes y)) := by
    obtain ⟨_, inv3, clock, rest, le⟩ := settle_almost inv settle
    rw [← clock] at le
    cases ask with
    | nd due len some_ => exact ⟨⟨rest, le⟩, .inl ⟨_, rfl, due, len, some_⟩⟩
    | due late len none_ next tail =>
      obtain rfl := Library.ok_inj (next.symm.trans (rest.calm late).due)
      obtain ⟨rest, nd, now', arp⟩ := arp_step_rest inv3 rest (fun _ => ⟨_, len, none_⟩) tail cap
      exact ⟨⟨rest, by rw [now']; exact le⟩, .inr ⟨nd, arp⟩⟩
    | idle early tail =>
      obtain ⟨rest, nd, now', arp⟩ := arp_step_rest inv3 rest (absurd · early) tail cap
      exact ⟨⟨rest, by rw [now']; exact le⟩, .inr ⟨nd, arp⟩⟩
  cases (LinkEffect.prepare_effect lm.mem x now _ _).mp run with
  | asks settle free ask =>
    obtain ⟨⟨rest, le⟩, ⟨_, is, due, len, some_⟩ | ⟨nd, goes⟩⟩ := after settle ask
    · cases is
      exact ⟨.nd rest (by rw [ask.frame]; exact free) due len some_, le⟩
    · exact ⟨.arp rest (by rw [ask.frame]; exact free) nd goes, le⟩
  | owed settle free ask owes slice item len =>
    obtain ⟨⟨rest, le⟩, ⟨_, is, -⟩ | ⟨nd, quiet⟩⟩ := after settle ask
    · cases is
    · exact ⟨.owed rest (by rw [ask.frame]; exact free) nd quiet owes slice item len, le⟩

end LinkDriven
