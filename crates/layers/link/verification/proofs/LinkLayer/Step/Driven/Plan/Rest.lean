import LinkLayer.Lemmas.Nd.Bridge.Base.TimersNoop
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.NextDue.Congr
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.WakeProgress.ExpireHeld

/-! # A link at rest at its clock

`prepare` and `pull` both start by running the link's timers when they are
due, and `prepare` prunes the owed frames when there are any. A link is at
rest (`AtRest`) when that second pass changes nothing: the timers are calm
(`TimersCalm`) whenever they are due, and no anycast advertisement in the
owed ring is past its window. Then `prepare`'s shared prefix is the identity
(`settle_rest`). Being at rest reads only the clock, Neighbor Discovery's
state, `due` and the owed ring, so it survives the ARP failure pass and the
owed-up pops (`AtRest.frame`); the one clause that reads the owed-up ring,
an exhausted `Incomplete` row held while the ring is full, never applies to
a link with room reserved for every live resolution
(`liveRowQuiet_of_capacity`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdBridge LinkLayerNdCore Machines

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Every queued anycast advertisement is inside its window, or the layer
below answered "later" the time before, which keeps it queued
(`discovery.rs` `expire_anycast_owed`: `expired` needs `!deferred_before`). -/
def AnycastOwedKept (s : lm.State) : Prop :=
  ∀ out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8),
    ∀ t : U64, out.anycast_at = .At t →
      s.now.val < t.val + 1001 ∨ LinkEffect.deferredBefore s s.now = true

theorem AnycastOwedKept.of_fresh {s : lm.State} (fresh : AnycastOwedFresh s) : AnycastOwedKept s :=
  fun out hout t h => Or.inl (fresh out hout t h)

theorem AnycastOwedKept.fresh {s : lm.State} (kept : AnycastOwedKept s)
    (hdb : LinkEffect.deferredBefore s s.now = false) : AnycastOwedFresh s := by
  intro out hout t h
  rcases kept out hout t h with h1 | h1
  · exact h1
  · rw [hdb] at h1; cases h1

/-- No queued anycast advertisement is late, or kept by a "later", while the
clock, the two "later" times and the owed ring stay. -/
theorem AnycastOwedKept.frame {s s' : lm.State} (kept : AnycastOwedKept s)
    (now : s'.now = s.now) (owed : s'.owed = s.owed) (start : s'.owed_start = s.owed_start)
    (len : s'.owed_len = s.owed_len) (last : s'.last_deferral = s.last_deferral)
    (prior : s'.prior_deferral = s.prior_deferral) : AnycastOwedKept s' := by
  unfold AnycastOwedKept LinkEffect.deferredBefore at *
  rw [now, owed, start, len, last, prior]; exact kept

/-- The link at rest at its clock: the timers are calm whenever they are
due, and no queued anycast advertisement is past its window unless a
"later" the time before keeps it. -/
structure AtRest (s : lm.State) : Prop where
  calm : s.now ≥ s.due → TimersCalm s
  fresh : AnycastOwedKept s

/-- `advance` at the link's own clock changes nothing. -/
theorem advance_self (s : lm.State) : Link.advance lm.mem s s.now = ok s := by
  rw [advance_spec]
  have h : ¬ (callNow s.now > s.now) := not_callNow_gt (Nat.min_le_left _ _)
  simp only [h, ↓reduceIte]

/-- `advance` at a time not past the link's clock changes nothing. -/
theorem advance_noop (s : lm.State) {now : U64} (le : min now.val (U64.max - 1) ≤ s.now.val) :
    Link.advance lm.mem s now = ok s := by
  rw [advance_spec]
  have h : ¬ (callNow now > s.now) := not_callNow_gt le
  simp only [h, ↓reduceIte]

/-- At rest, the timers due at the clock change nothing. -/
theorem timers_rest {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (rest : AtRest s) (due : s.now ≥ s.due) :
    discovery.Link.timers lm.mem s s.now = ok s :=
  timers_noop inv (rest.calm due)

/-- At rest, the prune changes nothing. -/
theorem prune_rest {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (rest : AtRest s) :
    discovery.Link.prune_owed lm.mem s s.now = ok s := by
  rw [LinkEffect.prune_owed_eq]
  have settled : (if s.now ≥ s.due then discovery.Link.timers lm.mem s s.now else ok s) = ok s := by
    by_cases due : s.now ≥ s.due
    · rw [ite_eq_left due]; exact timers_rest inv rest due
    · rw [ite_eq_right due]
  rw [settled, Std.bind_ok]
  obtain ⟨s', _, _, post⟩ := expire_anycast_owed_spec inv
  cases hdb : LinkEffect.deferredBefore s s.now with
  | true =>
    have run := post.run
    have e := LinkLayerWakeProgress.expire_anycast_owed_held inv.owed_start_lt inv.owed_len_le hdb run
    rw [e] at run
    exact run
  | false => rw [post.run, post.kept (Or.inl (rest.fresh.fresh hdb))]

/-- **At rest, `prepare`'s prefix is the identity**: the clock at its own
time, the due timers and the prune change nothing. -/
theorem settle_rest {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (rest : AtRest s) {now : U64} (le : min now.val (U64.max - 1) ≤ s.now.val) :
    LinkEffect.PrepareSettle lm.mem s now s s s where
  advance := advance_noop s le
  timers := by
    by_cases due : s.now ≥ s.due
    · exact .due due (timers_rest inv rest due)
    · exact .early due
  prune := by
    by_cases owed : s.owed_len > 0#usize
    · exact .owed owed (prune_rest inv rest)
    · exact .empty owed

/-- A live row with room reserved for its failure notice is quiet whatever
the owed-up ring holds. -/
theorem liveRowQuiet_of_capacity {s s' : lm.State} {n : nd.Neighbour6}
    (cap : ResolutionCapacity s) (mem : n ∈ s.nd.cache.val) (nz : n.address ≠ 0#u128)
    (live : n.failed = false) (quiet : LiveRowQuiet s n) (now : s'.now = s.now)
    (ret : s'.nd.retrans_ms = s.nd.retrans_ms) (rch : s'.nd.reachable_ms = s.nd.reachable_ms) :
    LiveRowQuiet s' n := by
  refine ⟨fun h => by rw [now, rch]; exact quiet.1 h, fun h => by rw [now]; exact quiet.2.1 h, ?_⟩
  intro h
  rw [now, ret]
  rcases h with ⟨inc, -⟩ | probe
  · have pending : isPendingNd n = true := by simp [isPendingNd, nz, live, inc]
    exact quiet.2.2 (Or.inl ⟨inc, Or.inr (cap.room_for_nd mem pending)⟩)
  · exact quiet.2.2 (Or.inr probe)

private theorem goes_on_frame {s s' : lm.State}
    (goes : ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → ¬ Ends s nb)
    (now : s'.now = s.now) (nd : s'.nd = { s.nd with router_told := s'.nd.router_told })
    (up : s.owed_up_len.val ≤ s'.owed_up_len.val ∨ ResolutionCapacity s)
    (ups : s'.owed_up.val.length = s.owed_up.val.length) :
    ∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 → ¬ Ends s' nb := by
  intro nb hnb hnz ends'
  rw [nd] at hnb
  refine goes nb hnb hnz ?_
  rcases up with grow | cap
  · exact ends'.of_later now (by rw [nd]) (by rw [nd]) (by rw [nd]) grow ups
  · refine ⟨now ▸ ends'.1.of_same (by rw [nd]) (by rw [nd]) (by rw [nd]), fun hinc hlive => ?_⟩
    have pending : isPendingNd nb = true := by simp [isPendingNd, hnz, hlive, hinc]
    exact cap.room_for_nd hnb pending

/-- Calm timers survive a change to the last reported router when the time,
deadline and live cache rows stay quiet. -/
theorem _root_.LinkLayerNdBridge.TimersCalm.frame {s s' : lm.State} (calm : TimersCalm s) (now : s'.now = s.now)
    (nd : s'.nd = { s.nd with router_told := s'.nd.router_told })
    (due : s'.due = s.due) (own : s.nd.own_len.val ≤ 4)
    (up : s.owed_up_len.val ≤ s'.owed_up_len.val ∨ ResolutionCapacity s)
    (rows : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.failed = false → n.want_ns = .Nothing →
      LiveRowQuiet s' n)
    (ups : s'.owed_up.val.length = s.owed_up.val.length := by rfl) :
    TimersCalm s' where
  quiescent := by
    obtain ⟨d, c, r⟩ := calm.quiescent
    refine ⟨?_, ?_, ?_⟩
    · intro i hi o ho ht hs
      rw [now, nd]; rw [nd] at hi ho; exact d i hi o ho ht hs
    · intro n hn hnz hl hw
      rw [nd] at hn; exact rows n hn hnz hl hw
    · intro rt hrt hnz
      rw [now]; rw [nd] at hrt; exact r rt hrt hnz
  failed := by
    intro nb hnb hnz hf
    rw [now]; rw [nd] at hnb; exact calm.failed nb hnb hnz hf
  goes_on := goes_on_frame calm.goes_on now nd up ups
  due := by
    rw [due]; exact next_due_congr nd own calm.due

/-- No queued anycast advertisement is late while the clock and the owed
ring stay. -/
theorem AnycastOwedFresh.frame {s s' : lm.State} (fresh : AnycastOwedFresh s)
    (now : s'.now = s.now) (owed : s'.owed = s.owed) (start : s'.owed_start = s.owed_start)
    (len : s'.owed_len = s.owed_len) : AnycastOwedFresh s' := by
  unfold AnycastOwedFresh at *
  rw [now, owed, start, len]; exact fresh

/-- **At rest stays at rest** while the clock, Neighbor Discovery's state,
`due` and the owed ring stay, and the owed-up ring only grows or has room
reserved for every live resolution. -/
theorem AtRest.frame {s s' : lm.State} (rest : AtRest s) (now : s'.now = s.now)
    (nd : s'.nd = { s.nd with router_told := s'.nd.router_told })
    (due : s'.due = s.due) (owed : s'.owed = s.owed)
    (start : s'.owed_start = s.owed_start) (len : s'.owed_len = s.owed_len)
    (own : s.nd.own_len.val ≤ 4)
    (up : s.owed_up_len.val ≤ s'.owed_up_len.val ∨ ResolutionCapacity s)
    (last : s'.last_deferral = s.last_deferral) (prior : s'.prior_deferral = s.prior_deferral)
    (ups : s'.owed_up.val.length = s.owed_up.val.length := by rfl) :
    AtRest s' where
  calm := by
    intro hdue
    have hdue' : s.now ≥ s.due := by rw [← now, ← due]; exact hdue
    have calm := rest.calm hdue'
    refine calm.frame now nd due own up ?_ ups
    intro n hn hnz hl hw
    have quiet := calm.quiescent.2.1 n hn hnz hl hw
    rcases up with grow | cap
    · exact liveRowQuiet_mono quiet now (by rw [nd]) (by rw [nd]) grow ups
    · exact liveRowQuiet_of_capacity cap hn hnz hl quiet now (by rw [nd]) (by rw [nd])
  fresh := rest.fresh.frame now owed start len last prior

/-- Everything `timers` reads is settled at the link's clock but the failed
holds, which may still run out there: what a pass of `timers` leaves. -/
structure TimersAlmost (s : lm.State) : Prop where
  quiescent : TimersQuiescentFull s
  goes_on : ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → ¬ Ends s nb
  due : discovery.Link.next_due lm.mem s = ok s.due

theorem _root_.LinkLayerNdBridge.TimersCalm.almost {s : lm.State} (calm : TimersCalm s) :
    TimersAlmost s :=
  ⟨calm.quiescent, calm.goes_on, calm.due⟩

/-- `timers` almost calm, and failed holds not due, is calm. -/
theorem TimersAlmost.calm {s : lm.State} (almost : TimersAlmost s)
    (failed : ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → nb.failed = true →
      s.now.val < nb.deadline.val) : TimersCalm s :=
  ⟨almost.quiescent, failed, almost.goes_on, almost.due⟩

/-- The link as a pass of the timers and the prune leave it: the timers
almost calm whenever they are due, and no queued anycast advertisement late. -/
structure AlmostRest (s : lm.State) : Prop where
  calm : s.now ≥ s.due → TimersAlmost s
  fresh : AnycastOwedKept s

theorem AtRest.almost {s : lm.State} (rest : AtRest s) : AlmostRest s :=
  ⟨fun due => (rest.calm due).almost, rest.fresh⟩

/-- Almost calm timers survive a change to the last reported router when
the time, deadline and live cache rows stay quiet. -/
theorem TimersAlmost.frame {s s' : lm.State} (almost : TimersAlmost s) (now : s'.now = s.now)
    (nd : s'.nd = { s.nd with router_told := s'.nd.router_told })
    (due : s'.due = s.due) (own : s.nd.own_len.val ≤ 4)
    (up : s.owed_up_len.val ≤ s'.owed_up_len.val ∨ ResolutionCapacity s)
    (rows : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.failed = false → n.want_ns = .Nothing →
      LiveRowQuiet s' n)
    (ups : s'.owed_up.val.length = s.owed_up.val.length := by rfl) :
    TimersAlmost s' where
  quiescent := by
    obtain ⟨d, c, r⟩ := almost.quiescent
    refine ⟨?_, ?_, ?_⟩
    · intro i hi o ho ht hs
      rw [now, nd]; rw [nd] at hi ho; exact d i hi o ho ht hs
    · intro n hn hnz hl hw
      rw [nd] at hn; exact rows n hn hnz hl hw
    · intro rt hrt hnz
      rw [now]; rw [nd] at hrt; exact r rt hrt hnz
  goes_on := goes_on_frame almost.goes_on now nd up ups
  due := by
    rw [due]; exact next_due_congr nd own almost.due

/-- Almost at rest stays so while the clock, Neighbor Discovery's state,
`due` and the owed ring stay, and the owed-up ring only grows. -/
theorem AlmostRest.frame {s s' : lm.State} (rest : AlmostRest s) (now : s'.now = s.now)
    (nd : s'.nd = s.nd) (due : s'.due = s.due) (owed : s'.owed = s.owed)
    (start : s'.owed_start = s.owed_start) (len : s'.owed_len = s.owed_len)
    (own : s.nd.own_len.val ≤ 4) (up : s.owed_up_len.val ≤ s'.owed_up_len.val)
    (last : s'.last_deferral = s.last_deferral) (prior : s'.prior_deferral = s.prior_deferral)
    (ups : s'.owed_up.val.length = s.owed_up.val.length := by rfl) :
    AlmostRest s' where
  calm := by
    intro hdue
    have hdue' : s.now ≥ s.due := by rw [← now, ← due]; exact hdue
    have almost := rest.calm hdue'
    refine almost.frame now (by rw [nd]) due own (Or.inl up) ?_ ups
    intro n hn hnz hl hw
    exact liveRowQuiet_mono (almost.quiescent.2.1 n hn hnz hl hw) now (by rw [nd]) (by rw [nd]) up ups
  fresh := rest.fresh.frame now owed start len last prior

end LinkDriven
