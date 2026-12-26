import LinkLayer.Lemmas.Nd.Recv.RefreshWaiting
import LinkLayer.Top.Deps.SilentAtRuns

/-! # The start of a call and its end

A call first moves the clock to its time and puts off to it the timers of the solicitations that wait for an address
test (`call_start`): nothing that was not overdue is late from there on. `finish_call` joins this start to what the
call did after it. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerProgress
open LinkLayerForm (LinkCrossed)

set_option autoImplicit false

namespace LinkLayerTop

variable {c : _root_.Link.Calls.Config} {s s' : ArrayLink} {q q1 q' : _root_.Link.Calls.State}

/-- The state `q1` and the events `es` a call at `now` starts with. -/
structure CallStart (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (now : U64)
    (q1 : _root_.Link.Calls.State) (es : List _root_.Link.Calls.Ev) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q1
  puts : PutsOff now.val q.nd es
  silent : ∀ e ∈ es, LinkSilentStamped c now.val e
  arp : q1.arp = { q.arp with clock := now.val }
  inv : StateInv c { s with now := now } q1
  clean : SettledAt c s q now.val → CleanAt c { s with now := now } q1 now.val

theorem call_start (inv : StateInv c s q) {now : U64} (behind : s.now.val ≤ now.val) :
    ∃ q1 es, CallStart c s q now q1 es := by
  obtain ⟨missed, seen⟩ := _root_.Link.Calls.exists_missedAt c q.nd now.val
  have held : waiting q.nd ⊆ q.nd.owedNs := by
    unfold waiting
    split <;> simp
  have moved := (LinkLayerNdRecv.putOff_keeps_inv (inv.tick now behind) held).with_missedDeadline missed
    fun old => seen.mpr (.inl old)
  refine ⟨started q now.val missed, startEvents q.nd now.val,
    { runs := runs_started (inv.clock_eq.le.trans behind) inv.ipv6_enabled seen
      puts := putsOff_startEvents
      silent := fun e member => ?_
      arp := rfl
      inv := moved
      clean := fun settled => ?_ }⟩
  · rcases mem_startEvents member with rfl | ⟨a, act, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have unmissed : missed = false := Bool.eq_false_iff.mpr fun marked =>
      (seen.mp marked).elim (fun old => by simp [settled.1] at old) settled.2.1
    exact cleanAt_of_not_overdue moved (le_refl _) unmissed (not_late_started settled.2.1)

theorem CallStart.below_nil {now : U64} {es : List _root_.Link.Calls.Ev} (start : CallStart c s q now q1 es) :
    es.flatMap (_root_.Link.Calls.rfc c).below = [] :=
  List.flatMap_eq_nil_iff.mpr fun e member => (start.silent e member).below_nil

theorem CallStart.above_nil {now : U64} {es : List _root_.Link.Calls.Ev} (start : CallStart c s q now q1 es) :
    es.flatMap (_root_.Link.Calls.rfc c).above = [] :=
  List.flatMap_eq_nil_iff.mpr fun e member => (start.silent e member).above_nil

theorem CallStart.up_nil {now : U64} {es : List _root_.Link.Calls.Ev} (start : CallStart c s q now q1 es) :
    es.flatMap (_root_.Link.Calls.rfc c).up = [] :=
  List.flatMap_eq_nil_iff.mpr fun e member => (start.silent e member).up_nil

theorem CallStart.down_nil {now : U64} {es : List _root_.Link.Calls.Ev} (start : CallStart c s q now q1 es) :
    es.flatMap (_root_.Link.Calls.rfc c).down = [] :=
  List.flatMap_eq_nil_iff.mpr fun e member => (start.silent e member).down_nil

/-- Events that carry the clock's time, or none, leave the clock. -/
theorem runs_clock_stays {t : Nat} {es : List _root_.Link.Calls.Ev}
    (runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q') (clock : q.arp.clock = t)
    (times : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t) :
    q'.arp.clock = t := by
  induction runs with
  | nil same => rw [same, clock]
  | @snoc _ _ _ e _ step before =>
    have moved := step_clock step
    rcases times e (by simp) with untimed | timed
    · rw [untimed] at moved
      exact moved.trans (before fun e member => times e (List.mem_append_left _ member))
    · rw [timed] at moved
      exact moved.2

/-- The end of a call at `now`: it started at `now1`, did `es`, and leaves `TopRel`. -/
theorem finish_call {l es es1 : List _root_.Link.Calls.Ev} {now now1 : U64} {h xs : LinkCrossed}
    (rel : TopRelBody c s l h q) (start : CallStart c s q now1 q1 es1)
    (clock : now1.val = max s.now.val (min now.val (U64.max - 1)))
    (runs : Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es q')
    (below : es.flatMap (_root_.Link.Calls.rfc c).below = Machines.Calls.tookBelow linkReading h xs)
    (above : es.flatMap (_root_.Link.Calls.rfc c).above = Machines.Calls.tookAbove linkReading h xs)
    (up : List.Forall₂ linkReading.up (Machines.Calls.ups xs) (es.flatMap (_root_.Link.Calls.rfc c).up))
    (down : List.Forall₂ linkReading.down (Machines.Calls.downs xs) (es.flatMap (_root_.Link.Calls.rfc c).down))
    (times : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now1.val)
    (inv : StateInv c s' q') (solicit : SolicitAtInv s') (capacity : ResolutionCapacity s')
    (clean : CleanAt c { s with now := now1 } q1 now1.val → CleanAt c s' q' now1.val)
    (undeferred : ∀ t, Machines.Calls.Ev.deferred t ∉ xs := by
      intro t member
      simp [deferred_not_mem_pulled, deferred_not_mem_answer] at member) :
    ∃ all last, FinishTopRelPost c s s' l q now h xs q' all last := by
  refine finish_topRel rel.runs rel.kept rel.inv (LinkLayerState.runs_append start.runs runs)
    (by rwa [List.flatMap_append, start.below_nil, List.nil_append])
    (by rwa [List.flatMap_append, start.above_nil, List.nil_append])
    (by rwa [List.flatMap_append, start.up_nil, List.nil_append])
    (by rwa [List.flatMap_append, start.down_nil, List.nil_append])
    (fun e member => ?_) inv solicit capacity ((runs_clock_stays runs (by rw [start.arp]) times).trans clock)
    (fun settled => ?_) (start.puts.append es) rel.quiet rel.ns_late rel.quiet_next undeferred
  · rw [← clock]
    exact (List.mem_append.mp member).elim (fun first => .inr (start.silent e first).time_eq) (times e)
  · rw [← clock] at settled ⊢
    exact (clean (start.clean settled)).settled

end LinkLayerTop
