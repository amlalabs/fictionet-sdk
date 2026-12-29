import LinkLayer.Lemmas.Nd.Recv.RefreshWaiting
import LinkLayer.Top.Deps.Clock

/-! # The start of a call

A call first moves the clock to its time and puts off to it the timers of the solicitations that wait for an address
test: nothing that was not overdue is late from there on. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c : _root_.Link.Calls.Config} {s : lm.State} {q q1 : _root_.Link.Calls.State}

/-- The state `q1` and the events `es` a call at `now` starts with. -/
structure CallStart (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (now : U64)
    (q1 : _root_.Link.Calls.State) (es : List _root_.Link.Calls.Ev) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q1
  puts : PutsOff now.val q.nd es
  silent : ∀ e ∈ es, LinkSilentStamped c now.val e
  keeps : ∀ e ∈ es, KeepsPlaces e
  arp : q1.arp = { q.arp with clock := now.val }
  inv : StateInv c { s with now := now } q1
  clean : SettledAt c s q now.val → CleanAt c { s with now := now } q1 now.val
  /-- Nor is anything late the time after, unless it was overdue then. -/
  clean_next : SettledAt c s q now.val → SettledAt c s q (now.val + 1) →
    CleanAt c { s with now := now } q1 (now.val + 1)

theorem call_start (inv : StateInv c s q) {now : U64} (behind : s.now.val ≤ now.val) :
    ∃ q1 es, CallStart c s q now q1 es := by
  obtain ⟨missed, seen⟩ := _root_.Link.Calls.exists_missedAt c q.nd now.val
  have held : waiting q.nd ⊆ q.nd.owedNs := by
    unfold waiting
    split <;> simp
  have moved := (LinkLayerNdRecv.putOff_keeps_inv (inv.tick now behind) held).with_missedDeadline missed
    fun old => seen.mpr (.inl old)
  have unmissed (settled : SettledAt c s q now.val) : missed = false := Bool.eq_false_iff.mpr fun marked =>
    (seen.mp marked).elim (fun old => by simp [settled.1] at old) settled.2.1
  refine ⟨started q now.val missed, startEvents q.nd now.val,
    { runs := runs_started (inv.clock_eq.le.trans behind) inv.ipv6_enabled seen
      puts := putsOff_startEvents
      silent := fun e member => ?_
      keeps := fun e member => ?_
      arp := rfl
      inv := moved
      clean := fun settled =>
        cleanAt_of_not_overdue moved (le_refl _) (unmissed settled) (not_late_started settled.2.1)
      clean_next := fun settled next => cleanAt_of_not_overdue moved (Nat.le_succ _) (unmissed settled)
        (not_late_started next.2.1 (by rw [inv.timerSlack_eq]; omega)) }⟩
  · rcases mem_startEvents member with rfl | ⟨a, act, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rcases mem_startEvents member with rfl | ⟨a, act, rfl⟩ <;> trivial

/-- What is on time the time after was on time before. -/
theorem SettledAt.before (inv : StateInv c s q) (quiet : Quiet c s q) {t : Nat} (behind : s.now.val ≤ t)
    (next : SettledAt c s q (t + 1)) : SettledAt c s q t :=
  ⟨next.1, fun over => next.2.1 (overdue_mono over (Nat.le_succ t) (no_deferral_of_quiet inv quiet next.1 behind over)),
    next.2.2⟩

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

end LinkLayerTop
