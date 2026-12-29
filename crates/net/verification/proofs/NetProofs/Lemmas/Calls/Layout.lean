import NetProofs.Acceptance.NewMemory
import LinkLayer.Effect.Constants
import StackProofs.Lemmas.SameVec
import StackProofs.Top.SocketLayout

/-! # `Limits::layout`: how long each arena of a network is, for every limit

The one place its body, and those of the sums it takes, are opened. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open NetAccept (NetLimits sizesOf neighboursFor noticesFor)
open SameVec (thenOk)
open StackTop.SocketLayout

set_option autoImplicit false

namespace NetCalls

/-- The limits the layers take, with more places for neighbours than for default routers. -/
theorem taken_iff (limits : NetLimits) : NetAccept.Taken limits ↔
    Valid (sizesOf limits) ∧ fictionet_layer_link.nd.ROUTERS6.val < neighboursFor limits :=
  ⟨fun ⟨resets, receive, send, entries, payload, places⟩ => ⟨⟨resets, receive, send, entries, payload⟩, places⟩,
    fun ⟨⟨resets, receive, send, entries, payload⟩, places⟩ => ⟨resets, receive, send, entries, payload, places⟩⟩

/-- Every length fits a `usize`. -/
theorem fits_iff (limits : NetLimits) :
    NetAccept.Fits limits ↔ Fits (sizesOf limits) ∧ noticesFor limits ≤ Usize.max := by
  unfold NetAccept.Fits Fits rowRuns
  constructor
  · rintro ⟨allBytes, allRuns, bytes, runs, queues, metas, octets, notices⟩
    exact ⟨⟨bytes, allBytes, (Nat.le_add_right _ _).trans runs, runs, allRuns, queues, metas, octets⟩, notices⟩
  · rintro ⟨⟨bytes, allBytes, _, runs, allRuns, queues, metas, octets⟩, notices⟩
    exact ⟨allBytes, allRuns, bytes, runs, queues, metas, octets, notices⟩

/-- What `layout` answers for `limits`. -/
def Laid (limits : NetLimits) :
    core.result.Result fictionet_net.net.limits.Layout sockets.layout.LayoutError → Prop
  | .Ok need => NetAccept.Taken limits ∧ NetAccept.Fits limits ∧ Exact (sizesOf limits) need.sockets ∧
      need.neighbours.val = neighboursFor limits ∧ need.link_notices.val = noticesFor limits
  | .Err .InvalidConfig => ¬ NetAccept.Taken limits
  | .Err .Overflow => NetAccept.Taken limits ∧ ¬ NetAccept.Fits limits

/-- The sizes are the ones `build` hands on. -/
theorem sizes_run (limits : NetLimits) : fictionet_net.net.limits.Limits.config limits = ok (sizesOf limits) := by
  unfold fictionet_net.net.limits.Limits.config
  rfl

private theorem too_few_neighbours_answers (limits : NetLimits) :
    ∃ few, fictionet_net.net.limits.Limits.too_few_neighbours limits = ok few ∧
      (few = false ↔ fictionet_layer_link.nd.ROUTERS6.val < neighboursFor limits) := by
  have fewest : fictionet_net.net.limits.FEWEST_NEIGHBOURS = ok 3#usize := by
    unfold fictionet_net.net.limits.FEWEST_NEIGHBOURS
    rw [LinkEffect.routers6_eq]
    obtain ⟨sum, run, value⟩ := Library.ok_of_spec (Usize.add_spec (x := 2#usize) (y := 1#usize) (by scalar_tac))
    exact run.trans (congrArg ok (UScalar.eq_of_val_eq (by simpa using value)))
  unfold fictionet_net.net.limits.Limits.too_few_neighbours neighboursFor
  rw [LinkEffect.routers6_eq]
  cases limits.neighbours with
  | ForSockets => exact ⟨false, rfl, by simp⟩
  | Set count =>
    refine ⟨_, thenOk fewest rfl, ?_⟩
    simp only [decide_eq_false_iff_not]
    scalar_tac

/-- The places for neighbours, or `none` past `usize`. -/
private theorem neighbour_places_answers (limits : NetLimits) :
    ∃ places, fictionet_net.net.limits.Limits.neighbour_places limits = ok places ∧
      SumIs 0 (neighboursFor limits) places := by
  unfold fictionet_net.net.limits.Limits.neighbour_places neighboursFor
  cases limits.neighbours with
  | Set count => exact ⟨some count, rfl, (Nat.zero_add _).symm⟩
  | ForSockets =>
    obtain ⟨sum, run, value⟩ := add_spec limits.tcp.connections limits.udp.sockets
    simp only [run, bind_ok, fictionet_net.net.limits.NEIGHBOURS]
    cases sum <;> simp only [SumIs] at value ⊢
    · exact ⟨none, rfl, by simp only; omega⟩
    · split <;> simp only [bind_ok] <;> split <;> refine ⟨_, rfl, ?_⟩ <;> simp only <;> scalar_tac

/-- **`layout` is exact, for every limit**: it refuses exactly the limits the layers do not take and too few places for
neighbours, answers `Overflow` exactly when a length does not fit a `usize`, and otherwise gives each length. -/
theorem limits_layout_answers (limits : NetLimits) :
    ∃ answer, fictionet_net.net.limits.Limits.layout limits = ok answer ∧ Laid limits answer := by
  obtain ⟨few, fewRun, enough⟩ := too_few_neighbours_answers limits
  obtain ⟨laid, socketRun, meaning⟩ := socket_layout_spec (sizesOf limits)
  obtain ⟨places, placesRun, placed⟩ := neighbour_places_answers limits
  unfold fictionet_net.net.limits.Limits.layout
  simp only [fewRun, sizes_run, socketRun, placesRun, bind_ok]
  cases few with
  | true => exact ⟨_, rfl, fun taken => by simpa using enough.mpr ((taken_iff limits).mp taken).2⟩
  | false =>
  replace enough := enough.mp rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases laid with
  | Err why =>
    refine ⟨_, rfl, ?_⟩
    cases why with
    | InvalidConfig => exact fun taken => meaning ((taken_iff limits).mp taken).1
    | Overflow => exact ⟨(taken_iff limits).mpr ⟨meaning.1, enough⟩, fun fits => meaning.2 ((fits_iff limits).mp fits).1⟩
  | Ok sockets =>
  obtain ⟨valid, fits, exact_⟩ := meaning
  have taken := (taken_iff limits).mpr ⟨valid, enough⟩
  have over : Usize.max < noticesFor limits → Laid limits (.Err .Overflow) :=
    fun long => ⟨taken, fun fits => Nat.not_lt.mpr ((fits_iff limits).mp fits).2 long⟩
  unfold noticesFor at over
  cases places with
  | none => exact ⟨_, rfl, over (by simp only [SumIs] at placed; omega)⟩
  | some neighbours =>
  obtain ⟨failures, failuresRun, failed⟩ := mul_spec neighbours 2#usize
  simp only [failuresRun, bind_ok]
  simp only [SumIs] at placed
  cases failures with
  | none => exact ⟨_, rfl, over (by simp only [ProdIs] at failed; scalar_tac)⟩
  | some failures =>
  obtain ⟨notices, noticesRun, noticed⟩ := add_spec fictionet_layer_link.OWED_UP failures
  simp only [noticesRun, bind_ok]
  simp only [ProdIs] at failed
  rw [LinkEffect.owed_up_eq] at noticed
  cases notices with
  | none => exact ⟨_, rfl, over (by simp only [SumIs] at noticed; scalar_tac)⟩
  | some notices =>
    simp only [SumIs] at noticed
    have count : notices.val = noticesFor limits := by unfold noticesFor; scalar_tac
    exact ⟨_, rfl, taken, (fits_iff limits).mpr ⟨fits, by rw [← count]; scalar_tac⟩, exact_, by simpa using placed, count⟩

end NetCalls
