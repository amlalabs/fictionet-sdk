import LinkLayer.Effect.EmitSteps
import LinkLayer.Lemmas.NoHangs.Held
import LinkLayer.Step.Called
import LinkLayer.Step.FramesLeft.Written
import LinkLayer.Top.PreparedReady

/-! # A poll that sends Link's own frames comes to an end

`framesLeft now` is how many frames Link can still send of its own at `now`. A frame that `prepare` offers and `emit`
writes takes one away (`emit_uses_up`), and no call of the sending side adds one at that time. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp LinkLayerReady LinkNoHangs

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {config : fictionet_layer_link.memory.Config} {defers : Prop} {now : U64} {s ready s' : lm.State} {n : Nat}

/-- How many frames Link can still send of its own at `now`. -/
noncomputable def framesLeft (now : U64) (s : lm.State) : Nat := framesAt (advancedNow s.now now) s

/-- What the steps of the sending side keep. -/
private abbrev Bounded (now : U64) (n : Nat) (s : lm.State) : Prop := LinkReady s ∧ framesLeft now s ≤ n

private theorem step_frames (ready : LinkReady s) (step : SendStep s s') : FramesLe s.now s s' := by
  refine send_frames step (fun {_ _ sent} run => ?_) fun {out _} run => ?_
  · cases sent with
    | true => exact ⟨(write_nd_ready_frames ready run).1.le, (write_nd_ready_frames ready run).2⟩
    | false => cases write_nd_ready_steps run; exact .refl _ _
  · obtain ⟨place, count, wanted, len, same, -⟩ := write_request_effect lm.mem run
    by_cases last : place = count
    · exact same last ▸ .refl _ _
    · have less := write_request_frames wanted len last run
      exact ⟨less.1.le, less.2⟩

private theorem boundedKeeper (now : U64) (n : Nat) : SendKeeper (lm := lm) now (Bounded now n) where
  advance {s} old := ⟨linkReadyKeeper.sending.advance (now := now) old.1, by
    unfold framesLeft advancedLink; rw [advancedNow_twice]; exact old.2⟩
  dfs old run := ⟨linkReadyKeeper.dfs old.1 run, by
    rw [destination_for_send_frame run]; exact old.2⟩
  step {a b} clock old step := by
    have frames := step_frames old.1 step
    have at_ : advancedNow a.now now = a.now := congrArg Link.now (advancedLink_at clock)
    refine ⟨linkReadyKeeper.sending.step clock old.1 step, ?_⟩
    have left := old.2
    unfold framesLeft at left ⊢
    rw [frames.now, at_]
    rw [at_] at left
    exact frames.left.trans left

private theorem no_more (called : LinkCalled config defers s) : Bounded now (framesLeft now s) s :=
  ⟨called.ready.1, Nat.le_refl _⟩

theorem advance_no_more (called : LinkCalled config defers s) (ran : Link.advance lm.mem s now = ok s') :
    framesLeft now s' ≤ framesLeft now s :=
  ((boundedKeeper now _).start (no_more called) ran).holds.2

theorem emit_no_more {out out' : Slice U8} (called : LinkCalled config defers s)
    (ran : lm.layer.emit s now out = ok (s', out')) : framesLeft now s' ≤ framesLeft now s :=
  (emit_preserves (boundedKeeper now _) (no_more called) ran).2

theorem prepare_no_more {header} (called : LinkCalled config defers s)
    (ran : lm.layer.prepare s now = ok (header, s')) : framesLeft now s' ≤ framesLeft now s :=
  (prepare_preserves (boundedKeeper now _) (no_more called) ran).2

theorem want_retry_no_more {request answer} (called : LinkCalled config defers s)
    (ran : lm.layer.want_retry s now request = ok (answer, s')) : framesLeft now s' ≤ framesLeft now s :=
  (want_preserves (boundedKeeper now _) (no_more called) (want_of_want_retry lm.mem ran)).2

theorem wrap_no_more {request} {out out' : Slice U8} (called : LinkCalled config defers s)
    (ran : lm.layer.wrap s now request out = ok (s', out')) : framesLeft now s' ≤ framesLeft now s :=
  (wrap_preserves (boundedKeeper now _) (no_more called) ran).2

theorem header_no_more {request answer} (called : LinkCalled config defers s)
    (ran : lm.layer.header s request = ok (answer, s')) : framesLeft now s' ≤ framesLeft now s := by
  rw [(header_preserves_coherent called.ready.2.1.1 ran).1]
  exact Nat.le_refl _

/-- **A frame that `prepare` offers and `emit` writes leaves fewer to send.** -/
theorem emit_uses_up {header} {out out' : Slice U8} (called : LinkCalled config defers s)
    (prepared : lm.layer.prepare s now = ok (some header, ready)) (ran : lm.layer.emit ready now out = ok (s', out')) :
    framesLeft now s' < framesLeft now s := by
  obtain ⟨isReady, before⟩ := prepare_preserves (boundedKeeper now _) (no_more called) prepared
  refine lt_of_lt_of_le ?_ before
  obtain ⟨clock, frame⟩ := prepared_ready prepared
  have at_ : advancedNow ready.now now = ready.now := by rw [clock, advancedNow_twice]
  have stays : advancedLink ready now = ready := by rw [advancedLink, at_]
  have less : framesAt ready.now s' < framesAt ready.now ready ∧ s'.now = ready.now := by
    have steps := emit_steps ran
    rw [stays] at steps
    cases steps with
    | owed _ run => exact pop_owed_frames run
    | nd _ run => exact write_nd_ready_frames isReady run
    | arp none_ idle run =>
      cases write_nd_ready_steps idle with
      | none quiet =>
        obtain some_ | ⟨_, _, wanted, len, found⟩ := frame none_
        · exact absurd quiet some_
        · exact write_request_frames wanted len found run
  unfold framesLeft
  rw [less.2, at_]
  exact less.1

end LinkLayerTop
