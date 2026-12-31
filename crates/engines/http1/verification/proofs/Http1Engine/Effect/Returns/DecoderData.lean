import Http1DecoderChunks
import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.DecoderPath

open Aeneas Aeneas.Std Result fictionet_proto_http1 http1.decoder
open Http1EnginePorts Http1EngineRuns
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok)
open Http1Spec Http1Spec.Ref Http1Rfc Http1Rfc.Lines
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel

set_option autoImplicit false

namespace Http1EngineReturns

variable {H L : Usize} {d next : Decoder H L} {st : Step} {seg : Slice U8}

open Http1BridgeDecoder (advance_length advance_until_close advance_finish
  advance_stopped)

open Http1DecoderChunks (Within)

def BodyZero (st : Step) : Prop :=
  st.consumed.val = 0 → st.event ≠ none →
    st.stop ≠ none ∧ ∀ span, st.event ≠ some (.Content span)

/-- A step that reports nothing and goes on has used up its input. -/
def Eats (seg : Slice U8) (st : Step) : Prop :=
  st.event = none → st.stop = none → st.consumed.val = seg.length

private theorem within_data {out result : Step} (inside : out.consumed.val ≤ seg.length)
    (limit : result.consumed.val ≤ seg.length)
    (ev : ∀ sp, result.event = some (.Content sp) →
      sp.start = out.consumed ∧ sp.end = result.consumed) :
    Within seg result := by
  refine ⟨limit, fun span report => ?_⟩
  rw [(ev span report).1, (ev span report).2]
  exact ⟨inside, limit⟩

structure PlainAdvance (seg : Slice U8) (d : Decoder H L) (out : Step) : Prop where
  plain : Offer.Plain d
  idle : BodyZero out
  within : Within seg out
  eats : Eats seg out

private theorem plain_advance (one : Offer.Plain d) (seg : Slice U8) (out : Step)
    (inside : out.consumed.val ≤ seg.length) (silent : out.event = none) :
    ∃ next result, d.advance seg out = ok (false, next, result) ∧ PlainAdvance seg next result := by
  unfold Offer.Plain at one
  cases state : d.state <;> rw [state] at one
  case Length left =>
    have more : left.val ≠ 0 := fun zero => one (UScalar.eq_of_val_eq zero)
    refine (advance_length d seg out left state inside).elim fun _ rest => ?_
    obtain ⟨result, move, spec⟩ := rest
    have facts := spec.right
    have empty := facts.left
    have data := facts.right
    have ready : out.event = none → BodyZero result := by
      intro none zero event
      by_cases size : Http1BridgeDecoder.takes seg.length out.consumed.val left.val = 0
      · exact absurd ((congrArg Step.event (empty size)).trans none) event
      · have := (data size).1
        omega
    refine ⟨_, _, move, { plain := ?_, idle := ready silent, within := ?_, eats := ?_ }⟩
    · simp only [Offer.Plain]
      split_ifs with left
      · trivial
      · exact fun zero => left (by simp [zero])
    rotate_left
    · intro quiet _
      unfold Http1BridgeDecoder.takes at empty data
      by_cases size : min (seg.length - out.consumed.val) left.val = 0
      · rw [empty size]; omega
      · exact absurd ((congrArg Step.event (data size).2).symm.trans quiet) (by simp)
    by_cases size : Http1BridgeDecoder.takes seg.length out.consumed.val left.val = 0
    · rw [empty size]
      exact ⟨inside, by simp [silent]⟩
    obtain ⟨consumed, event⟩ := data size
    unfold Http1BridgeDecoder.takes at consumed
    exact within_data inside (by omega) (by intro sp; rw [event]; simp; grind)
  case UntilClose =>
    obtain ⟨result, move, empty, data⟩ := advance_until_close d seg out state inside
    have bound : Within seg result := by
      rcases inside.lt_or_eq with lt | eq
      · exact within_data inside (data lt).1.le (by intro sp; rw [(data lt).2]; simp; grind)
      · rw [empty eq.symm]
        exact ⟨inside, by simp [silent]⟩
    refine ⟨_, _, move, { plain := by simp [Offer.Plain, state], idle := ?_, within := bound, eats := ?_ }⟩
    rotate_left
    · intro quiet _
      rcases inside.lt_or_eq with lt | eq
      · exact absurd ((congrArg Step.event (data lt).2).symm.trans quiet) (by simp)
      · rw [empty eq.symm]; exact eq
    intro zero event
    rcases inside.lt_or_eq with lt | eq
    · have := (data lt).1
      omega
    · exact absurd ((congrArg Step.event (empty eq.symm)).trans silent) event
  case Finish => exact ⟨_, _, advance_finish d seg out state,
    { plain := by simp [Offer.Plain], idle := by simp [BodyZero], within := ⟨inside, by simp⟩, eats := by simp [Eats] }⟩
  case Stopped after => exact ⟨_, _, advance_stopped d seg out after state,
    { plain := by simp [Offer.Plain, state], idle := by simp [BodyZero, silent], within := ⟨inside, by simp [silent]⟩, eats := by simp [Eats] }⟩
  all_goals contradiction

private theorem plain_loop (one : Offer.Plain d) (seg : Slice U8) (out : Step)
    (inside : out.consumed.val ≤ seg.length) (none : out.event = none) :
    ∃ pair, d.step_loop seg out true = ok pair ∧ PlainAdvance seg pair.2 pair.1 := by
  obtain ⟨mid, result, move, post⟩ := plain_advance one seg out inside none
  rw [Http1DecoderBody.step_loop_eq]
  simp only [move, ↓reduceIte, bind_ok, uncurry_apply_pair]
  rw [Http1DecoderBody.step_loop_eq]
  exact ⟨(result, mid), rfl, post⟩

theorem plain_step (one : Offer.Plain d) (seg : Slice U8) :
    ∃ pair, d.step seg = ok pair ∧ PlainAdvance seg pair.2 pair.1 := by
  rw [Http1DecoderBody.step_eq]
  exact plain_loop one seg _ (by simp) rfl

end Http1EngineReturns
