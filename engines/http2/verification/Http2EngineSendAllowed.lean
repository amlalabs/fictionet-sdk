import Http2EngineSendPlan
import Http2EngineSend

/-! # Local HEADERS: the pieces of `allowed` against `FrameError`

The engine's `allowed` is the spec's `FrameError c .send id m` for a sent
HEADERS or interim head (RFC 9113 sections 5.1, 6.8, 8.1, 8.1.1 and 8.5),
together with the state `Transition` accepts. This file states its pure
pieces against the spec's own definitions:
- `headers_transition_spec`: `headers_transition` is `Transition` on a sent
  HEADERS (`HeadersTransition` with `Finish`), refusing exactly where the
  spec does not accept;
- `interim_transition`: an interim head moves as a HEADERS without
  END_STREAM;
- `sequence_allowed_spec`: `sequence_allowed` is `SequenceAllowed`;
- `length_ok_spec`: `length_ok` on a kept content-length is `Length` with
  no more content (`Length declared sent 0 last`), `Beyond` included;
- `room_spec`: `room` is `Room`.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineSendPlan
open Http2Spec

namespace Http2EngineSendAllowed

/-- The engine's next state is the state `Transition` accepts; `none` is
any outcome that is not an acceptance. -/
def TransIs : Option fictionet_engine_http2.streams.State → Outcome → Prop
  | some n, o => o = .accept (state n)
  | none, o => ∀ n, o ≠ .accept n

/-- RFC 9113 sections 5.1 and 8.1: `headers_transition` is `Transition` on
a sent HEADERS with END_STREAM `last`. -/
theorem headers_transition_spec (st : fictionet_engine_http2.streams.State) (last : Bool) :
    ∃ r, fictionet_engine_http2.send.headers_transition st last = ok r ∧
      TransIs r (Transition (state st) .send (.headers last)) := by
  cases st <;> cases last <;>
    simp [fictionet_engine_http2.send.headers_transition, TransIs, Transition, HeadersTransition,
      Finish, RfcState, state, Forbidden]

/-- RFC 9113 section 8.1: an interim head (never END_STREAM) has the
transition of a HEADERS without END_STREAM. -/
theorem interim_transition (s : State) (st : Nat) :
    Transition s .send (.interim st) = Transition s .send (.headers false) := rfl

/-- RFC 9113 section 8.1: `sequence_allowed` is `SequenceAllowed` on the
spec's message. -/
theorem sequence_allowed_spec (ph : fictionet_engine_http2.streams.Phase)
    (sent : fictionet_engine_http2.send.Sent) (m : Message) (hm : SentIs sent m) :
    fictionet_engine_http2.send.sequence_allowed ph sent = ok (SequenceAllowed (phase ph) m) := by
  cases sent <;> cases m <;> simp only [SentIs] at hm <;>
    cases ph <;>
    simp [fictionet_engine_http2.send.sequence_allowed, SequenceAllowed, phase,
      fictionet_engine_http2.streams.Phase.initial, hm]

/-- RFC 9113 section 8.1.1: `length_ok` on a kept content-length is
`Length declared sent 0 last`. A 64-bit count is below `Beyond`'s 2^64,
so a message that ends cannot have sent all of it. -/
theorem length_ok_spec (d : fictionet_engine_http2.fields.Declared) (sent : U64) (last : Bool) :
    fictionet_engine_http2.send.length_ok d sent last =
      ok (Length (keptLength d) sent.val 0 last) := by
  have hs : sent.val < 2 ^ 64 := by scalar_tac
  cases d with
  | Absent => rfl
  | Exactly n =>
    unfold fictionet_engine_http2.send.length_ok
    have h1 := UScalar.le_equiv sent n
    have h2 := UScalar.eq_equiv sent n
    cases last
    · simp [Length, keptLength, h1]
    · simp [Length, keptLength, h1, h2]
      rw [Bool.eq_iff_iff]; simp
  | Beyond =>
    unfold fictionet_engine_http2.send.length_ok
    cases last <;> simp [Length, keptLength] <;> omega

/-- RFC 9113 sections 5.1.2 and 6.5.2: `room` is `Room`. -/
theorem room_spec (count : Usize) (limit : Option U32) :
    fictionet_engine_http2.send.room count limit =
      ok (Room count.val (limit.map (·.val))) := by
  cases limit with
  | none => rfl
  | some n =>
    unfold fictionet_engine_http2.send.room
    have hc := Http2EngineSend.u64_cast_usize count
    have hn : (UScalar.cast .U64 n).val = n.val := by
      apply UScalar.cast_val_mod_pow_of_inBounds_eq
      have := n.hBounds
      simp_all [UScalarTy.numBits]
      omega
    have hl := UScalar.lt_equiv (UScalar.cast .U64 count) (UScalar.cast .U64 n)
    simp only [lift, bind_ok, Room, Option.map_some]
    have hd : decide (UScalar.cast .U64 count < UScalar.cast .U64 n) = decide (count.val < n.val) :=
      decide_eq_decide.mpr (by rw [hl, hc, hn])
    rw [hd]

#print axioms headers_transition_spec
#print axioms sequence_allowed_spec
#print axioms length_ok_spec
#print axioms room_spec

end Http2EngineSendAllowed
