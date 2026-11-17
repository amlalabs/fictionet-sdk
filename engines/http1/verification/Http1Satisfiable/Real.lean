import Http1Satisfiable.Capacity
import Http1Satisfiable.Feeds

/-!
# Driving an engine from real octets

`Fed` describes what the lower layer may do: octets arrive, the lower layer gives
an input the decoder's report offers, the other inputs come in between, and a
finished message hands over to the next. `Driven` is `Fed` with the engine in it:
every transition is a call the engine accepted. `Driven.fed` gives back the `Fed`
derivation and the engine's `Calls`.

The second half turns a decoder's report on concrete octets into the inputs the
lower layer gives (`inputsOf`), with the content in a chosen cut (`recutB`), by
checks a computation can discharge: `feeds_of_report`, `offered_of_report`.
-/

namespace HttpSpec.Interface

open Http1Spec.Interface

set_option autoImplicit false

/-! ## An engine driven from the wire -/

/-- The engine's state and the lower layer's position, from construction, when
every step is a call the engine accepted. The constructors are `Fed`'s. -/
inductive Driven {σ ε : Type} (impl : Engine σ ε) (dcfg : DecoderConfig) (dec : Decoder) :
    σ → Wire → Prop where
  | start (server : Bool) (recovery : Option Recovery) :
      Driven impl dcfg dec (impl.start server recovery) ⟨[], .open, none, []⟩
  | arrive {st : σ} {w : Wire} (more : Bytes) (conn : Http1Spec.ConnEnd) :
      Driven impl dcfg dec st w → w.conn = .open →
      Driven impl dcfg dec st { w with input := w.input ++ more, conn }
  | lower {st st' : σ} {w : Wire} {i : Input} {o : Observation} :
      Driven impl dcfg dec st w → Offered dcfg dec (impl.view st) w i →
      impl.take st i = some (st', o) →
      Driven impl dcfg dec st' { w with side := w.sideIn (impl.view st), taken := w.taken ++ [i] }
  | other {st st' : σ} {w : Wire} {i : Input} {o : Observation} :
      Driven impl dcfg dec st w → fromBelow i = false → impl.take st i = some (st', o) →
      Driven impl dcfg dec st' w
  | next {st : σ} {w : Wire} {side : Side} {rest : Bytes} :
      Driven impl dcfg dec st w → w.side = some side → w.taken ≠ [] →
      (dec.read dcfg side w.input w.conn).stop = some (.next rest) →
      CodecFeeds dcfg dec (impl.view st).server w.side w.input w.conn w.taken →
      Driven impl dcfg dec st { w with input := rest, taken := [] }

/-- A driven engine that meets the obligations is fed as the spec says, by calls
it accepted. -/
theorem Driven.fed {σ ε : Type} {cfg : Config} {facts : ApplicationFacts} {sf : SendFacts}
    {dcfg : DecoderConfig} {dec : Decoder} {enc : Encoder ε} {impl : Engine σ ε}
    (h : Obligations cfg facts sf dcfg dec enc impl) {st : σ} {w : Wire}
    (hd : Driven impl dcfg dec st w) : Fed cfg facts dcfg dec (impl.view st) w ∧ Calls impl st := by
  induction hd with
  | start server recovery =>
    exact ⟨by rw [(h.start server recovery).1]; exact .start server recovery,
      .start server recovery⟩
  | arrive more conn _ hc ih => exact ⟨.arrive more conn ih.1 hc, ih.2⟩
  | @lower st st' w i o _ ho hs ih =>
    have hstep := h.step st i
    rw [Engine.take_some.mp hs] at hstep
    exact ⟨.lower ih.1 ho hstep.1, .step ih.2 hs⟩
  | @other st st' w i o _ hfb hs ih =>
    have hstep := h.step st i
    rw [Engine.take_some.mp hs] at hstep
    exact ⟨.other ih.1 hfb hstep.1, .step ih.2 hs⟩
  | next _ hside hne hstop hfeeds ih => exact ⟨.next ih.1 hside hne hstop hfeeds, ih.2⟩

/-- `Driven.lower`, ending at a wire given in full. -/
theorem Driven.lower' {σ ε : Type} {impl : Engine σ ε} {dcfg : DecoderConfig} {dec : Decoder}
    {st st' : σ} {w w' : Wire} {i : Input} {o : Observation} (hd : Driven impl dcfg dec st w)
    (ho : Offered dcfg dec (impl.view st) w i) (hs : impl.take st i = some (st', o))
    (hw : w' = { w with side := w.sideIn (impl.view st), taken := w.taken ++ [i] }) :
    Driven impl dcfg dec st' w' := hw ▸ hd.lower ho hs

/-- `Driven.arrive`, ending at a wire given in full. -/
theorem Driven.arrive' {σ ε : Type} {impl : Engine σ ε} {dcfg : DecoderConfig} {dec : Decoder}
    {st : σ} {w w' : Wire} (more : Bytes) (hd : Driven impl dcfg dec st w) (hc : w.conn = .open)
    (hw : w' = { w with input := w.input ++ more, conn := .open }) :
    Driven impl dcfg dec st w' := hw ▸ hd.arrive more .open hc

/-- `Driven.next`, ending at a wire given in full. -/
theorem Driven.next' {σ ε : Type} {impl : Engine σ ε} {dcfg : DecoderConfig} {dec : Decoder}
    {st : σ} {w w' : Wire} {side : Side} {rest : Bytes} (hd : Driven impl dcfg dec st w)
    (hside : w.side = some side) (hne : w.taken ≠ [])
    (hstop : (dec.read dcfg side w.input w.conn).stop = some (.next rest))
    (hf : CodecFeeds dcfg dec (impl.view st).server w.side w.input w.conn w.taken)
    (hw : w' = { w with input := rest, taken := [] }) : Driven impl dcfg dec st w' :=
  hw ▸ hd.next hside hne hstop hf

/-! ## From a report to the lower layer's inputs -/

/-- The engine diagnosis of a protocol request error: `ErrorFor` as a function. -/
def errorOf : Http1Spec.RequestError → Error
  | .wsBeforeColon | .obsFold | .badRequestLine | .malformed => .malformed
  | .host | .httpEmptyHost | .userinfo => .badHost
  | .targetTooLong => .targetTooLong
  | .headerTooLarge | .trailerTooLarge => .fieldsTooLarge
  | .methodTooLong => .methodTooLong
  | .connectPort => .badTargetPort
  | .expectationFailed => .expectationFailed
  | .framing .teNotChunkedFinal | .framing .invalidTransferEncoding => .nonfinalChunked
  | .framing .invalidContentLength => .invalidLength
  | .framing .bothClTe => .bothFraming
  | .framing .repeatedClRejected => .repeatedLength
  | .unknownCoding => .unknownCoding
  | .chunkedParams | .compressionParams => .codingParameters
  | .badChunked => .brokenChunked
  | .versionNotSupported => .unsupportedVersion
  | .lengthRequired => .lengthRequired
  | .contentTooLarge => .contentTooLarge

theorem errorFor_errorOf (e : Http1Spec.RequestError) : ErrorFor e (errorOf e) := by
  cases e with
  | framing f => cases f <;> constructor
  | _ => constructor

/-- The engine input for a decoder event on this side (`CodecInput` as a
function), when the side reports such an event. -/
def inputOf : Side → Event → Option Input
  | _, .content d => some (.content d)
  | _, .endBody t => some (.endBody t)
  | _, .unsafeTrailers => some (.brokenBody .malformed)
  | .request, .requestHead r k => some (.requestHead r k)
  | .request, .rejectedRequest r k e => some (.rejectedRequest r k (errorOf e))
  | .request, .rejectedHead e m => some (.rejectedHead (errorOf e) m)
  | .request, .unsafeRequest m => some (.rejectedHead .malformed m)
  | .request, .brokenBody e => some (.brokenBody (errorOf e))
  | .response _ _, .responseHead r k => some (.responseHead r k)
  | .response m _, .rejectedResponse f => some (.rejectedHead (responseError f) m)
  | .response _ _, .brokenBody _ => some (.brokenBody .brokenChunked)
  | _, _ => none

theorem inputOf_sound {side : Side} {ev : Event} {i : Input} (h : inputOf side ev = some i) :
    CodecInput side ev i := by
  cases side <;> cases ev <;> simp only [inputOf, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> first
      | exact .rejectedRequest _ _ _ _ (errorFor_errorOf _)
      | exact .rejectedHead _ _ _ (errorFor_errorOf _)
      | exact .brokenRequest _ _ (errorFor_errorOf _)
      | constructor

/-- The engine inputs for a list of events. -/
def inputsOf (side : Side) : List Event → Option (List Input)
  | [] => some []
  | ev :: evs =>
    match inputOf side ev, inputsOf side evs with
    | some i, some is => some (i :: is)
    | _, _ => none

theorem inputsOf_sound {side : Side} : ∀ {evs : List Event} {ins : List Input},
    inputsOf side evs = some ins → Http1Spec.Each2 (CodecInput side) evs ins
  | [], ins, h => by
    simp only [inputsOf, Option.some.injEq] at h
    subst h
    exact .nil
  | ev :: evs, ins, h => by
    simp only [inputsOf] at h
    split at h
    · rename_i i is hi his
      simp only [Option.some.injEq] at h
      subst h
      exact .cons (inputOf_sound hi) (inputsOf_sound his)
    · cases h

/-- No content event is empty. -/
def contentNonempty : List Event → Bool
  | [] => true
  | .content d :: evs => !d.isEmpty && contentNonempty evs
  | _ :: evs => contentNonempty evs

theorem contentNonempty_sound : ∀ {evs : List Event}, contentNonempty evs = true →
    ∀ d, Event.content d ∈ evs → d ≠ []
  | [], _, d, hd => by cases hd
  | ev :: evs, h, d, hd => by
    rcases List.mem_cons.mp hd with hd | hd
    · subst hd
      simp only [contentNonempty, Bool.and_eq_true, Bool.not_eq_true'] at h
      rintro rfl
      exact absurd h.1 (by simp)
    · refine contentNonempty_sound ?_ d hd
      cases ev <;> first
        | exact h
        | (simp only [contentNonempty, Bool.and_eq_true] at h; exact h.2)

/-- `cut` is the events `evs` with the content cut differently: `Recut` as a
check. -/
def recutB (evs cut : List Event) : Bool :=
  decide (joinContent cut = joinContent evs) && contentNonempty cut

theorem recut_of_recutB {evs cut : List Event} (h : recutB evs cut = true) : Recut evs cut := by
  simp only [recutB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, contentNonempty_sound h.2⟩

/-- The lower layer's inputs for the decoder's report on `input`, the stream
open, with the content in the cut `cut`, when the decoder has not stopped inside
a response body (`stoppedInBody`; there the feed ends with
`.brokenBody .incomplete`). -/
theorem feeds_of_report {dcfg : DecoderConfig} {dec : Decoder} {server : Bool} {side : Side}
    {input : Bytes} {cut : List Event} {ins : List Input}
    (hrc : recutB (dec.read dcfg side input .open).events cut = true)
    (hins : inputsOf side cut = some ins)
    (hgo : (decide ((dec.read dcfg side input .open).stop = some .close) &&
      stoppedInBody side (dec.read dcfg side input .open).events) = false := by decide +kernel) :
    CodecFeeds dcfg dec server (some side) input .open ins := by
  refine ⟨0, cut, ins, [], Nat.zero_le _, recut_of_recutB hrc, inputsOf_sound hins, ?_, by simp⟩
  rw [ite_eq_right (by simp), ite_eq_right]
  intro h
  rw [h.2, decide_eq_true h.1] at hgo
  cases hgo

/-- The lower layer offers `i`: the decoder's report on the octets so far, in
the cut `cut`, gives the inputs already taken, then `i`. -/
theorem offered_of_report {dcfg : DecoderConfig} {dec : Decoder} {s : State} {w : Wire}
    {i : Input} {side : Side} {cut : List Event} {ins more : List Input}
    (hread : s.read = .head ∨ ∃ rd, s.read = .body rd) (hside : w.sideIn s = some side)
    (hconn : w.conn = .open)
    (hrc : recutB (dec.read dcfg side w.input .open).events cut = true)
    (hins : inputsOf side cut = some ins) (hp : ins = w.taken ++ i :: more)
    (hgo : (decide ((dec.read dcfg side w.input .open).stop = some .close) &&
      stoppedInBody side (dec.read dcfg side w.input .open).events) = false := by decide +kernel) :
    Offered dcfg dec s w i := by
  have hf : CodecFeeds dcfg dec s.server (w.sideIn s) w.input w.conn ins := by
    rw [hside, hconn]
    exact feeds_of_report hrc hins hgo
  have hpre : w.taken ++ [i] <+: ins := ⟨more, by rw [hp]; simp⟩
  unfold Offered
  rcases hread with h | ⟨rd, h⟩ <;> rw [h] <;> exact ⟨ins, hf, hpre⟩

#print axioms Driven.fed
#print axioms feeds_of_report
#print axioms offered_of_report

end HttpSpec.Interface
