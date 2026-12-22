module

public import FictionetProtoHttp1
import all Init.Internal.Order.Basic
import all FictionetProtoHttp1.Groups.http1_chunk_line_ChunkLine_new
import all FictionetProtoHttp1.Groups.http1_class_at
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_advance
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_begin
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_chunk_end
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_chunk_line
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_chunk_size
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_content
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_end
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_enter
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_finish
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_give_up
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_head
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_impl_request
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_impl_response
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_request_done
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_response_done
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_scan
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_step_loop
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_stop
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_trailers
import all FictionetProtoHttp1.Groups.http1_head_bodiless
import all FictionetProtoHttp1.Groups.http1_head_response_head
import all FictionetProtoHttp1.Groups.http1_numeral_Numeral_new

/-! # The decoder's step over a body, and where head events come from

`protocols/http1/src/http1/decoder.rs`, as translated by Aeneas. For calls that
return `ok` (partial correctness):

- `step_length`: in a body of a known length, `step` takes
  `min seg.length l` octets of the segment as one `Content` event (none when
  it takes none), and moves to `Finish` once the body is read.
- `step_finish`: at the end of a body, `step` reports `EndBody` and stops.
- `end_length`, `end_finish`: the stream ending inside a body of a known
  length reports no event and closes; at the end of a body it reports
  `EndBody`.
- `step_head_event`: a head event comes only from the head. A request or
  response head whose body framing is no octets stops the message; one that
  declares a Content-Length `n > 0` leaves the decoder in `Length n` with no
  stop. A rejected head stops the message. From `Head`, the step reports
  only head events or none, and with no event and no stop stays in `Head`.
- `request_state`, `response_state`: starting a message puts the decoder in
  `Head`. -/

@[expose] public section

namespace Http1DecoderBody

open Aeneas Aeneas.Std Result
open fictionet_proto_http1

/-! ## `Result` -/

theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {r : β} :
    Std.bind x f = ok r ↔ ∃ a, x = ok a ∧ f a = ok r := by
  constructor
  · intro h
    induction x using Result.cases with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis i k => simp at h
    | div => simp at h
  · rintro ⟨a, rfl, h⟩
    simpa using h

theorem uncurry_eq {α β γ : Type} (f : α → β → γ) (p : α × β) : uncurry f p = f p.1 p.2 := by
  cases p; rfl

theorem ok_triple {α β γ : Type} {a a' : α} {b b' : β} {c c' : γ}
    (h : (ok (a, b, c) : Result (α × β × γ)) = ok (a', b', c')) :
    a = a' ∧ b = b' ∧ c = c' := by
  have := Result.ok_injective h
  simpa using this

section
unseal Result

theorem ok_admissible {α : Type} (v : α) (P : Prop) :
    Lean.Order.admissible (fun c : Result α => c = ok v → P) := by
  intro chain isChain proved returns
  exact proved _ (Data.Coinductive.ITree.csup_ret_mem (c := chain) (value := v) isChain returns) rfl

end

/-- Inverts every bind, `match` and `if` of an `ok` hypothesis, after
unfolding the moves that are a single `ok`. -/
syntax "invert " ident : tactic
macro_rules
  | `(tactic| invert $h:ident) => `(tactic| repeat' (first
      | (simp only [http1.decoder.Decoder.stop, http1.decoder.Decoder.give_up,
          http1.decoder.Decoder.finish, lift, Std.bind_ok, Std.bind_assoc, uncurry_eq] at $h:ident)
      | (rw [bind_eq_ok] at $h:ident; obtain ⟨_, _, $h:ident⟩ := $h)
      | (split at $h:ident)))

/-! ## Predicates -/

variable {HEAD LINES : Usize}

/-- What a head of body framing `k` promises: a body of no octets stops the
message; a body of `n > 0` octets of known length is read next, with no
stop. -/
def KindOk (k : http1.head.BodyKind) (st : http1.decoder.Step)
    (d : http1.decoder.Decoder HEAD LINES) : Prop :=
  ((k = .None ∨ k = .Length 0#u64 ∨ k = .Tunnel ∨ k = .Switched) → st.stop ≠ none) ∧
  (∀ n : U64, k = .Length n → n.val ≠ 0 → d.state = .Length n ∧ st.stop = none)

/-- What a step that reported a head event promises. -/
def HeadOk (st : http1.decoder.Step) (d : http1.decoder.Decoder HEAD LINES) : Prop :=
  (st.event = some .RequestHead → KindOk d.request.kind st d) ∧
  (st.event = some .ResponseHead → KindOk d.response.kind st d) ∧
  (∀ e, st.event = some (.RejectedHead e) → st.stop ≠ none) ∧
  (∀ e, st.event = some (.RejectedResponse e) → st.stop ≠ none)

/-- The events of the head. -/
def HeadShape (ev : Option http1.decoder.Event) : Prop :=
  ev = none ∨ ev = some .RequestHead ∨ (∃ e, ev = some (.RejectedHead e)) ∨
    ev = some .ResponseHead ∨ ∃ e, ev = some (.RejectedResponse e)

/-- The events of a body. -/
def BodyEvent (ev : Option http1.decoder.Event) : Prop :=
  ev = none ∨ (∃ s, ev = some (.Content s)) ∨ ev = some .EndBody ∨
    ∃ e, ev = some (.BrokenBody e)

theorem headOk_of_body {st : http1.decoder.Step} {d : http1.decoder.Decoder HEAD LINES}
    (h : BodyEvent st.event) : HeadOk st d := by
  rcases h with h | ⟨s, h⟩ | h | ⟨e, h⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all

/-- A move of a body: if another move follows, no event and no stop are
out; the event is a body's. -/
def BodyMove (g : Bool) (o : http1.decoder.Step) : Prop :=
  (g = true → o.event = none ∧ o.stop = none) ∧ BodyEvent o.event

/-! ## Scalars -/

theorem usize_u64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  simp only [UScalarTy.numBits]
  cases System.Platform.numBits_eq <;> simp_all

theorem u64_usize_val (x : U64) (h : x.val ≤ Usize.max) :
    (UScalar.cast .Usize x).val = x.val := by
  have hc := UScalar.cast_inBounds_spec .Usize x (by rw [UScalar.max_USize_eq]; exact h)
  simpa [lift] using hc

theorem u64_wsub_val (a b : U64) (h : b.val ≤ a.val) :
    (core.num.U64.wrapping_sub a b).val = a.val - b.val := by
  rw [core.num.U64.wrapping_sub_val_eq]
  generalize hS : UScalar.size UScalarTy.U64 = S
  have ha : a.val < S := by rw [← hS]; exact a.hSize
  have : a.val + (S - b.val) = (a.val - b.val) + S := by omega
  rw [this, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem usize_wsub_zero (a : Usize) : core.num.Usize.wrapping_sub a 0#usize = a := by
  apply UScalar.eq_of_val_eq
  rw [core.num.Usize.wrapping_sub_val_eq]
  have ha : a.val < UScalar.size UScalarTy.Usize := a.hSize
  have h0 : (0#usize : Usize).val = 0 := by simp
  rw [h0, Nat.sub_zero, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt ha

theorem usize_wadd_zero (a : Usize) : core.num.Usize.wrapping_add 0#usize a = a := by
  apply UScalar.eq_of_val_eq
  rw [core.num.Usize.wrapping_add_val_eq]
  have ha : a.val < UScalar.size UScalarTy.Usize := a.hSize
  have h0 : (0#usize : Usize).val = 0 := by simp
  rw [h0, Nat.zero_add]
  exact Nat.mod_eq_of_lt ha

/-! ## `content` from the start of a step -/

/-- The first content of a step: `count = min seg.length left` octets from
the start of the segment, one event when there are any. -/
theorem content_start (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8) (left : U64)
    {left' : U64} {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (h : http1.decoder.Decoder.content d seg
      { consumed := 0#usize, event := none, stop := none } left = ok (left', d1, o1)) :
    d1 = d ∧ o1.stop = none ∧ o1.consumed.val = min seg.length left.val ∧
      left'.val = left.val - min seg.length left.val ∧
      o1.event = (if min seg.length left.val = 0 then none
        else some (.Content { start := 0#usize, «end» := o1.consumed })) := by
  have hmax : seg.length ≤ Usize.max := seg.property
  have hlen : (Slice.len seg).val = seg.length := Slice.len_val seg
  unfold http1.decoder.Decoder.content at h
  simp only [lift, Std.bind_ok, usize_wsub_zero] at h
  -- the count taken, as a `usize`
  obtain ⟨count, hcount, h⟩ := bind_eq_ok.mp h
  have hcv : count.val = min seg.length left.val := by
    split at hcount
    · rename_i hlt
      have hv : (UScalar.cast .U64 (Slice.len seg) : U64).val < left.val := hlt
      rw [usize_u64_val, hlen] at hv
      rw [← Result.ok_injective hcount, hlen]
      omega
    · rename_i hlt
      have hv : ¬ (UScalar.cast .U64 (Slice.len seg) : U64).val < left.val := hlt
      rw [usize_u64_val, hlen] at hv
      rw [← Result.ok_injective hcount, u64_usize_val _ (by omega)]
      omega
  have hle : count.val ≤ left.val := by rw [hcv]; exact Nat.min_le_right _ _
  split at h
  · rename_i hz
    obtain ⟨h1, h2, h3⟩ := ok_triple h
    subst h1 h2 h3
    have h0 : min seg.length left.val = 0 := by rw [← hcv, hz]; simp
    simp [h0]
  · rename_i hz
    obtain ⟨h1, h2, h3⟩ := ok_triple h
    subst h1 h2 h3
    have h0 : min seg.length left.val ≠ 0 := by
      intro e; apply hz; apply UScalar.eq_of_val_eq; rw [hcv, e]; simp
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · show (core.num.Usize.wrapping_add 0#usize count).val = _
      rw [usize_wadd_zero, hcv]
    · rw [u64_wsub_val _ _ (by rw [usize_u64_val]; exact hle), usize_u64_val, hcv]
    · simp only [h0, ↓reduceIte, usize_wadd_zero]

/-! ## 1. `step` in a body of a known length -/

theorem step_length (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8) (l : U64)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (hs : d.state = .Length l)
    (h : http1.decoder.Decoder.step d seg = ok (st, d')) :
    st.consumed.val = min seg.length l.val ∧
      st.stop = none ∧
      st.event = (if min seg.length l.val = 0 then none
        else some (.Content { start := 0#usize, «end» := st.consumed })) ∧
      ∃ l' : U64, l'.val = l.val - min seg.length l.val ∧
        d' = { d with state := if min seg.length l.val = l.val then .Finish else .Length l' } := by
  unfold http1.decoder.Decoder.step at h
  rw [http1.decoder.Decoder.step_loop.eq_1] at h
  simp only [↓reduceIte] at h
  rw [bind_eq_ok] at h
  obtain ⟨⟨g, d1, o1⟩, ha, h1⟩ := h
  simp only [uncurry_apply_pair] at h1
  simp only [http1.decoder.Decoder.advance, hs] at ha
  rw [bind_eq_ok] at ha
  obtain ⟨⟨rest, d2, o2⟩, hc, hb⟩ := ha
  simp only [uncurry_apply_pair] at hb
  obtain ⟨hd2, hstop, hcons, hrest, hev⟩ := content_start d seg l hc
  have hle : min seg.length l.val ≤ l.val := Nat.min_le_right _ _
  have hfin : (rest = 0#u64) ↔ min seg.length l.val = l.val := by
    constructor
    · intro e; have := congrArg UScalar.val e; simp at this; omega
    · intro e; apply UScalar.eq_of_val_eq; simp; omega
  rw [hd2] at hb
  rw [http1.decoder.Decoder.step_loop.eq_1] at h1
  split at hb
  · rename_i hz
    simp only [Result.ok.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl, rfl⟩ := hb
    simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    refine ⟨hcons, hstop, hev, rest, hrest, ?_⟩
    simp [hfin.mp hz]
  · rename_i hz
    simp only [Result.ok.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl, rfl⟩ := hb
    simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    refine ⟨hcons, hstop, hev, rest, hrest, ?_⟩
    have : ¬ min seg.length l.val = l.val := fun e => hz (hfin.mpr e)
    simp [this]

/-! ## 2. `step` at the end of a body -/

theorem step_finish (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (hs : d.state = .Finish)
    (h : http1.decoder.Decoder.step d seg = ok (st, d')) :
    st.event = some .EndBody ∧ st.stop = some d.after ∧ d'.state = .Stopped d.after ∧
      d'.request = d.request ∧ d'.response = d.response := by
  unfold http1.decoder.Decoder.step at h
  rw [http1.decoder.Decoder.step_loop.eq_1] at h
  simp only [↓reduceIte] at h
  rw [bind_eq_ok] at h
  obtain ⟨⟨g, d1, o1⟩, ha, h1⟩ := h
  simp only [uncurry_apply_pair] at h1
  simp only [http1.decoder.Decoder.advance, hs, http1.decoder.Decoder.finish,
    http1.decoder.Decoder.stop, Std.bind_ok, uncurry_apply_pair, Result.ok.injEq,
    Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl, rfl⟩ := ha
  rw [http1.decoder.Decoder.step_loop.eq_1] at h1
  simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. `end` inside a body -/

theorem end_length (d : http1.decoder.Decoder HEAD LINES) (l : U64)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (hs : d.state = .Length l)
    (h : http1.decoder.Decoder.end d = ok (st, d')) :
    st.event = none ∧ st.stop = some .Close ∧ d'.state = .Stopped .Close := by
  simp only [http1.decoder.Decoder.end, hs, Std.bind_ok, uncurry_apply_pair,
    core.option.Option.is_none, Option.isNone_none, ↓reduceIte, Result.ok.injEq,
    Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

theorem end_finish (d : http1.decoder.Decoder HEAD LINES)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (hs : d.state = .Finish)
    (h : http1.decoder.Decoder.end d = ok (st, d')) :
    st.event = some .EndBody := by
  simp only [http1.decoder.Decoder.end, hs, http1.decoder.Decoder.finish,
    http1.decoder.Decoder.stop, Std.bind_ok, uncurry_apply_pair, core.option.Option.is_none,
    Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-! ## 5. Starting a message -/

theorem request_state (d d' : http1.decoder.Decoder HEAD LINES)
    (h : http1.decoder.Decoder.impl.request d = ok d') : d'.state = .Head := by
  unfold http1.decoder.Decoder.impl.request http1.decoder.Decoder.begin at h
  obtain ⟨s, _, h⟩ := bind_eq_ok.mp h
  rw [← Result.ok_injective h]

theorem response_state (d d' : http1.decoder.Decoder HEAD LINES) (a : http1.head.Asked)
    (h : http1.decoder.Decoder.impl.response d a = ok d') : d'.state = .Head := by
  unfold http1.decoder.Decoder.impl.response http1.decoder.Decoder.begin at h
  obtain ⟨s, _, h⟩ := bind_eq_ok.mp h
  rw [← Result.ok_injective h]

/-! ## 4. Where head events come from -/

/-- `scan` leaves the decoder's state as it was. -/
theorem scan_state (d : http1.decoder.Decoder HEAD LINES) (rest : Slice U8)
    (b : http1.lines.Bounds) {x : http1.lines.Found × Usize}
    {d1 : http1.decoder.Decoder HEAD LINES}
    (h : http1.decoder.Decoder.scan d rest b = ok (x, d1)) : d1.state = d.state := by
  unfold http1.decoder.Decoder.scan at h
  invert h
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    rfl

/-- `enter`: the head's facts for the state its body starts in. -/
theorem enter_ok (d : http1.decoder.Decoder HEAD LINES) (kind : http1.head.BodyKind)
    (out : http1.decoder.Step) {d1 : http1.decoder.Decoder HEAD LINES}
    {o1 : http1.decoder.Step} (hstop : out.stop = none)
    (h : http1.decoder.Decoder.enter d kind out = ok (d1, o1)) :
    d1.request = d.request ∧ d1.response = d.response ∧ o1.event = out.event ∧
      KindOk kind o1 d1 := by
  cases kind <;>
    simp only [http1.decoder.Decoder.enter, http1.decoder.Decoder.chunk_line, Std.bind_assoc,
      Std.bind_ok] at h
  case Length n =>
    split at h
    · simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, rfl, rfl, fun _ => by simp, fun m hm hm0 => ?_⟩
      cases hm
      exact absurd rfl hm0
    · rename_i hn
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, rfl, rfl, fun hk => ?_, fun m hm _ => ?_⟩
      · simp only [reduceCtorEq, false_or, or_false, http1.head.BodyKind.Length.injEq] at hk
        exact absurd hk hn
      · cases hm
        exact ⟨rfl, hstop⟩
  case Chunked =>
    rw [bind_eq_ok] at h
    obtain ⟨cl, _, h1⟩ := h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨rfl, rfl, rfl, fun hk => by simp at hk, fun n hn => by simp at hn⟩
  case UntilClose =>
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, fun hk => by simp at hk, fun n hn => by simp at hn⟩
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, fun _ => by simp, fun n hn => by simp at hn⟩

/-- What a head's outcome, request or response, gives. -/
def DoneOk (o1 : http1.decoder.Step) (d1 : http1.decoder.Decoder HEAD LINES) : Prop :=
  HeadOk o1 d1 ∧ HeadShape o1.event ∧ (o1.event = none → o1.stop ≠ none)

/-- A head refused: the event, and a stop. -/
theorem done_stop (o1 : http1.decoder.Step) (d1 : http1.decoder.Decoder HEAD LINES)
    (hs : o1.stop ≠ none)
    (he : (∃ e, o1.event = some (.RejectedHead e)) ∨ (∃ e, o1.event = some (.RejectedResponse e)) ∨
      o1.event = none) : DoneOk o1 d1 := by
  refine ⟨⟨fun e => ?_, fun e => ?_, fun _ _ => hs, fun _ _ => hs⟩, ?_, fun _ => hs⟩
  · rcases he with ⟨_, he⟩ | ⟨_, he⟩ | he <;> simp [he] at e
  · rcases he with ⟨_, he⟩ | ⟨_, he⟩ | he <;> simp [he] at e
  · rcases he with he | he | he
    · exact Or.inr (Or.inr (Or.inl he))
    · exact Or.inr (Or.inr (Or.inr (Or.inr he)))
    · exact Or.inl he

/-- A head read: `enter` with the head's body framing. -/
theorem done_request (d : http1.decoder.Decoder HEAD LINES) (out : http1.decoder.Step)
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step} (hstop : out.stop = none)
    (h : http1.decoder.Decoder.enter d d.request.kind
      { out with event := some .RequestHead } = ok (d1, o1)) : DoneOk o1 d1 := by
  obtain ⟨hreq, _, hev1, hk⟩ := enter_ok _ _ { out with event := some .RequestHead } hstop h
  simp only at hev1
  refine ⟨⟨fun _ => by rw [hreq]; exact hk, fun e => by simp [hev1] at e,
    fun e he => by simp [hev1] at he, fun e he => by simp [hev1] at he⟩,
    Or.inr (Or.inl hev1), fun e => by simp [hev1] at e⟩

theorem done_response (d : http1.decoder.Decoder HEAD LINES) (out : http1.decoder.Step)
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step} (hstop : out.stop = none)
    (h : http1.decoder.Decoder.enter d d.response.kind
      { out with event := some .ResponseHead } = ok (d1, o1)) : DoneOk o1 d1 := by
  obtain ⟨_, hresp, hev1, hk⟩ := enter_ok _ _ { out with event := some .ResponseHead } hstop h
  simp only at hev1
  refine ⟨⟨fun e => by simp [hev1] at e, fun _ => by rw [hresp]; exact hk,
    fun e he => by simp [hev1] at he, fun e he => by simp [hev1] at he⟩,
    Or.inr (Or.inr (Or.inr (Or.inl hev1))), fun e => by simp [hev1] at e⟩

theorem request_done_ok (d : http1.decoder.Decoder HEAD LINES) (rest : Slice U8)
    (found : http1.lines.Found) (out : http1.decoder.Step)
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (hev : out.event = none) (hstop : out.stop = none)
    (h : http1.decoder.Decoder.request_done d rest found out = ok (d1, o1)) :
    DoneOk o1 d1 := by
  unfold http1.decoder.Decoder.request_done at h
  invert h
  all_goals first
    | exact done_request _ _ hstop h
    | (simp only [Result.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       exact done_stop _ _ (by simp) (by simp [hev]))

theorem response_done_ok (d : http1.decoder.Decoder HEAD LINES) (rest : Slice U8)
    (found : http1.lines.Found) (out : http1.decoder.Step)
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (hstop : out.stop = none)
    (h : http1.decoder.Decoder.response_done d rest found out = ok (d1, o1)) :
    DoneOk o1 d1 := by
  unfold http1.decoder.Decoder.response_done at h
  invert h
  all_goals first
    | exact done_response _ _ hstop h
    | (simp only [Result.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       exact done_stop _ _ (by simp) (by simp))

/-- `head`: always the last move of a step; its outcome is a head's. -/
theorem head_ok (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) {g : Bool} {d1 : http1.decoder.Decoder HEAD LINES}
    {o1 : http1.decoder.Step} (hev : out.event = none) (hstop : out.stop = none)
    (h : http1.decoder.Decoder.head d seg out = ok (g, d1, o1)) :
    g = false ∧ HeadOk o1 d1 ∧ HeadShape o1.event ∧
      (o1.event = none → o1.stop = none → d1.state = d.state) := by
  unfold http1.decoder.Decoder.head at h
  rw [bind_eq_ok] at h
  obtain ⟨rest, _, h1⟩ := h
  rw [bind_eq_ok] at h1
  obtain ⟨b, _, h2⟩ := h1
  split at h2
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    exact ⟨rfl, headOk_of_body (Or.inl hev), Or.inl hev, fun _ _ => rfl⟩
  · rw [bind_eq_ok] at h2
    obtain ⟨⟨⟨found, taken⟩, d2⟩, hscan, h3⟩ := h2
    have hs2 := scan_state _ _ _ hscan
    simp only [uncurry_apply_pair] at h3
    rw [bind_eq_ok] at h3
    obtain ⟨d3, hd3, h4⟩ := h3
    have hs3 : d3.state = d.state := by
      split at hd3 <;> (simp only [Result.ok.injEq] at hd3; rw [← hd3]; exact hs2)
    simp only [lift, Std.bind_ok] at h4
    rw [bind_eq_ok] at h4
    obtain ⟨b1, _, h5⟩ := h4
    split at h5
    · simp only [Result.ok.injEq, Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl, rfl⟩ := h5
      exact ⟨rfl, headOk_of_body (Or.inl hev), Or.inl hev, fun _ _ => hs3⟩
    · split at h5
      · rw [bind_eq_ok] at h5
        obtain ⟨⟨d4, o4⟩, hdone, h6⟩ := h5
        simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h6
        obtain ⟨rfl, rfl, rfl⟩ := h6
        obtain ⟨k1, k2, k3⟩ := request_done_ok _ _ _ _ (by simpa using hev) (by simpa using hstop) hdone
        exact ⟨rfl, k1, k2, fun e s => absurd s (k3 e)⟩
      · rw [bind_eq_ok] at h5
        obtain ⟨⟨d4, o4⟩, hdone, h6⟩ := h5
        simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h6
        obtain ⟨rfl, rfl, rfl⟩ := h6
        obtain ⟨k1, k2, k3⟩ := response_done_ok _ _ _ _ (by simpa using hstop) hdone
        exact ⟨rfl, k1, k2, fun e s => absurd s (k3 e)⟩

/-- Closes a body move's leaf. -/
syntax "body_leaf " ident : tactic
macro_rules
  | `(tactic| body_leaf $h:ident) => `(tactic| (
      simp only [Result.ok.injEq, Prod.mk.injEq] at $h:ident
      obtain ⟨_, _, _⟩ := $h
      subst_vars
      simp [BodyMove, BodyEvent, *]))

/-- `content` changes the step only by a content event. -/
theorem content_move (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) (left : U64) {left' : U64}
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (hev : out.event = none)
    (h : http1.decoder.Decoder.content d seg out left = ok (left', d1, o1)) :
    BodyMove false o1 := by
  unfold http1.decoder.Decoder.content at h
  invert h
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    simp [BodyMove, BodyEvent, hev]

theorem chunk_size_move (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) {g : Bool} {d1 : http1.decoder.Decoder HEAD LINES}
    {o1 : http1.decoder.Step} (hev : out.event = none) (hstop : out.stop = none)
    (h : http1.decoder.Decoder.chunk_size d seg out = ok (g, d1, o1)) :
    BodyMove g o1 := by
  unfold http1.decoder.Decoder.chunk_size at h
  invert h
  all_goals body_leaf h

theorem chunk_end_move (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) (after_cr : Bool) {g : Bool}
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (hev : out.event = none) (hstop : out.stop = none)
    (h : http1.decoder.Decoder.chunk_end d seg out after_cr = ok (g, d1, o1)) :
    BodyMove g o1 := by
  unfold http1.decoder.Decoder.chunk_end http1.decoder.Decoder.chunk_line at h
  invert h
  all_goals body_leaf h

theorem trailers_move (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) {g : Bool} {d1 : http1.decoder.Decoder HEAD LINES}
    {o1 : http1.decoder.Step} (hev : out.event = none) (hstop : out.stop = none)
    (h : http1.decoder.Decoder.trailers d seg out = ok (g, d1, o1)) :
    BodyMove g o1 := by
  unfold http1.decoder.Decoder.trailers at h
  invert h
  all_goals body_leaf h

/-- One move of a step: if another follows, no event and no stop are out;
if it is the last, its head facts hold. -/
theorem advance_ok (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) {g : Bool} {d1 : http1.decoder.Decoder HEAD LINES}
    {o1 : http1.decoder.Step} (hev : out.event = none) (hstop : out.stop = none)
    (h : http1.decoder.Decoder.advance d seg out = ok (g, d1, o1)) :
    (g = true → o1.event = none ∧ o1.stop = none) ∧ (g = false → HeadOk o1 d1) := by
  have body : BodyMove g o1 → (g = true → o1.event = none ∧ o1.stop = none) ∧
      (g = false → HeadOk o1 d1) := fun hm => ⟨hm.1, fun _ => headOk_of_body hm.2⟩
  unfold http1.decoder.Decoder.advance at h
  split at h
  · obtain ⟨rfl, k2, _⟩ := head_ok _ _ _ hev hstop h
    exact ⟨fun e => by simp at e, fun _ => k2⟩
  · rw [bind_eq_ok] at h
    obtain ⟨⟨rest, d2, o2⟩, hc, h1⟩ := h
    have hm := content_move _ _ _ _ hev hc
    simp only [uncurry_apply_pair] at h1
    split at h1 <;>
      (simp only [Result.ok.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl, rfl⟩ := h1; exact body hm)
  · exact body (chunk_size_move _ _ _ hev hstop h)
  · rw [bind_eq_ok] at h
    obtain ⟨⟨rest, d2, o2⟩, hc, h1⟩ := h
    have hm := content_move _ _ _ _ hev hc
    simp only [uncurry_apply_pair] at h1
    split at h1 <;>
      (simp only [Result.ok.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl, rfl⟩ := h1; exact body hm)
  · exact body (chunk_end_move _ _ _ _ hev hstop h)
  · exact body (trailers_move _ _ _ hev hstop h)
  · rw [bind_eq_ok] at h
    obtain ⟨⟨rest, d2, o2⟩, hc, h1⟩ := h
    have hm := content_move _ _ _ _ hev hc
    simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    exact body hm
  · simp only [http1.decoder.Decoder.finish, http1.decoder.Decoder.stop, Std.bind_ok,
      uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact body (by simp [BodyMove, BodyEvent])
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact body (by simp [BodyMove, BodyEvent, hev])

/-- The motive of the step's loop. -/
def LoopOk
    (loop : http1.decoder.Decoder HEAD LINES → http1.decoder.Step → Bool →
      Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) : Prop :=
  ∀ (d : http1.decoder.Decoder HEAD LINES) (out : http1.decoder.Step) (going : Bool)
    (st : http1.decoder.Step) (d' : http1.decoder.Decoder HEAD LINES),
    loop d out going = ok (st, d') →
    ((going = true → out.event = none ∧ out.stop = none) ∧
      (going = false → HeadOk out d)) →
    HeadOk st d'

/-- The step's loop keeps the head facts: by fixpoint induction. -/
theorem step_loop_ok (seg : Slice U8) :
    LoopOk (HEAD := HEAD) (LINES := LINES)
      (fun d out going => http1.decoder.Decoder.step_loop d seg out going) := by
  refine http1.decoder.Decoder.step_loop.fixpoint_induct seg (motive := LoopOk) ?_ ?_
  · unfold LoopOk
    repeat' (apply Lean.Order.admissible_pi; intro)
    rename_i d out going st d'
    apply Lean.Order.admissible_apply (x := d)
      (P := fun _ (loop : http1.decoder.Step → Bool →
        Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) =>
        loop out going = ok (st, d') →
        ((going = true → out.event = none ∧ out.stop = none) ∧
          (going = false → HeadOk out d)) → HeadOk st d')
    apply Lean.Order.admissible_apply (x := out)
      (P := fun _ (loop : Bool →
        Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) =>
        loop going = ok (st, d') →
        ((going = true → out.event = none ∧ out.stop = none) ∧
          (going = false → HeadOk out d)) → HeadOk st d')
    apply Lean.Order.admissible_apply (x := going)
      (P := fun _ (call : Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) =>
        call = ok (st, d') →
        ((going = true → out.event = none ∧ out.stop = none) ∧
          (going = false → HeadOk out d)) → HeadOk st d')
    apply ok_admissible
  · intro loop ih d out going st d' h pre
    beta_reduce at h
    split at h
    · rename_i hg
      obtain ⟨hev, hstop⟩ := pre.1 hg
      rw [bind_eq_ok] at h
      obtain ⟨⟨g, d1, o1⟩, ha, h1⟩ := h
      simp only [uncurry_apply_pair] at h1
      exact ih d1 o1 g st d' h1 (advance_ok _ _ _ hev hstop ha)
    · rename_i hg
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact pre.2 (by simpa using hg)

theorem step_head_ok (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (h : http1.decoder.Decoder.step d seg = ok (st, d')) : HeadOk st d' :=
  step_loop_ok seg d _ true st d' h ⟨fun _ => ⟨rfl, rfl⟩, fun e => by simp at e⟩

/-- Every head event of a step: a request head that frames no octets stops
the message, and one with a Content-Length `n > 0` leaves the decoder in
`Length n` with no stop (a); likewise for a response head (b); a rejected
head stops the message (c); from `Head`, a step reports only head events or
none, and with no event and no stop it stays in `Head` (d). -/
theorem step_head_event (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (h : http1.decoder.Decoder.step d seg = ok (st, d')) :
    (st.event = some .RequestHead →
      ((d'.request.kind = .None ∨ d'.request.kind = .Length 0#u64 ∨
          d'.request.kind = .Tunnel ∨ d'.request.kind = .Switched) → st.stop ≠ none) ∧
      (∀ n : U64, d'.request.kind = .Length n → n.val ≠ 0 →
          d'.state = .Length n ∧ st.stop = none)) ∧
    (st.event = some .ResponseHead →
      ((d'.response.kind = .None ∨ d'.response.kind = .Length 0#u64 ∨
          d'.response.kind = .Tunnel ∨ d'.response.kind = .Switched) → st.stop ≠ none) ∧
      (∀ n : U64, d'.response.kind = .Length n → n.val ≠ 0 →
          d'.state = .Length n ∧ st.stop = none)) ∧
    (∀ e, st.event = some (.RejectedHead e) → st.stop ≠ none) ∧
    (∀ e, st.event = some (.RejectedResponse e) → st.stop ≠ none) ∧
    (d.state = .Head →
      (st.event = none ∨ st.event = some .RequestHead ∨
        (∃ e, st.event = some (.RejectedHead e)) ∨ st.event = some .ResponseHead ∨
        ∃ e, st.event = some (.RejectedResponse e)) ∧
      (st.event = none → st.stop = none → d'.state = .Head)) := by
  obtain ⟨k1, k2, k3, k4⟩ := step_head_ok d seg h
  refine ⟨k1, k2, k3, k4, fun hs => ?_⟩
  unfold http1.decoder.Decoder.step at h
  rw [http1.decoder.Decoder.step_loop.eq_1] at h
  simp only [↓reduceIte] at h
  rw [bind_eq_ok] at h
  obtain ⟨⟨g, d1, o1⟩, ha, h1⟩ := h
  simp only [uncurry_apply_pair] at h1
  simp only [http1.decoder.Decoder.advance, hs] at ha
  obtain ⟨rfl, _, hshape, hstay⟩ := head_ok _ _ _ rfl rfl ha
  rw [http1.decoder.Decoder.step_loop.eq_1] at h1
  simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact ⟨hshape, fun e s => (hstay e s).trans hs⟩

/-! ## 6. Interim responses

RFC 9112 6.3: a 1xx response has no content. `bodiless` frames every 1xx
status as no octets (`Switched` for 101, `None` otherwise), and
`response_head` takes that framing before any length field. -/

theorem bodiless_some (a : http1.head.Asked) (s : U16) {k : http1.head.BodyKind}
    (h : http1.head.bodiless a s = ok (some k)) :
    k = .None ∨ k = .Switched ∨ k = .Tunnel := by
  unfold http1.head.bodiless at h
  cases a <;> simp only [Std.bind_ok] at h <;> split at h <;>
    (repeat' split at h) <;> simp_all

theorem bodiless_interim (a : http1.head.Asked) (s : U16) (h1 : 100 ≤ s.val) (h2 : s.val ≤ 199) :
    http1.head.bodiless a s ≠ ok none := by
  intro h
  unfold http1.head.bodiless at h
  cases a <;> simp only [Std.bind_ok] at h <;> split at h <;>
    (repeat' split at h) <;> simp_all


theorem response_head_interim (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (count : Usize) (asked : http1.head.Asked)
    (read : http1.head.ResponseHead) {u : Unit} {rows' : Slice http1.lines.Row}
    {rh : http1.head.ResponseHead}
    (h : http1.head.response_head bytes lines rows count asked read =
      ok (core.result.Result.Ok u, rows', rh))
    (h1 : 100 ≤ rh.status.val) (h2 : rh.status.val ≤ 199) :
    rh.kind = .None ∨ rh.kind = .Switched ∨ rh.kind = .Tunnel := by
  unfold http1.head.response_head at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨first, _, h⟩ := bind_eq_ok.mp h
  obtain ⟨o, _, h⟩ := bind_eq_ok.mp h
  rcases o with _ | line
  · simp at h
  obtain ⟨⟨sec, rows1⟩, _, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair] at h
  split at h
  · simp at h
  repeat' (first
    | (rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h)
    | (split at h))
  all_goals first
    | (simp at h; done)
    | (simp only [Result.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨_, _, rfl⟩ := h
       first
         | exact absurd ‹http1.head.bodiless _ _ = ok none› (bodiless_interim _ _ h1 h2)
         | exact bodiless_some _ _ ‹_›)

theorem response_head_interim' (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (count : Usize) (asked : http1.head.Asked)
    (read : http1.head.ResponseHead) {u : Unit}
    {r : core.result.Result Unit (Option http1.head.FramingError) × Slice http1.lines.Row ×
      http1.head.ResponseHead}
    (h : http1.head.response_head bytes lines rows count asked read = ok r)
    (hr : r.1 = core.result.Result.Ok u)
    (h1 : 100 ≤ r.2.2.status.val) (h2 : r.2.2.status.val ≤ 199) :
    r.2.2.kind = .None ∨ r.2.2.kind = .Switched ∨ r.2.2.kind = .Tunnel := by
  obtain ⟨a, b, c⟩ := r
  simp only at hr h1 h2 ⊢
  subst hr
  exact response_head_interim _ _ _ _ _ _ h h1 h2

/-- What a step that reported a response head promises for a 1xx status:
the head's body framing is no octets. -/
def Interim (st : http1.decoder.Step) (d : http1.decoder.Decoder HEAD LINES) : Prop :=
  st.event = some .ResponseHead → 100 ≤ d.response.status.val → d.response.status.val ≤ 199 →
    d.response.kind = .None ∨ d.response.kind = .Switched ∨ d.response.kind = .Tunnel

theorem response_done_interim (d : http1.decoder.Decoder HEAD LINES) (rest : Slice U8)
    (found : http1.lines.Found) (out : http1.decoder.Step)
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (hstop : out.stop = none)
    (h : http1.decoder.Decoder.response_done d rest found out = ok (d1, o1)) :
    Interim o1 d1 := by
  unfold http1.decoder.Decoder.response_done at h
  invert h
  all_goals first
    | (obtain ⟨_, hresp, hev, _⟩ := enter_ok _ _ _ (by simpa using hstop) h
       intro _
       simp only at hresp
       rw [hresp]
       exact response_head_interim' _ _ _ _ _ _ ‹_› ‹_›)
    | (simp only [Result.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       intro e
       simp at e)

theorem interim_of_body {st : http1.decoder.Step} {d : http1.decoder.Decoder HEAD LINES}
    (h : BodyEvent st.event) : Interim st d := by
  intro e
  rcases h with h | ⟨s, h⟩ | h | ⟨_, h⟩ <;> simp [h] at e

theorem request_done_interim (d : http1.decoder.Decoder HEAD LINES) (rest : Slice U8)
    (found : http1.lines.Found) (out : http1.decoder.Step)
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (hev : out.event = none) (hstop : out.stop = none)
    (h : http1.decoder.Decoder.request_done d rest found out = ok (d1, o1)) :
    Interim o1 d1 := by
  unfold http1.decoder.Decoder.request_done at h
  invert h
  all_goals first
    | (obtain ⟨_, _, hev, _⟩ := enter_ok _ _ _ (by simpa using hstop) h
       intro e
       simp [hev] at e)
    | (simp only [Result.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       intro e
       simp [hev] at e)

theorem head_interim (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) {g : Bool} {d1 : http1.decoder.Decoder HEAD LINES}
    {o1 : http1.decoder.Step} (hev : out.event = none) (hstop : out.stop = none)
    (h : http1.decoder.Decoder.head d seg out = ok (g, d1, o1)) : Interim o1 d1 := by
  unfold http1.decoder.Decoder.head at h
  rw [bind_eq_ok] at h
  obtain ⟨rest, _, h1⟩ := h
  rw [bind_eq_ok] at h1
  obtain ⟨b, _, h2⟩ := h1
  split at h2
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    exact interim_of_body (Or.inl hev)
  · rw [bind_eq_ok] at h2
    obtain ⟨⟨⟨found, taken⟩, d2⟩, _, h3⟩ := h2
    simp only [uncurry_apply_pair] at h3
    rw [bind_eq_ok] at h3
    obtain ⟨d3, _, h4⟩ := h3
    simp only [lift, Std.bind_ok] at h4
    rw [bind_eq_ok] at h4
    obtain ⟨b1, _, h5⟩ := h4
    split at h5
    · simp only [Result.ok.injEq, Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl, rfl⟩ := h5
      exact interim_of_body (Or.inl hev)
    · split at h5
      · rw [bind_eq_ok] at h5
        obtain ⟨⟨d4, o4⟩, hdone, h6⟩ := h5
        simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h6
        obtain ⟨rfl, rfl, rfl⟩ := h6
        exact request_done_interim _ _ _ _ (by simpa using hev) (by simpa using hstop) hdone
      · rw [bind_eq_ok] at h5
        obtain ⟨⟨d4, o4⟩, hdone, h6⟩ := h5
        simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h6
        obtain ⟨rfl, rfl, rfl⟩ := h6
        exact response_done_interim _ _ _ _ (by simpa using hstop) hdone

theorem advance_interim (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) {g : Bool} {d1 : http1.decoder.Decoder HEAD LINES}
    {o1 : http1.decoder.Step} (hev : out.event = none) (hstop : out.stop = none)
    (h : http1.decoder.Decoder.advance d seg out = ok (g, d1, o1)) : Interim o1 d1 := by
  have body : BodyMove g o1 → Interim o1 d1 := fun hm => interim_of_body hm.2
  unfold http1.decoder.Decoder.advance at h
  split at h
  · exact head_interim _ _ _ hev hstop h
  · rw [bind_eq_ok] at h
    obtain ⟨⟨rest, d2, o2⟩, hc, h1⟩ := h
    have hm := content_move _ _ _ _ hev hc
    simp only [uncurry_apply_pair] at h1
    split at h1 <;>
      (simp only [Result.ok.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl, rfl⟩ := h1; exact body hm)
  · exact body (chunk_size_move _ _ _ hev hstop h)
  · rw [bind_eq_ok] at h
    obtain ⟨⟨rest, d2, o2⟩, hc, h1⟩ := h
    have hm := content_move _ _ _ _ hev hc
    simp only [uncurry_apply_pair] at h1
    split at h1 <;>
      (simp only [Result.ok.injEq, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl, rfl⟩ := h1; exact body hm)
  · exact body (chunk_end_move _ _ _ _ hev hstop h)
  · exact body (trailers_move _ _ _ hev hstop h)
  · rw [bind_eq_ok] at h
    obtain ⟨⟨rest, d2, o2⟩, hc, h1⟩ := h
    have hm := content_move _ _ _ _ hev hc
    simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    exact body hm
  · simp only [http1.decoder.Decoder.finish, http1.decoder.Decoder.stop, Std.bind_ok,
      uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact body (by simp [BodyMove, BodyEvent])
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact body (by simp [BodyMove, BodyEvent, hev])

/-- The motive of the step's loop for interim responses. -/
def LoopInterim
    (loop : http1.decoder.Decoder HEAD LINES → http1.decoder.Step → Bool →
      Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) : Prop :=
  ∀ (d : http1.decoder.Decoder HEAD LINES) (out : http1.decoder.Step) (going : Bool)
    (st : http1.decoder.Step) (d' : http1.decoder.Decoder HEAD LINES),
    loop d out going = ok (st, d') →
    (going = true → out.event = none ∧ out.stop = none) → Interim out d → Interim st d'

theorem step_loop_interim (seg : Slice U8) :
    LoopInterim (HEAD := HEAD) (LINES := LINES)
      (fun d out going => http1.decoder.Decoder.step_loop d seg out going) := by
  refine http1.decoder.Decoder.step_loop.fixpoint_induct seg (motive := LoopInterim) ?_ ?_
  · unfold LoopInterim
    repeat' (apply Lean.Order.admissible_pi; intro)
    rename_i d out going st d'
    apply Lean.Order.admissible_apply (x := d)
      (P := fun _ (loop : http1.decoder.Step → Bool →
        Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) =>
        loop out going = ok (st, d') →
        (going = true → out.event = none ∧ out.stop = none) → Interim out d → Interim st d')
    apply Lean.Order.admissible_apply (x := out)
      (P := fun _ (loop : Bool →
        Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) =>
        loop going = ok (st, d') →
        (going = true → out.event = none ∧ out.stop = none) → Interim out d → Interim st d')
    apply Lean.Order.admissible_apply (x := going)
      (P := fun _ (call : Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) =>
        call = ok (st, d') →
        (going = true → out.event = none ∧ out.stop = none) → Interim out d → Interim st d')
    apply ok_admissible
  · intro loop ih d out going st d' h pre hi
    beta_reduce at h
    split at h
    · rename_i hg
      obtain ⟨hev, hstop⟩ := pre hg
      rw [bind_eq_ok] at h
      obtain ⟨⟨g, d1, o1⟩, ha, h1⟩ := h
      simp only [uncurry_apply_pair] at h1
      exact ih d1 o1 g st d' h1 (advance_ok _ _ _ hev hstop ha).1 (advance_interim _ _ _ hev hstop ha)
    · simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hi

/-- RFC 9112 6.3: a 1xx response has no content; the decoder reads it as a
head only, and the step stops. -/
theorem step_interim (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (h : http1.decoder.Decoder.step d seg = ok (st, d')) :
    st.event = some .ResponseHead → 100 ≤ d'.response.status.val → d'.response.status.val ≤ 199 →
      st.stop ≠ none := by
  intro he h1 h2
  have hk := step_loop_interim seg d _ true st d' h (fun _ => ⟨rfl, rfl⟩) (fun e => by simp at e)
    he h1 h2
  refine ((step_head_event d seg h).2.1 he).1 ?_
  rcases hk with hk | hk | hk
  · exact Or.inl hk
  · exact Or.inr (Or.inr (Or.inr hk))
  · exact Or.inr (Or.inr (Or.inl hk))

end Http1DecoderBody

end

#print axioms Http1DecoderBody.step_length
#print axioms Http1DecoderBody.step_finish
#print axioms Http1DecoderBody.end_length
#print axioms Http1DecoderBody.end_finish
#print axioms Http1DecoderBody.step_head_event
#print axioms Http1DecoderBody.request_state
#print axioms Http1DecoderBody.response_state
#print axioms Http1DecoderBody.step_interim
