import Http1FeedRuns
import Http1BridgeDecoder
import Http1Reference.ClientOk5

/-! # The decoder's body, over every cut of the stream into segments

`decoder.rs`'s `Decoder::step` as its user calls it (`Feed.Feeds`: on what
is held of the current segment, again while it reports events, the next
segment once nothing is held and nothing is owed), in a body. This file has
the vocabulary, one call taken through `step`'s loop, and the bodies whose
reference is a count of octets:

* `length_runs`: a body of `n` octets (Content-Length, RFC 9112 6.2, 6.3
  item 6): every run reports the first `n` octets of the stream as content;
  it stops with `EndBody` once they are in, having taken exactly them, and
  otherwise takes the whole stream and does not stop. That is the spec's
  `ReadBody` of `.length n`.
* `until_close_runs`: a body that runs to the close (RFC 9112 6.3 item 8):
  every run reports the whole stream as content and never stops.
* `length_end`, `until_close_end`: `Decoder::end` after such a run. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1ChunkLine (specByte specBytes)
open Http1BridgeDecoder (Decoder Step)

namespace Http1DecoderRun

set_option autoImplicit false

variable {HEAD LINES : Usize}

/-! ## How the decoder's answers read as a reader's -/

/-- How many octets of the slice an answer took. -/
def took (o : Step) : Nat := o.consumed.val

/-- An answer with an event asks to be called again. -/
def again (o : Step) : Bool := o.event.isSome

/-- An answer with a stop ends the message. -/
def stopped (o : Step) : Bool := o.stop.isSome

/-- The content octets of an answer to a call on `x`: the range of `x` its
`Content` event names. -/
def contentOf (x : List U8) (o : Step) : List U8 :=
  match o.event with
  | some (.Content sp) => (x.drop sp.start.val).take (sp.end.val - sp.start.val)
  | _ => []

/-- The runs of the decoder: `Feed.Feeds` of `Decoder::step`. -/
abbrev Runs (d : Decoder HEAD LINES) (owed : Bool) (held : List U8) (segs : List (List U8))
    (outs : List (List U8 × Step × Decoder HEAD LINES)) (d' : Decoder HEAD LINES) : Prop :=
  Feed.Feeds http1.decoder.Decoder.step took again stopped d owed held segs outs d'

/-- What one call does, for a property `Inv` kept by calls that do not stop
and `Q` of a call that stops: `Feed.Feeds.ends` and `Feed.Feeds.holds` take
it. -/
def Post (Inv : Decoder HEAD LINES → Bool → List U8 → List U8 → Prop)
    (Q : List U8 → List U8 → List U8 → Step → Decoder HEAD LINES → Prop)
    (P C : List U8) (x : Slice U8) (o : Step) (d1 : Decoder HEAD LINES) : Prop :=
  (stopped o = true → Q P C x.val o d1) ∧
  (stopped o = false → took o ≤ x.length ∧
    Inv d1 (again o) (P ++ x.val.take (took o)) (C ++ contentOf x.val o) ∧
    (again o = true → 0 < took o) ∧ (again o = false → took o = x.length))

/-- Every call returns, as `Post` says: a run exists for every cut of the
stream, and every run is as `Feed.Feeds.holds` says. -/
theorem runs_of (Inv : Decoder HEAD LINES → Bool → List U8 → List U8 → Prop)
    (Q : List U8 → List U8 → List U8 → Step → Decoder HEAD LINES → Prop) (M : Nat)
    (hM : M ≤ Usize.max)
    (hcall : ∀ d owed P C (x : Slice U8), Inv d owed P C → x.val.length ≤ M →
      (x.val ≠ [] ∨ owed = true) →
      ∃ o d1, http1.decoder.Decoder.step d x = ok (o, d1) ∧ Post Inv Q P C x o d1)
    (hcall' : ∀ d owed P C (x : Slice U8), Inv d owed P C → x.val.length ≤ M →
      ∃ o d1, http1.decoder.Decoder.step d x = ok (o, d1) ∧ Post Inv Q P C x o d1)
    (d : Decoder HEAD LINES) (owed : Bool) (held : List U8) (segs : List (List U8))
    (P C : List U8) (hI : Inv d owed P C) (hh : held.length ≤ M)
    (hsg : ∀ seg ∈ segs, seg.length ≤ M) :
    (∃ outs d', Runs d owed held segs outs d') ∧
    ∀ outs d', Runs d owed held segs outs d' →
      (∃ pre x o y, outs = pre ++ [(x, o, d')] ∧ stopped o = true ∧
        Q (P ++ Feed.taken took pre) (C ++ Feed.gathered contentOf pre) x o d' ∧
        Feed.taken took pre ++ x ++ y = held ++ segs.flatten) ∨
      ((∀ a ∈ outs, stopped a.2.1 = false) ∧
        Inv d' false (P ++ Feed.taken took outs) (C ++ Feed.gathered contentOf outs) ∧
        Feed.taken took outs = held ++ segs.flatten) := by
  refine ⟨Feed.Feeds.ends Inv contentOf M hM (fun d owed P C x hI hxm hx => ?_) _ d owed held
    segs P C (le_refl _) hh hsg hI, fun outs d' h => Feed.Feeds.holds Inv Q contentOf M ?_ h hh
    hsg hI⟩
  · obtain ⟨o, d1, hc, hp⟩ := hcall d owed P C x hI hxm hx
    exact ⟨o, d1, hc, hp.2⟩
  · intro d owed P C x o d1 hI hxm hc
    obtain ⟨o', d1', hc', hp⟩ := hcall' d owed P C x hI hxm
    rw [hc] at hc'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc')
    exact ⟨hp.1, fun h => ⟨(hp.2 h).1, (hp.2 h).2.1⟩⟩

/-! ## One call, through `step`'s loop -/

/-- `step`'s loop returns when every move from where the moves keep `M`
returns, and a move that asks for another takes an octet more. -/
theorem loop_ok (x : Slice U8) (M F : Decoder HEAD LINES → Step → Prop)
    (hadv : ∀ d out, M d out → ∃ g d1 o1, http1.decoder.Decoder.advance d x out = ok (g, d1, o1) ∧
      (g = true → M d1 o1 ∧ out.consumed.val < o1.consumed.val) ∧ (g = false → F d1 o1))
    (hle : ∀ d out, M d out → out.consumed.val ≤ x.length) :
    ∀ (n : Nat) (d : Decoder HEAD LINES) (out : Step), x.length - out.consumed.val ≤ n → M d out →
      ∃ o d1, http1.decoder.Decoder.step_loop d x out true = ok (o, d1) ∧ F d1 o
  | n, d, out, hn, hM => by
    obtain ⟨g, d1, o1, ha, hg1, hg2⟩ := hadv d out hM
    rw [Http1DecoderBody.step_loop_eq]
    simp only [↓reduceIte, ha, bind_ok]
    cases g with
    | true =>
      obtain ⟨hM1, hlt⟩ := hg1 rfl
      have h1 := hle d1 o1 hM1
      cases n with
      | zero => omega
      | succ n => exact loop_ok x M F hadv hle n d1 o1 (by omega) hM1
    | false =>
      show ∃ o d1', http1.decoder.Decoder.step_loop d1 x o1 false = ok (o, d1') ∧ F d1' o
      rw [Http1DecoderBody.step_loop_eq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨o1, d1, rfl, hg2 rfl⟩

/-- A call: `step`'s loop from the empty answer. -/
theorem step_ok (x : Slice U8) (M F : Decoder HEAD LINES → Step → Prop)
    (hadv : ∀ d out, M d out → ∃ g d1 o1, http1.decoder.Decoder.advance d x out = ok (g, d1, o1) ∧
      (g = true → M d1 o1 ∧ out.consumed.val < o1.consumed.val) ∧ (g = false → F d1 o1))
    (hle : ∀ d out, M d out → out.consumed.val ≤ x.length) (d : Decoder HEAD LINES)
    (hM : M d { consumed := 0#usize, event := none, stop := none }) :
    ∃ o d1, http1.decoder.Decoder.step d x = ok (o, d1) ∧ F d1 o := by
  rw [Http1DecoderBody.step_eq]
  exact loop_ok x M F hadv hle _ d _ (le_refl _) hM

/-- The content an answer names, when it names the octets of `x` from `k` to
`k + t`. -/
theorem contentOf_content (x : List U8) (o : Step) (a b : Usize) (k t : Nat) (ha : a.val = k)
    (hb : b.val = k + t) (he : o.event = some (.Content { start := a, «end» := b })) :
    contentOf x o = (x.drop k).take t := by
  unfold contentOf
  rw [he]
  simp only
  rw [ha, hb]
  congr 1
  omega

@[simp] theorem z0 : (0#usize : Usize).val = 0 := by simp

theorem take_add_drop_take (x : List U8) (k t : Nat) :
    x.take (k + t) = x.take k ++ (x.drop k).take t := List.take_add ..

/-! ## A body of known length -/

section Length

variable (n : Nat) (A : http1.head.After)

/-- In a body of `n` octets, after the octets `P` of it: all of them are the
content so far, and either some are left, or all are in and the call that
reports the end is owed. -/
def LenInv (d : Decoder HEAD LINES) (owed : Bool) (P C : List U8) : Prop :=
  C = P ∧ d.after = A ∧
    ((∃ left : U64, d.state = .Length left ∧ 0 < left.val ∧ P.length + left.val = n) ∨
      (d.state = .Finish ∧ owed = true ∧ P.length = n))

/-- The call that stops: the body's end, at the start of the call, with no
trailer field. -/
def LenQ (P C _x : List U8) (o : Step) (d1 : Decoder HEAD LINES) : Prop :=
  o.event = some .EndBody ∧ o.stop = some A ∧ o.consumed.val = 0 ∧ P.length = n ∧ C = P ∧
    d1.fields.val = 0

theorem len_call (d : Decoder HEAD LINES) (owed : Bool) (P C : List U8) (x : Slice U8)
    (hI : LenInv n A d owed P C) :
    ∃ o d1, http1.decoder.Decoder.step d x = ok (o, d1) ∧
      Post (LenInv n A) (LenQ n A) P C x o d1 := by
  obtain ⟨hC, hA, hst⟩ := hI
  subst hC
  refine step_ok x (fun d' out => d' = d ∧
      out = { consumed := 0#usize, event := none, stop := none })
    (fun d1 o => Post (LenInv n A) (LenQ n A) C C x o d1) ?_ ?_ d ⟨rfl, rfl⟩
  · rintro d' out ⟨rfl, rfl⟩
    rcases hst with ⟨left, hs, hl, hn⟩ | ⟨hs, hown, hn⟩
    · obtain ⟨left', out', ha, h1, h2, h3⟩ :=
        Http1BridgeDecoder.advance_length d' x { consumed := 0#usize, event := none, stop := none }
          left hs (by simp)
      refine ⟨false, _, out', ha, nofun, fun _ => ?_⟩
      unfold Http1BridgeDecoder.takes at h1 h2 h3
      simp only [z0, Nat.sub_zero, Nat.zero_add] at h1 h2 h3
      by_cases hz : min x.length left.val = 0
      · have hx : x.length = 0 := by omega
        have ho := h2 hz
        subst ho
        refine ⟨fun h => by simp [stopped] at h, fun _ => ⟨by simp [took], ?_, ?_, ?_⟩⟩
        · have hl' : left'.val ≠ 0 := by omega
          simp only [took, again, contentOf, z0, List.take_zero, List.append_nil,
            Option.isSome_none]
          refine ⟨rfl, hA, Or.inl ⟨left', by simp [hl'], by omega, by omega⟩⟩
        · simp [again]
        · simp [took, Slice.length, hx]
      · obtain ⟨hc, ho⟩ := h3 hz
        have hev : out'.event = some (.Content { start := 0#usize, «end» := out'.consumed }) := by
          rw [ho]
        have hstop : out'.stop = none := by rw [ho]
        have hcont : contentOf x.val out' = x.val.take (min x.length left.val) := by
          rw [contentOf_content x.val out' 0#usize out'.consumed 0 (min x.length left.val)
            (by simp) (by simp [hc]) hev]
          simp
        refine ⟨fun h => by simp [stopped, hstop] at h, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
        · simp only [took, hc]; omega
        · simp only [took, hc, again, hev, Option.isSome_some, hcont]
          refine ⟨rfl, hA, ?_⟩
          have hlen : (C ++ x.val.take (min x.length left.val)).length =
              C.length + min x.length left.val := by
            simp only [List.length_append, List.length_take, Slice.length] at hz ⊢
            omega
          by_cases hl0 : left'.val = 0
          · exact Or.inr ⟨by simp [hl0], rfl, by rw [hlen]; omega⟩
          · exact Or.inl ⟨left', by simp [hl0], by omega, by rw [hlen]; omega⟩
        · intro _; simp only [took, hc]; omega
        · simp [again, hev]
    · have ha := Http1BridgeDecoder.advance_finish d' x
        { consumed := 0#usize, event := none, stop := none } hs
      refine ⟨false, _, _, ha, nofun, fun _ => ⟨fun _ => ?_, fun h => ?_⟩⟩
      · exact ⟨rfl, by rw [hA], by simp, hn, rfl, by simp⟩
      · simp [stopped] at h
  · rintro d' out ⟨rfl, rfl⟩
    simp

/-- The runs of a body of `n > 0` octets (Content-Length, RFC 9112 6.2, 6.3
item 6), from the state `enter` leaves it in, over the octets `t` after the
head cut into segments anyhow: a run exists, and every run reports the first
`n` octets of `t` as content. When `t` holds them all, the run stops with
`EndBody` and the stop `after`, having taken exactly them, and the decoder
holds no trailer field: the spec's `ReadBody` of `.length n` on `t`. When it
does not, the run takes all of `t`, does not stop, and is in the body. -/
theorem length_runs (d : Decoder HEAD LINES) (len : U64) (hpos : 0 < len.val)
    (hs : d.state = .Length len) (owed : Bool) (held : List U8) (segs : List (List U8))
    (hh : held.length ≤ Usize.max) (hsg : ∀ seg ∈ segs, seg.length ≤ Usize.max) :
    (∃ outs d', Runs d owed held segs outs d') ∧
    ∀ outs d', Runs d owed held segs outs d' →
      Feed.gathered contentOf outs = (held ++ segs.flatten).take len.val ∧
      (len.val ≤ (held ++ segs.flatten).length →
        (∃ pre x o, outs = pre ++ [(x, o, d')] ∧ o.event = some .EndBody ∧
          o.stop = some d.after ∧ d'.fields.val = 0) ∧
        Feed.taken took outs = (held ++ segs.flatten).take len.val ∧
        ∀ ch f conn, Http1Spec.ReadBody ch f conn (.length len.val)
          (specBytes (held ++ segs.flatten)) (specBytes (Feed.gathered contentOf outs)) []
          (some (specBytes ((held ++ segs.flatten).drop len.val))) 0) ∧
      ((held ++ segs.flatten).length < len.val →
        (∀ a ∈ outs, a.2.1.stop = none) ∧ Feed.taken took outs = held ++ segs.flatten ∧
        ∃ left : U64, d'.state = .Length left) := by
  have hI : LenInv len.val d.after d owed [] [] := ⟨rfl, rfl, Or.inl ⟨len, hs, hpos, by simp⟩⟩
  obtain ⟨hex, hall⟩ := runs_of (LenInv len.val d.after) (LenQ len.val d.after) Usize.max le_rfl
    (fun d owed P C x hI _ _ => len_call _ _ d owed P C x hI)
    (fun d owed P C x hI _ => len_call _ _ d owed P C x hI) d owed held segs [] [] hI hh hsg
  refine ⟨hex, fun outs d' h => ?_⟩
  rcases hall outs d' h with ⟨pre, x, o, y, rfl, hst, hQ, ht⟩ | ⟨hns, hI', ht⟩
  · obtain ⟨hev, hstop, hc0, hlen, hC, hf⟩ := hQ
    simp only [List.nil_append] at hlen hC
    have hcx : contentOf x o = [] := by simp [contentOf, hev]
    have hgat : Feed.gathered contentOf (pre ++ [(x, o, d')]) = Feed.taken took pre := by
      simp [hcx, hC]
    have htk : Feed.taken took (pre ++ [(x, o, d')]) = Feed.taken took pre := by
      simp [took, hc0]
    have htake : (held ++ segs.flatten).take len.val = Feed.taken took pre := by
      rw [← ht, List.append_assoc, List.take_left' hlen]
    have hdrop : (held ++ segs.flatten).drop len.val = x ++ y := by
      rw [← ht, List.append_assoc, List.drop_left' hlen]
    have hge : len.val ≤ (held ++ segs.flatten).length := by
      rw [← ht]; simp [hlen]
    refine ⟨by rw [hgat, htake], fun _ => ⟨⟨pre, x, o, rfl, hev, hstop, hf⟩, by rw [htk, htake],
      fun ch f conn => ?_⟩, fun hlt => absurd hge (by omega)⟩
    rw [hgat, hdrop, ← ht, List.append_assoc, Http1ChunkLine.specBytes_append]
    exact Http1Spec.ReadBody.length (by rw [Http1ChunkLine.specBytes_length, hlen])
  · obtain ⟨hC, _, hst⟩ := hI'
    simp only [List.nil_append] at hC
    rcases hst with ⟨left, hs', _, hn⟩ | ⟨_, hown, _⟩
    · simp only [List.nil_append] at hn
      rw [ht] at hn hC
      have hlt : (held ++ segs.flatten).length < len.val := by omega
      refine ⟨by rw [hC, List.take_of_length_le (by omega)], fun hge => absurd hge (by omega),
        fun _ => ⟨fun a ha => ?_, ht, left, hs'⟩⟩
      have := hns a ha
      simpa [stopped] using this
    · cases hown

/-- `Decoder::end` inside a body: no event, and the connection closes; what
the stream ending means is the engine's to tell (decoder.rs `end`). -/
theorem end_inside (d : Decoder HEAD LINES)
    (hs : (∃ l, d.state = .Length l) ∨ d.state = .ChunkSize ∨ (∃ l, d.state = .ChunkData l) ∨
      (∃ c, d.state = .ChunkEnd c) ∨ d.state = .Trailers ∨ d.state = .UntilClose) :
    http1.decoder.Decoder.end d =
      ok ({ consumed := 0#usize, event := none, stop := some .Close },
        { d with state := .Stopped .Close }) := by
  rw [Http1DecoderBody.end_eq]
  rcases hs with ⟨l, h⟩ | h | ⟨l, h⟩ | ⟨c, h⟩ | h | h <;> rw [h] <;>
    simp [core.option.Option.is_none]

/-- `Decoder::end` after a run of a body of `n` octets that did not stop:
no event, and the connection closes. The stream ended before the body did,
so the spec reads no body of length `n` from it, whatever ended it. -/
theorem length_end (d' : Decoder HEAD LINES) (left : U64) (hs : d'.state = .Length left)
    (len : U64) (t : List U8) (hlt : t.length < len.val) :
    http1.decoder.Decoder.end d' =
      ok ({ consumed := 0#usize, event := none, stop := some .Close },
        { d' with state := .Stopped .Close }) ∧
    ∀ ch f conn c tr r tl, ¬ Http1Spec.ReadBody ch f conn (.length len.val) (specBytes t) c tr r tl := by
  refine ⟨end_inside d' (Or.inl ⟨left, hs⟩), fun ch f conn c tr r tl hr => ?_⟩
  have := Http1Spec.Ref.ClientFacts.readBody_length_inv hr
  rw [Http1ChunkLine.specBytes_length] at this
  omega

end Length

/-! ## A body that runs to the close -/

section UntilClose

/-- In a body that runs to the close, after the octets `P`: all of them are
the content. -/
def UcInv (d : Decoder HEAD LINES) (_owed : Bool) (P C : List U8) : Prop :=
  C = P ∧ d.state = .UntilClose

theorem uc_call (d : Decoder HEAD LINES) (owed : Bool) (P C : List U8) (x : Slice U8)
    (hI : UcInv d owed P C) :
    ∃ o d1, http1.decoder.Decoder.step d x = ok (o, d1) ∧
      Post UcInv (fun _ _ _ _ _ => False) P C x o d1 := by
  obtain ⟨hC, hs⟩ := hI
  subst hC
  refine step_ok x (fun d' out => d' = d ∧
      out = { consumed := 0#usize, event := none, stop := none })
    (fun d1 o => Post UcInv (fun _ _ _ _ _ => False) C C x o d1) ?_ ?_ d ⟨rfl, rfl⟩
  · rintro d' out ⟨rfl, rfl⟩
    obtain ⟨out', ha, h1, h2⟩ := Http1BridgeDecoder.advance_until_close d' x
      { consumed := 0#usize, event := none, stop := none } hs (by simp)
    refine ⟨false, _, out', ha, nofun, fun _ => ?_⟩
    by_cases hx : x.length = 0
    · have ho := h1 (by simp [hx])
      subst ho
      refine ⟨fun h => by simp [stopped] at h, fun _ => ⟨by simp [took], ?_, by simp [again],
        fun _ => by simp [took, hx]⟩⟩
      simp [took, contentOf, UcInv, hs]
    · obtain ⟨hc, ho⟩ := h2 (by dsimp only; simp only [z0]; omega)
      have hev : out'.event = some (.Content { start := 0#usize, «end» := out'.consumed }) := by
        rw [ho]
      have hstop : out'.stop = none := by rw [ho]
      have hcont : contentOf x.val out' = x.val := by
        rw [contentOf_content x.val out' 0#usize out'.consumed 0 x.length (by simp) (by simp [hc])
          hev]
        simp [Slice.length]
      refine ⟨fun h => by simp [stopped, hstop] at h, fun _ => ⟨by simp [took, hc], ?_,
        fun _ => by simp only [took, hc]; omega, fun h => by simp [again, hev] at h⟩⟩
      simp only [took, hc, hcont, UcInv]
      exact ⟨by simp [Slice.length], hs⟩
  · rintro d' out ⟨rfl, rfl⟩
    simp

/-- The runs of a body that runs to the close (RFC 9112 6.3 item 8), from the
state `enter` leaves it in, over the octets `t` after the head cut into
segments anyhow: a run exists, and every run reports all of `t` as content,
takes all of it, and does not stop. -/
theorem until_close_runs (d : Decoder HEAD LINES) (hs : d.state = .UntilClose) (owed : Bool)
    (held : List U8) (segs : List (List U8)) (hh : held.length ≤ Usize.max)
    (hsg : ∀ seg ∈ segs, seg.length ≤ Usize.max) :
    (∃ outs d', Runs d owed held segs outs d') ∧
    ∀ outs d', Runs d owed held segs outs d' →
      Feed.gathered contentOf outs = held ++ segs.flatten ∧
      (∀ a ∈ outs, a.2.1.stop = none) ∧ Feed.taken took outs = held ++ segs.flatten ∧
      d'.state = .UntilClose := by
  obtain ⟨hex, hall⟩ := runs_of UcInv (fun _ _ _ _ _ => False) Usize.max le_rfl
    (fun d owed P C x hI _ _ => uc_call d owed P C x hI)
    (fun d owed P C x hI _ => uc_call d owed P C x hI) d owed held segs [] [] ⟨rfl, hs⟩ hh hsg
  refine ⟨hex, fun outs d' h => ?_⟩
  rcases hall outs d' h with ⟨_, _, _, _, _, _, hQ, _⟩ | ⟨hns, ⟨hC, hs'⟩, ht⟩
  · exact hQ.elim
  · simp only [List.nil_append] at hC
    refine ⟨by rw [hC, ht], fun a ha => by simpa [stopped] using hns a ha, ht, hs'⟩

/-- `Decoder::end` after such a run: no event, and the connection closes. The
content read is the body the spec reads when the connection closed, and no
body when it ended with an error (RFC 9112 6.3 item 8, 8). -/
theorem until_close_end (d' : Decoder HEAD LINES) (hs : d'.state = .UntilClose) (t : List U8) :
    http1.decoder.Decoder.end d' =
      ok ({ consumed := 0#usize, event := none, stop := some .Close },
        { d' with state := .Stopped .Close }) ∧
    ∀ ch f conn tcs c tr r tl,
      Http1Spec.ReadBody ch f conn (.untilClose tcs) (specBytes t) c tr r tl ↔
        conn = .closed ∧ c = specBytes t ∧ tr = [] ∧ r = none ∧ tl = 0 := by
  refine ⟨end_inside d' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs))))), fun ch f conn tcs c tr r tl => ⟨fun hr => ?_, ?_⟩⟩
  · cases hr with
    | untilClose hc => exact ⟨hc, rfl, rfl, rfl, rfl⟩
  · rintro ⟨hc, rfl, rfl, rfl, rfl⟩
    exact Http1Spec.ReadBody.untilClose hc

end UntilClose

end Http1DecoderRun
