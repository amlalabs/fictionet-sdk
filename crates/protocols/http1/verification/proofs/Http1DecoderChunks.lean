import Http1DecoderRun
import Http1ChunkFrame
import Http1BridgeHead

/-! # The decoder in the chunks of a chunked body, move by move

A chunked body (RFC 9112 7.1) as `decoder.rs` reads it, against the
reference's chunk reader (`fr`, the chunks of `chunkedRun`), with the content
limit the decoder's budget gives (`BodyLimits.maxContent`: a server's limit,
or the most a client can count).

`FrameAt d R C0 C` says where the decoder is in the chunks: `R` are the
octets since the last chunk boundary, `C0` the content before it and `C` all
the content so far; the reference reads the octets from the start of the
body as it reads `R` after content `C0` (`fr_chunk`). `frame_adv` is one
move of `step` from any such state: it returns, and either asks for another
move with an octet more taken (still in the chunks, or at the start of the
trailer section once the last-chunk line is in), or ends the call. A call
that ends without a stop has taken all it was given unless it reports
content; a call that stops reports what the reference says of every stream
that starts with the octets it was given: `badChunked` for a malformed
chunk-size line or chunk end, `contentTooLarge` (a server's `BrokenBody`, a
client giving up) for a chunk past the limit. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1ChunkLine (specByte specBytes specBytes_append specBytes_length)
open Http1BridgeDecoder (Decoder Step)
open Http1Spec Http1Spec.Ref Http1Spec.Ref.ChunkedFacts
open Http1DecoderRun

namespace Http1DecoderChunks

set_option autoImplicit false

variable {HEAD LINES : Usize}

/-! ## Octets -/

@[simp] theorem sb_nil : specBytes [] = [] := rfl

@[simp] theorem sb_cons (a : U8) (l : List U8) : specBytes (a :: l) = specByte a :: specBytes l :=
  rfl

@[simp] theorem sb_append (a b : List U8) : specBytes (a ++ b) = specBytes a ++ specBytes b :=
  specBytes_append a b

@[simp] theorem sb_length (l : List U8) : (specBytes l).length = l.length := specBytes_length l

theorem take_succ_get (x : List U8) (k : Nat) (h : k < x.length) :
    x.take (k + 1) = x.take k ++ [x[k]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  rfl

theorem drop_get (x : List U8) (k : Nat) (h : k < x.length) :
    x.drop k = x[k] :: x.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons h]

theorem take_take_drop (x : List U8) (k t : Nat) : x.take (k + t) = x.take k ++ (x.drop k).take t :=
  List.take_add ..

/-- The whole of `x` after its first `k` octets. -/
theorem split_at (x : List U8) (k : Nat) : x = x.take k ++ x.drop k := (List.take_append_drop k x).symm

/-! ## Where the decoder is in the chunks -/

/-- The state a size-zero chunk line leaves the decoder in: the start of the
trailer section, with a fresh scanner and no line read. -/
def TrailerStart (d : Decoder HEAD LINES) : Prop :=
  d.state = .Trailers ∧ http1.lines.Scanner.new false = ok d.scanner ∧ d.buffered = false ∧
    d.filled.val = 0 ∧ d.fields.val = 0 ∧ d.check = http1.decoder.TrailerCheck.NEW

variable (b : BodyLimits)

/-- Where the decoder is in the chunks, `R` the octets since the last chunk
boundary, `C0` the content before it, `C` all the content so far: in a
chunk-size line, with the line reader standing for the spec reader of `R`; or
past a chunk-size line `m` of a size `size` within the limit, in the chunk's
data `D`, at its CR, or after it. The budget is the limit less the content
counted. -/
def FrameAt (d : Decoder HEAD LINES) (R C0 C : List U8) : Prop :=
  (d.state = .ChunkSize ∧ C = C0 ∧ d.budget.val + C0.length = b.maxContent ∧
    ∃ g cr v, Http1ChunkLine.Rel strictChoices d.budget d.line (.running g cr v) ∧
      Http1ChunkLineFacts.Inv strictChoices (specBytes R) (.running g cr v)) ∨
  (∃ (m : Bytes) (D : List U8) (size : Nat) (e : List ChunkExt), Clean m ∧
    parseChunkLine m = some (size, e) ∧ size ≠ 0 ∧ C0.length + size ≤ b.maxContent ∧
    d.budget.val + C0.length + size = b.maxContent ∧ C = C0 ++ D ∧
    ((∃ left : U64, d.state = .ChunkData left ∧ 0 < left.val ∧ D.length + left.val = size ∧
        specBytes R = m ++ bCR :: bLF :: specBytes D) ∨
      (d.state = .ChunkEnd false ∧ D.length = size ∧ specBytes R = m ++ bCR :: bLF :: specBytes D) ∨
      (d.state = .ChunkEnd true ∧ D.length = size ∧
        specBytes R = m ++ bCR :: bLF :: (specBytes D ++ [bCR]))))

/-- Within the chunks, the reference has not ended the body: the content so
far, more to come. -/
theorem frame_more {d : Decoder HEAD LINES} {R C0 C : List U8} (h : FrameAt b d R C0 C) :
    fr (some b) (specBytes C0) (specBytes R) = .more (specBytes C) := by
  rcases h with ⟨_, rfl, _, g, cr, v, _, hinv⟩ |
    ⟨m, D, size, e, hm, hp, hz, hle, _, rfl, hst⟩
  · exact Http1ChunkFrame.more_of_viable _ _ (Http1ChunkLineFacts.inv_viable hinv)
      (Http1ChunkLineFacts.inv_no_lf hinv)
  · have ho : over (some b) (specBytes C0).length size = false := by
      simp [over]; omega
    rcases hst with ⟨left, _, _, hD, hR⟩ | ⟨_, hD, hR⟩ | ⟨_, hD, hR⟩
    · rw [hR, fr_short (some b) _ hm hp hz ho (by simp; omega)]
      simp
    · rw [hR, fr_short (some b) _ hm hp hz ho (by simp; omega)]
      simp
    · rw [hR, fr_cr (some b) _ hm hp hz ho (by simp; exact hD)]
      simp

/-! ## The calls that stop -/

/-- The octets `P ++ x` are ruled out at the octet `z`: the reference reads
the octets before it as a body that can still end, and the octets up to it
as a broken body with content `C` and the error `e`. -/
def Settles (server : Bool) (P x C : List U8) (e : RequestError) : Prop :=
  ∃ q z y, P ++ x = q ++ z :: y ∧ (∃ c', chunkedRun server b (specBytes q) = .more c') ∧
    chunkedRun server b (specBytes (q ++ [z])) = .broken (specBytes C) e

/-- What a call that stops reports, against the reference `chunkedRun` on the
octets `P` taken before it and the octets `x` it was given: a broken body,
ruled out at an octet of `x`, and its error, as an event; for a client, a
body over its limits given up on with no event; or (`Done`) the end of the
body. -/
def StopOk (server : Bool) (Done : List U8 → List U8 → List U8 → Step → Decoder HEAD LINES → Prop)
    (P C x : List U8) (o : Step) (d1 : Decoder HEAD LINES) : Prop :=
  o.stop.isSome = true ∧
  ((∃ e, o.event = some (.BrokenBody e) ∧ Settles b server P x C (Http1Bridge.Head.requestErr e)) ∨
    (server = false ∧ o.event = none ∧ ∃ e, (e = .contentTooLarge ∨ e = .trailerTooLarge) ∧
      Settles b server P x C e) ∨
    Done P C x o d1)

/-- Settled within the chunks. -/
theorem settles_of_fr (server : Bool) {P x C q y : List U8} {z : U8} {c' : Bytes} {e : RequestError}
    (hx : P ++ x = q ++ z :: y) (h1 : fr (some b) [] (specBytes q) = .more c')
    (h2 : fr (some b) [] (specBytes (q ++ [z])) = .broken (specBytes C) e) :
    Settles b server P x C e :=
  ⟨q, z, y, hx, ⟨c', by rw [chunkedRun_frame, h1]; rfl⟩, by rw [chunkedRun_frame, h2]; rfl⟩

/-- Octets a line can still start with, that hold no line, hold no LF. -/
theorem no_lf_of_viable {S : Bytes} (hv : Http1ChunkFrame.Viable S)
    (hno : ∀ j ≤ S.length, ∀ w, ¬ Http1ChunkFrame.LineOk (S.take j) w) : bLF ∉ S := by
  intro hmem
  obtain ⟨ext, size, hl⟩ := hv
  obtain ⟨m, e, hS, hm, hp⟩ := Http1ChunkFrame.lineOk_strict hl
  obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hmem
  have hlen := congrArg List.length hS
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hget : (m ++ [bCR, bLF])[i]'(by simp; omega) = bLF := by
    rw [← List.getElem_of_eq hS (by simp; omega), List.getElem_append_left hi, hiv]
  have him : ¬ i < m.length := by
    intro h
    rw [List.getElem_append_left h] at hget
    exact (clean_iff.mp hm).2 (hget ▸ List.getElem_mem h)
  have hi1 : i = m.length + 1 := by
    by_contra hne
    have : i = m.length := by omega
    subst this
    simp at hget
    exact absurd hget (by decide)
  have htake : S.take (m.length + 2) = m ++ [bCR, bLF] := by
    have := congrArg (List.take (m.length + 2)) hS
    rw [List.take_append_of_le_length (by omega)] at this
    rw [this]
    simp
  exact hno (m.length + 2) (by omega) size (by rw [htake]; exact Http1ChunkFrame.lineOk_of hm hp)

/-! ## One move -/

/-- Offsets returned to the caller refer to this segment, including at a stop. -/
def Within (x : Slice U8) (o : Step) : Prop :=
  o.consumed.val ≤ x.length ∧ ∀ span, o.event = some (.Content span) →
    span.start.val ≤ x.length ∧ span.end.val ≤ x.length

/-- What a move that ends the call gives, from the chunks. -/
def FrameEnd (server : Bool) (Done : List U8 → List U8 → List U8 → Step → Decoder HEAD LINES → Prop)
    (P C : List U8) (x : Slice U8) (o : Step) (d1 : Decoder HEAD LINES) : Prop :=
  Within x o ∧
  (stopped o = true → StopOk b server Done P C x.val o d1) ∧
  (stopped o = false → took o ≤ x.length ∧
    (∃ C0 R, (∀ y, fr (some b) [] (specBytes (P ++ x.val.take (took o)) ++ y) =
        fr (some b) (specBytes C0) (specBytes R ++ y)) ∧
      FrameAt b d1 R C0 (C ++ contentOf x.val o)) ∧
    (again o = true → 0 < took o) ∧ (again o = false → took o = x.length))

/-- Two states of the decoder agree on what no move in a body changes: the
configuration, the side, what follows the message, the trailer bounds. -/
def Same (d d1 : Decoder HEAD LINES) : Prop :=
  d1.config = d.config ∧ d1.server = d.server ∧ d1.after = d.after ∧
    d1.trailer_bounds = d.trailer_bounds

theorem Same.trans {d d1 d2 : Decoder HEAD LINES} (h1 : Same d d1) (h2 : Same d1 d2) : Same d d2 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

theorem Same.refl (d : Decoder HEAD LINES) : Same d d := ⟨rfl, rfl, rfl, rfl⟩

/-- What a move in the chunks promises: the decoder's `after` and side are
kept; a move that asks for another has taken an octet more and is still in
the chunks, or at the start of the trailer section; a move that ends the call
is `FrameEnd`. -/
def MoveOk (server : Bool) (Done : List U8 → List U8 → List U8 → Step → Decoder HEAD LINES → Prop)
    (P C : List U8) (x : Slice U8) (d : Decoder HEAD LINES) (out : Step) (g : Bool)
    (d1 : Decoder HEAD LINES) (o1 : Step) : Prop :=
  Same d d1 ∧
  (g = true → out.consumed.val < o1.consumed.val ∧ o1.consumed.val ≤ x.length ∧
    o1.event = none ∧ o1.stop = none ∧
    ((∃ C0' R', (∀ y, fr (some b) [] (specBytes (P ++ x.val.take o1.consumed.val) ++ y) =
        fr (some b) (specBytes C0') (specBytes R' ++ y)) ∧ FrameAt b d1 R' C0' C) ∨
      (TrailerStart d1 ∧ ∀ y, fr (some b) [] (specBytes (P ++ x.val.take o1.consumed.val) ++ y) =
        .trailer (specBytes C) y))) ∧
  (g = false → FrameEnd b server Done P C x o1 d1)

/-- A move that takes nothing more and reports nothing: the call ends,
having taken all it was given. -/
theorem end_past (server : Bool) (Done : List U8 → List U8 → List U8 → Step → Decoder HEAD LINES → Prop)
    (P C : List U8) (x : Slice U8) (d : Decoder HEAD LINES) (out : Step) (C0 R : List U8)
    (hk : out.consumed.val = x.length) (hev : out.event = none) (hstop : out.stop = none)
    (hfr : ∀ y, fr (some b) [] (specBytes (P ++ x.val.take out.consumed.val) ++ y) =
      fr (some b) (specBytes C0) (specBytes R ++ y))
    (hF : FrameAt b d R C0 C) : FrameEnd b server Done P C x out d := by
  have hc : contentOf x.val out = [] := by simp [contentOf, hev]
  refine ⟨⟨hk.le, by simp [hev]⟩, fun h => by simp [stopped, hstop] at h, fun _ => ⟨by simp [took, hk], ⟨C0, R, hfr, ?_⟩,
    fun h => by simp [again, hev] at h, fun _ => hk⟩⟩
  rw [hc, List.append_nil]
  exact hF

/-- The octets of `x` a move takes after the `k` taken. -/
theorem fr_more_octets {P C0 R : List U8} {x : List U8} {k t : Nat}
    (hfr : ∀ y, fr (some b) [] (specBytes (P ++ x.take k) ++ y) =
      fr (some b) (specBytes C0) (specBytes R ++ y)) :
    ∀ y, fr (some b) [] (specBytes (P ++ x.take (k + t)) ++ y) =
      fr (some b) (specBytes C0) (specBytes (R ++ (x.drop k).take t) ++ y) := by
  intro y
  have := hfr (specBytes ((x.drop k).take t) ++ y)
  rw [take_take_drop, ← List.append_assoc, sb_append, List.append_assoc]
  rw [this, sb_append, List.append_assoc]

/-- The whole of `x`, once `k` octets are taken. -/
theorem fr_all_octets {P C0 R : List U8} {x : List U8} {k : Nat}
    (hfr : ∀ y, fr (some b) [] (specBytes (P ++ x.take k) ++ y) =
      fr (some b) (specBytes C0) (specBytes R ++ y)) (y : Bytes) :
    fr (some b) [] (specBytes (P ++ x) ++ y) =
      fr (some b) (specBytes C0) (specBytes R ++ (specBytes (x.drop k) ++ y)) := by
  rw [← hfr, ← List.append_assoc, ← sb_append, List.append_assoc, List.take_append_drop]

/-- No prefix of the octets the line reader has read and then refused is a
line. -/
theorem no_line_before {R : List U8} {l : Bytes} {k' : Nat} {g : Http1ChunkLineFacts.Spot}
    {cr : Bool} {v : Nat}
    (hinv : Http1ChunkLineFacts.Inv strictChoices (specBytes R) (.running g cr v))
    (hk : k' = l.length)
    (hb : ∀ j < k', ∀ w, ¬ Http1ChunkLineFacts.LineOk strictChoices (specBytes R ++ l.take j) w) :
    ∀ j < (specBytes R ++ l).length, ∀ w,
      ¬ Http1ChunkFrame.LineOk ((specBytes R ++ l).take j) w := by
  intro j hj w hl
  rw [List.take_append] at hl
  by_cases hjr : j ≤ (specBytes R).length
  · have h0 : j - (specBytes R).length = 0 := by omega
    rw [h0, List.take_zero, List.append_nil] at hl
    exact Http1ChunkLineFacts.inv_not_line hinv j w hl
  · have hR : (specBytes R).take j = specBytes R := List.take_of_length_le (by omega)
    rw [hR] at hl
    simp only [List.length_append] at hj
    exact hb (j - (specBytes R).length) (by omega) w hl

/-- The octets a move took, as all but the last and the last. -/
theorem last_split (x : List U8) (c k : Nat) (hk : 0 < k) (hl : k ≤ x.length - c) :
    ∃ u' z, (x.drop c).take k = u' ++ [z] := by
  have hne : (x.drop c).take k ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp only [List.length_take, List.length_drop, List.length_nil] at this
    omega
  exact ⟨_, _, (List.dropLast_append_getLast hne).symm⟩

theorem split_last (x : List U8) (c k : Nat) (i : Usize) {P u' : List U8} {z : U8} (hi : i.val = c + k)
    (hu : (x.drop c).take k = u' ++ [z]) :
    P ++ x = P ++ x.take c ++ u' ++ z :: x.drop i.val := by
  conv => lhs; rw [← List.take_append_drop i.val x]
  rw [hi, take_take_drop, hu]
  simp

theorem split_at_get (x : List U8) (k : Nat) (h : k < x.length) {P : List U8} :
    P ++ x = P ++ x.take k ++ x[k] :: x.drop (k + 1) := by
  conv => lhs; rw [← List.take_append_drop k x, drop_get x k h]
  simp

theorem arith_within {bud c m v : Nat} (hb : bud + c = m) (hle : v ≤ bud) : c + v ≤ m := by omega

theorem arith_over {bud c m v : Nat} (hb : bud + c = m) (hlt : bud < v) : c + v > m := by omega

theorem adv_size (server : Bool) (Done : List U8 → List U8 → List U8 → Step → Decoder HEAD LINES → Prop)
    (P C : List U8) (x : Slice U8) (d : Decoder HEAD LINES) (out : Step) (C0 R : List U8)
    (hk : out.consumed.val ≤ x.length) (hev : out.event = none) (hstop : out.stop = none)
    (hsv : d.server = server)
    (hfr : ∀ y, fr (some b) [] (specBytes (P ++ x.val.take out.consumed.val) ++ y) =
      fr (some b) (specBytes C0) (specBytes R ++ y))
    (hs : d.state = .ChunkSize) (hC : C = C0) (hb : d.budget.val + C0.length = b.maxContent)
    (g0 : Http1ChunkLineFacts.Spot) (cr0 : Bool) (v0 : Nat)
    (hrel : Http1ChunkLine.Rel strictChoices d.budget d.line (.running g0 cr0 v0))
    (hinv : Http1ChunkLineFacts.Inv strictChoices (specBytes R) (.running g0 cr0 v0)) :
    ∃ g d1 o1, http1.decoder.Decoder.advance d x out = ok (g, d1, o1) ∧
      MoveOk b server Done P C x d out g d1 o1 := by
  subst hC
  rw [Http1BridgeDecoder.advance_chunk_size d x out hs]
  obtain ⟨hpast, hin⟩ := Http1BridgeDecoder.chunk_size_spec d x out strictChoices g0 cr0 v0 hrel
  by_cases hkl : out.consumed.val < x.length
  · obtain ⟨k, a, cl, i, r, hcall, hk0, hkle, hi, hafeed, hrel', hss⟩ := hin hkl
    obtain ⟨g, d1, o1⟩ := r
    refine ⟨g, d1, o1, hcall, ?_⟩
    have htr := Http1ChunkLineFacts.trace hinv (specBytes ((x.val.drop out.consumed.val).take k))
    rw [hafeed] at htr
    have hfr' := fr_more_octets b (t := k) hfr
    rw [← hi] at hfr'
    have hlt : out.consumed.val < ({ out with consumed := i } : Step).consumed.val := by
      show out.consumed.val < i.val
      omega
    have hle' : ({ out with consumed := i } : Step).consumed.val ≤ x.length := by
      show i.val ≤ x.length
      omega
    cases a with
    | running g' cr' v' =>
      simp only [Http1BridgeDecoder.SizeStep, Prod.mk.injEq] at hss
      obtain ⟨rfl, rfl, rfl⟩ := hss
      obtain ⟨-, hinv'⟩ := htr
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨hlt, hle', hev, hstop,
        Or.inl ⟨C, R ++ (x.val.drop out.consumed.val).take k, hfr', Or.inl ⟨hs, rfl, hb, g', cr',
          v', hrel', by rw [sb_append]; exact hinv'⟩⟩⟩, nofun⟩
    | failed =>
      simp only [Http1BridgeDecoder.SizeStep, Prod.mk.injEq] at hss
      obtain ⟨rfl, rfl, rfl⟩ := hss
      obtain ⟨k', hk'0, hk'l, hdrop, hvp, hnv, hbefore⟩ := htr
      have hk' : k' = (specBytes ((x.val.drop out.consumed.val).take k)).length := by
        have := congrArg List.length hdrop
        simp only [List.length_nil, List.length_drop] at this
        omega
      have htk : (specBytes ((x.val.drop out.consumed.val).take k)).take k' =
          specBytes ((x.val.drop out.consumed.val).take k) := List.take_of_length_le (by omega)
      rw [htk] at hnv
      have hnol := no_line_before hinv hk' hbefore
      have hbr := Http1ChunkFrame.broken_of_not_viable (some b) (specBytes C) hnol hnv
      obtain ⟨u', z, hu⟩ := last_split x.val out.consumed.val k hk0 (by simp [Slice.length] at hkle ⊢; omega)
      rw [hu, sb_append] at hvp hk' hnol hbr
      have hvp' : Http1ChunkFrame.Viable (specBytes R ++ specBytes u') := by
        have e1 : (specBytes u' ++ specBytes [z]).take (k' - 1) = specBytes u' := by
          rw [hk']; simp
        rw [e1] at hvp
        exact hvp
      have hlf : bLF ∉ specBytes R ++ specBytes u' := by
        apply no_lf_of_viable hvp'
        intro j hj w hl
        apply hnol j (by simp at hj ⊢; omega) w
        rw [← List.append_assoc, List.take_append_of_le_length (by simpa using hj)]
        exact hl
      have h1 : fr (some b) [] (specBytes (P ++ x.val.take out.consumed.val ++ u')) =
          .more (specBytes C) := by
        rw [sb_append, ← List.append_nil (specBytes u'), hfr, List.append_nil]
        exact Http1ChunkFrame.more_of_viable _ _ hvp' hlf
      have h2 : fr (some b) [] (specBytes (P ++ x.val.take out.consumed.val ++ u' ++ [z])) =
          .broken (specBytes C) .badChunked := by
        rw [List.append_assoc, sb_append, ← List.append_nil (specBytes (u' ++ [z])), hfr,
          List.append_nil, sb_append]
        exact hbr
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, nofun, fun _ =>
        ⟨⟨hle', by simp⟩, fun _ => ⟨rfl, Or.inl ⟨.BadChunked, rfl,
        settles_of_fr b server (split_last x.val out.consumed.val k i hi hu) h1 h2⟩⟩,
        fun h => by simp [stopped] at h⟩⟩
    | done v =>
      obtain ⟨k', hk'l, hdrop, hline, -⟩ := htr
      have hk' : k' = (specBytes ((x.val.drop out.consumed.val).take k)).length := by
        have := congrArg List.length hdrop
        simp only [List.length_nil, List.length_drop] at this
        omega
      have htk : (specBytes ((x.val.drop out.consumed.val).take k)).take k' =
          specBytes ((x.val.drop out.consumed.val).take k) := List.take_of_length_le (by omega)
      rw [htk] at hline
      obtain ⟨m, e, hS, hm, hp⟩ := Http1ChunkFrame.lineOk_strict hline
      have hRm : ∀ z, specBytes (R ++ (x.val.drop out.consumed.val).take k) ++ z =
          m ++ bCR :: bLF :: z := by
        intro z; rw [sb_append, hS]; simp
      obtain ⟨h0, hmid, hbig⟩ := hss
      by_cases hv0 : v = 0
      · subst hv0
        obtain ⟨S, hS', hr⟩ := h0 rfl
        simp only [Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl, rfl⟩ := hr
        refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨hlt, hle', hev, hstop,
          Or.inr ⟨⟨rfl, hS', rfl, by simp, by simp, rfl⟩, fun y => ?_⟩⟩, nofun⟩
        rw [hfr', hRm, fr_last (some b) _ hm hp]
      · by_cases hle : v ≤ d.budget.val
        · obtain ⟨size, hsz, hr⟩ := hmid (by omega) hle
          simp only [Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl, rfl⟩ := hr
          have hbud : (core.num.U64.wrapping_sub d.budget size).val = d.budget.val - v := by
            rw [Http1BridgeDecoder.u64_wsub_val _ _ (by omega), hsz]
          have h1 : C.length + v ≤ b.maxContent := arith_within hb hle
          have h2 : (core.num.U64.wrapping_sub d.budget size).val + C.length + v = b.maxContent := by
            rw [hbud]; omega
          have h3 : specBytes (R ++ (x.val.drop out.consumed.val).take k) =
              m ++ bCR :: bLF :: specBytes [] := by
            rw [← List.append_nil (specBytes _), hRm]; rfl
          have h4 : ([] : List U8).length + size.val = v := by simp [hsz]
          have h5 : 0 < size.val := by rw [hsz]; exact Nat.pos_of_ne_zero hv0
          refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨hlt, hle', hev, hstop,
            Or.inl ⟨C, R ++ (x.val.drop out.consumed.val).take k, hfr',
              Or.inr ⟨m, [], v, e, hm, hp, hv0, h1, h2, (List.append_nil C).symm,
                Or.inl ⟨size, rfl, h5, h4, h3⟩⟩⟩⟩, nofun⟩
        · have hover : over (some b) (specBytes C).length v = true := by
            simp only [over, sb_length, decide_eq_true_eq]
            exact arith_over hb (Nat.lt_of_not_le hle)
          obtain ⟨u', z, hu⟩ := last_split x.val out.consumed.val k hk0
            (by simp [Slice.length] at hkle ⊢; omega)
          have hS2 : specBytes R ++ specBytes u' ++ [specByte z] = m ++ [bCR] ++ [bLF] := by
            have := hS
            rw [hu] at this
            simpa using this
          obtain ⟨hS3, hz3⟩ := List.append_inj' hS2 rfl
          have h1 : fr (some b) [] (specBytes (P ++ x.val.take out.consumed.val ++ u')) =
              .more (specBytes C) := by
            rw [sb_append, ← List.append_nil (specBytes u'), hfr, List.append_nil, hS3,
              fr_unfcr (some b) _ hm, hp]
            rfl
          have h2 : fr (some b) [] (specBytes (P ++ x.val.take out.consumed.val ++ u' ++ [z])) =
              .broken (specBytes C) .contentTooLarge := by
            rw [List.append_assoc, sb_append, ← List.append_nil (specBytes (u' ++ [z])), hfr,
              List.append_nil, ← hu, ← sb_append, ← List.append_nil (specBytes (R ++ _)), hRm,
              fr_over (some b) _ hm hp hv0 hover]
          have hbr : Settles b server P x.val C .contentTooLarge :=
            settles_of_fr b server (split_last x.val out.consumed.val k i hi hu) h1 h2
          obtain ⟨hsrv, hcli⟩ := hbig (Nat.lt_of_not_le hle)
          cases hsd : d.server with
          | true =>
            have hr := hsrv hsd
            simp only [Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl, rfl⟩ := hr
            exact ⟨⟨rfl, rfl, rfl, rfl⟩, nofun, fun _ =>
              ⟨⟨hle', by simp⟩, fun _ => ⟨rfl, Or.inl ⟨.ContentTooLarge, rfl, hbr⟩⟩,
              fun h => by simp [stopped] at h⟩⟩
          | false =>
            have hr := hcli hsd
            simp only [Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl, rfl⟩ := hr
            exact ⟨⟨rfl, rfl, rfl, rfl⟩, nofun, fun _ =>
              ⟨⟨hle', by simp [hev]⟩, fun _ => ⟨rfl, Or.inr (Or.inl ⟨by rw [← hsv, hsd],
              hev, .contentTooLarge, Or.inl rfl, hbr⟩)⟩, fun h => by simp [stopped] at h⟩⟩
  · have hke : out.consumed.val = x.length := by omega
    rw [hpast hke.symm]
    exact ⟨false, d, out, rfl, ⟨rfl, rfl, rfl, rfl⟩, nofun, fun _ =>
      end_past b server Done P C x d out C R hke hev hstop hfr
        (Or.inl ⟨hs, rfl, hb, g0, cr0, v0, hrel, hinv⟩)⟩

/-- The data state's facts, named once. -/
structure DataAt (C0 C D : List U8) (m : Bytes) (size : Nat) (e : List ChunkExt) (bud : Nat) : Prop where
  hm : Clean m
  hp : parseChunkLine m = some (size, e)
  hz : size ≠ 0
  hle : C0.length + size ≤ b.maxContent
  hbud : bud + C0.length + size = b.maxContent
  hC : C = C0 ++ D

theorem DataAt.over_false {C0 C D : List U8} {m : Bytes} {size : Nat} {e : List ChunkExt} {bud : Nat}
    (h : DataAt b C0 C D m size e bud) : over (some b) (specBytes C0).length size = false := by
  have := h.hle
  simp only [over, sb_length, decide_eq_false_iff_not, Nat.not_lt]
  omega

theorem adv_data (server : Bool) (Done : List U8 → List U8 → List U8 → Step → Decoder HEAD LINES → Prop)
    (P C : List U8) (x : Slice U8) (d : Decoder HEAD LINES) (out : Step) (C0 R : List U8)
    (hk : out.consumed.val ≤ x.length) (hev : out.event = none) (hstop : out.stop = none)
    (hfr : ∀ y, fr (some b) [] (specBytes (P ++ x.val.take out.consumed.val) ++ y) =
      fr (some b) (specBytes C0) (specBytes R ++ y))
    (m : Bytes) (D : List U8) (size : Nat) (e : List ChunkExt)
    (hA : DataAt b C0 C D m size e d.budget.val)
    (left : U64) (hs : d.state = .ChunkData left) (hl : 0 < left.val) (hD : D.length + left.val = size)
    (hR : specBytes R = m ++ bCR :: bLF :: specBytes D) :
    ∃ g d1 o1, http1.decoder.Decoder.advance d x out = ok (g, d1, o1) ∧
      MoveOk b server Done P C x d out g d1 o1 := by
  obtain ⟨left', out', ha, h1, h2, h3⟩ := Http1BridgeDecoder.advance_chunk_data d x out left hs hk
  refine ⟨false, _, out', ha, ⟨rfl, rfl, rfl, rfl⟩, nofun, fun _ => ?_⟩
  unfold Http1BridgeDecoder.takes at h1 h2 h3
  by_cases ht : min (x.length - out.consumed.val) left.val = 0
  · have ho := h2 ht
    rw [ho]
    have hke : out.consumed.val = x.length := by omega
    have hl' : left'.val ≠ 0 := by omega
    apply end_past b server Done P C x _ out C0 R hke hev hstop hfr
    refine Or.inr ⟨m, D, size, e, hA.hm, hA.hp, hA.hz, hA.hle, hA.hbud, hA.hC,
      Or.inl ⟨left', by simp [hl'], by omega, by omega, hR⟩⟩
  · obtain ⟨hc, ho⟩ := h3 ht
    set t := min (x.length - out.consumed.val) left.val with ht_def
    have hev' : out'.event = some (.Content { start := out.consumed, «end» := out'.consumed }) := by
      rw [ho]
    have hstop' : out'.stop = none := by rw [ho]; exact hstop
    have hcont : contentOf x.val out' = (x.val.drop out.consumed.val).take t :=
      contentOf_content x.val out' _ _ out.consumed.val t rfl hc hev'
    have hfr' := fr_more_octets b (t := t) hfr
    rw [← hc] at hfr'
    have hTl : ((x.val.drop out.consumed.val).take t).length = t := by
      simp only [List.length_take, List.length_drop]
      simp only [Slice.length] at ht_def
      omega
    have inside : out'.consumed.val ≤ x.length := by omega
    have within : Within x out' := by
      refine ⟨inside, fun span event => ?_⟩
      rw [hev'] at event
      cases event
      exact ⟨hk, inside⟩
    refine ⟨within, fun h => by simp [stopped, hstop'] at h, fun _ => ⟨?_, ⟨C0, _, hfr', ?_⟩,
      fun _ => by simp only [took, hc]; omega, fun h => by simp [again, hev'] at h⟩⟩
    · simp only [took, hc]; omega
    · rw [hcont]
      have hR' : specBytes (R ++ (x.val.drop out.consumed.val).take t) =
          m ++ bCR :: bLF :: specBytes (D ++ (x.val.drop out.consumed.val).take t) := by
        simp [hR]
      refine Or.inr ⟨m, D ++ (x.val.drop out.consumed.val).take t, size, e, hA.hm, hA.hp, hA.hz,
        hA.hle, hA.hbud, by rw [hA.hC, List.append_assoc], ?_⟩
      by_cases hl0 : left'.val = 0
      · refine Or.inr (Or.inl ⟨by simp [hl0], ?_, hR'⟩)
        simp only [List.length_append, hTl]
        omega
      · refine Or.inl ⟨left', by simp [hl0], by omega, ?_, hR'⟩
        simp only [List.length_append, hTl]
        omega

/-- The next octet of the call. -/
theorem take_one_drop (x : List U8) (k : Nat) (h : k < x.length) :
    (x.drop k).take 1 = [x[k]] := by
  rw [drop_get x k h]
  rfl

theorem adv_cr (server : Bool) (Done : List U8 → List U8 → List U8 → Step → Decoder HEAD LINES → Prop)
    (P C : List U8) (x : Slice U8) (d : Decoder HEAD LINES) (out : Step) (C0 R : List U8)
    (hk : out.consumed.val ≤ x.length) (hev : out.event = none) (hstop : out.stop = none)
    (hfr : ∀ y, fr (some b) [] (specBytes (P ++ x.val.take out.consumed.val) ++ y) =
      fr (some b) (specBytes C0) (specBytes R ++ y))
    (m : Bytes) (D : List U8) (size : Nat) (e : List ChunkExt)
    (hA : DataAt b C0 C D m size e d.budget.val)
    (hs : d.state = .ChunkEnd false) (hD : D.length = size)
    (hR : specBytes R = m ++ bCR :: bLF :: specBytes D) :
    ∃ g d1 o1, http1.decoder.Decoder.advance d x out = ok (g, d1, o1) ∧
      MoveOk b server Done P C x d out g d1 o1 := by
  rw [Http1BridgeDecoder.advance_chunk_end d x out false hs]
  have hFA : FrameAt b d R C0 C := Or.inr ⟨m, D, size, e, hA.hm, hA.hp, hA.hz, hA.hle, hA.hbud,
    hA.hC, Or.inr (Or.inl ⟨hs, hD, hR⟩)⟩
  by_cases hin : out.consumed.val < x.length
  · rw [Http1BridgeDecoder.chunk_end_cr d x out hin]
    have hsucc := Http1BridgeDecoder.consumed_succ x out hin
    have hfr1 := fr_more_octets b (t := 1) hfr
    rw [take_one_drop _ _ hin, ← hsucc] at hfr1
    by_cases hcr : specByte (x.val[out.consumed.val]'hin) = bCR
    · rw [ite_eq_left hcr]
      have hlt1 : out.consumed.val < (core.num.Usize.wrapping_add out.consumed 1#usize).val := by
        rw [hsucc]; omega
      have hle1 : (core.num.Usize.wrapping_add out.consumed 1#usize).val ≤ x.length := by
        rw [hsucc]; omega
      refine ⟨true, _, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨hlt1, hle1,
        hev, hstop, Or.inl ⟨C0, _, hfr1, Or.inr ⟨m, D, size, e, hA.hm, hA.hp, hA.hz, hA.hle,
          hA.hbud, hA.hC, Or.inr (Or.inr ⟨rfl, hD, by simp [hR, hcr]⟩)⟩⟩⟩, nofun⟩
    · rw [ite_eq_right hcr]
      have h2 : fr (some b) [] (specBytes (P ++ x.val.take out.consumed.val ++
          [x.val[out.consumed.val]'hin])) = .broken (specBytes C) .badChunked := by
        rw [sb_append, hfr, hR, hA.hC, sb_append, sb_cons, sb_nil]
        have := fr_cr (some b) (specBytes C0) hA.hm hA.hp hA.hz (hA.over_false b) (d := specBytes D)
          (by simp [hD]) (specByte (x.val[out.consumed.val]'hin))
        rw [ite_eq_right (by simpa using hcr)] at this
        simpa using this
      refine ⟨false, _, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, nofun, fun _ =>
        ⟨⟨hk, by simp⟩, fun _ => ⟨rfl, Or.inl ⟨.BadChunked, rfl,
        settles_of_fr b server (split_at_get x.val out.consumed.val hin)
          (by rw [← List.append_nil (specBytes _), hfr, List.append_nil]; exact frame_more b hFA)
          h2⟩⟩, fun h => by simp [stopped] at h⟩⟩
  · have hke : out.consumed.val = x.length := by omega
    rw [Http1BridgeDecoder.chunk_end_past d x out false (by omega)]
    exact ⟨false, d, out, rfl, ⟨rfl, rfl, rfl, rfl⟩, nofun, fun _ =>
      end_past b server Done P C x d out C0 R hke hev hstop hfr hFA⟩

theorem adv_lf (server : Bool) (Done : List U8 → List U8 → List U8 → Step → Decoder HEAD LINES → Prop)
    (P C : List U8) (x : Slice U8) (d : Decoder HEAD LINES) (out : Step) (C0 R : List U8)
    (hk : out.consumed.val ≤ x.length) (hev : out.event = none) (hstop : out.stop = none)
    (hfr : ∀ y, fr (some b) [] (specBytes (P ++ x.val.take out.consumed.val) ++ y) =
      fr (some b) (specBytes C0) (specBytes R ++ y))
    (m : Bytes) (D : List U8) (size : Nat) (e : List ChunkExt)
    (hA : DataAt b C0 C D m size e d.budget.val)
    (hs : d.state = .ChunkEnd true) (hD : D.length = size)
    (hR : specBytes R = m ++ bCR :: bLF :: (specBytes D ++ [bCR])) :
    ∃ g d1 o1, http1.decoder.Decoder.advance d x out = ok (g, d1, o1) ∧
      MoveOk b server Done P C x d out g d1 o1 := by
  rw [Http1BridgeDecoder.advance_chunk_end d x out true hs]
  have hFA : FrameAt b d R C0 C := Or.inr ⟨m, D, size, e, hA.hm, hA.hp, hA.hz, hA.hle, hA.hbud,
    hA.hC, Or.inr (Or.inr ⟨hs, hD, hR⟩)⟩
  by_cases hin : out.consumed.val < x.length
  · obtain ⟨cl, hcl, hce⟩ := Http1BridgeDecoder.chunk_end_lf d x out hin
    rw [hce]
    have hsucc := Http1BridgeDecoder.consumed_succ x out hin
    have hfr1 := fr_more_octets b (t := 1) hfr
    rw [take_one_drop _ _ hin, ← hsucc] at hfr1
    by_cases hlf : specByte (x.val[out.consumed.val]'hin) = bLF
    · rw [ite_eq_left hlf]
      obtain ⟨st, hst, hrel⟩ := Http1ChunkLine.new_spec strictChoices d.budget false rfl
      rw [hcl] at hst
      have hst' : cl = st := by simpa using hst
      subst hst'
      have hnext : ∀ y, fr (some b) []
          (specBytes (P ++ x.val.take (core.num.Usize.wrapping_add out.consumed 1#usize).val) ++ y) =
          fr (some b) (specBytes (C0 ++ D)) (specBytes [] ++ y) := by
        intro y
        rw [hfr1, sb_append, hR]
        simp only [sb_cons, sb_nil, hlf, List.append_assoc, List.cons_append, List.nil_append]
        rw [fr_chunk (some b) (specBytes C0) hA.hm hA.hp hA.hz (hA.over_false b) (d := specBytes D)
          (by simp [hD]), sb_append]
      have hlt1 : out.consumed.val < (core.num.Usize.wrapping_add out.consumed 1#usize).val := by
        rw [hsucc]; omega
      have hle1 : (core.num.Usize.wrapping_add out.consumed 1#usize).val ≤ x.length := by
        rw [hsucc]; omega
      refine ⟨true, _, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨hlt1, hle1, hev, hstop,
        Or.inl ⟨C0 ++ D, [], hnext, Or.inl ⟨rfl, hA.hC, ?_, _, _, _, hrel,
          Http1ChunkLineFacts.inv_init strictChoices⟩⟩⟩, nofun⟩
      have := hA.hbud
      simp only [List.length_append]
      omega
    · rw [ite_eq_right hlf]
      have h2 : fr (some b) [] (specBytes (P ++ x.val.take out.consumed.val ++
          [x.val[out.consumed.val]'hin])) = .broken (specBytes C) .badChunked := by
        rw [sb_append, hfr, hR, hA.hC, sb_append, sb_cons, sb_nil]
        simp only [List.append_assoc, List.cons_append]
        have hxy : (bCR == bCR && specByte (x.val[out.consumed.val]'hin) == bLF) = false := by
          simp [hlf]
        exact fr_bad_end (some b) (specBytes C0) hA.hm hA.hp hA.hz (hA.over_false b)
          (d := specBytes D) (by simp [hD]) hxy []
      refine ⟨false, _, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, nofun, fun _ =>
        ⟨⟨hk, by simp⟩, fun _ => ⟨rfl, Or.inl ⟨.BadChunked, rfl,
        settles_of_fr b server (split_at_get x.val out.consumed.val hin)
          (by rw [← List.append_nil (specBytes _), hfr, List.append_nil]; exact frame_more b hFA)
          h2⟩⟩, fun h => by simp [stopped] at h⟩⟩
  · have hke : out.consumed.val = x.length := by omega
    rw [Http1BridgeDecoder.chunk_end_past d x out true (by omega)]
    exact ⟨false, d, out, rfl, ⟨rfl, rfl, rfl, rfl⟩, nofun, fun _ =>
      end_past b server Done P C x d out C0 R hke hev hstop hfr hFA⟩

/-- One move of `step` in the chunks. -/
theorem frame_adv (server : Bool) (Done : List U8 → List U8 → List U8 → Step → Decoder HEAD LINES → Prop)
    (P C : List U8) (x : Slice U8) (d : Decoder HEAD LINES) (out : Step) (C0 R : List U8)
    (hk : out.consumed.val ≤ x.length) (hev : out.event = none) (hstop : out.stop = none)
    (hsv : d.server = server)
    (hfr : ∀ y, fr (some b) [] (specBytes (P ++ x.val.take out.consumed.val) ++ y) =
      fr (some b) (specBytes C0) (specBytes R ++ y))
    (hF : FrameAt b d R C0 C) :
    ∃ g d1 o1, http1.decoder.Decoder.advance d x out = ok (g, d1, o1) ∧
      MoveOk b server Done P C x d out g d1 o1 := by
  rcases hF with ⟨hs, hC, hb, g0, cr0, v0, hrel, hinv⟩ |
    ⟨m, D, size, e, hm, hp, hz, hle, hbud, hC, hst⟩
  · exact adv_size b server Done P C x d out C0 R hk hev hstop hsv hfr hs hC hb g0 cr0 v0 hrel hinv
  · have hA : DataAt b C0 C D m size e d.budget.val := ⟨hm, hp, hz, hle, hbud, hC⟩
    rcases hst with ⟨left, hs, hl, hD, hR⟩ | ⟨hs, hD, hR⟩ | ⟨hs, hD, hR⟩
    · exact adv_data b server Done P C x d out C0 R hk hev hstop hfr m D size e hA left hs hl hD hR
    · exact adv_cr b server Done P C x d out C0 R hk hev hstop hfr m D size e hA hs hD hR
    · exact adv_lf b server Done P C x d out C0 R hk hev hstop hfr m D size e hA hs hD hR

end Http1DecoderChunks
