import Http1BridgeHead

/-! # Bridge: `head.rs`, a whole response head

`response_head` on a response head the scanner read to its end, with its
obs-folds replaced (`unfold`), gives `ResponseAgrees` (RFC 9112 4, 5, 6.3,
9.3; RFC 9110 8.6): no head when the
status-line or the field lines do not read, the framing error when the
framing has one, no head when the length cannot be counted, and otherwise the
head with the body kind, the codings, and what follows it.
`response_head_whole` says so.

As in `Http1BridgeHead.lean`, what the other files read is taken in the
reference's words: the status-line (`start.rs`), the field section
(`field_section` with `field.rs` for each line, after `unfold`), the framing
(`framing_spec`), the Connection options (`field.rs`), and how many
Transfer-Encoding lines there are. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1Bridge.Head

/-- What follows a response of kind `k` once its body is over, as
`responseBody` says, without the octets after it. -/
def afterOf (ch : Choices) (sl : StatusLine) (fs : List Field) (k : BodyKind) : After :=
  match k with
  | .tunnel => if faultyFramingB sl fs then .close else .tunnel []
  | .switched => if faultyFramingB sl fs then .close else .switched []
  | .untilClose _ | .untilCloseOpaque => .close
  | _ => afterMessage ch sl fs []

/-- The largest length the client counts: a Content-Length is read into a
`u64` (RFC 9110 8.6: a recipient must not let a length overflow). A response
longer than this is given up on. -/
def countLimit : Nat := 2 ^ 64 - 1

/-- The body has a Content-Length the client cannot count. -/
def overCountB : BodyKind → Bool
  | .length n => decide (n > countLimit)
  | _ => false

/-- A translated response outcome and head, in the spec's words, for a
complete head with start-line `start` and field lines `fls`, to a request with
method `method`. -/
def ResponseAgrees (ch : Choices) (method start : Bytes) (fls : List Bytes)
    (res : core.result.Result Unit (Option http1.head.FramingError))
    (read : http1.head.ResponseHead) : Prop :=
  match parseStatusLine start, parseFieldsFold fls with
  | some sl, some fs =>
    match framingF ch ⟨false, method, sl.code, fs⟩ with
    | .error e => ∃ e', res = .Err (some e') ∧ framingErr e' = e
    | .ok kind =>
      if overCountB kind then res = .Err none
      else res = .Ok () ∧ KindAgrees read.kind kind ∧
        read.codings.val = (codingsOf kind).length ∧
        specVersion read.version = sl.version ∧ read.status.val = sl.code ∧
        read.after = afterShape (afterOf ch sl fs kind)
  | _, _ => res = .Err none

theorem lengthOver_countLimit (k : BodyKind) : lengthOver countLimit k = overCountB k := by
  cases k <;> rfl

/-- `bodiless` gives no body, a tunnel or a protocol switch, never a length. -/
theorem bodiless_kind (a : http1.head.Asked) (st : U16) (k : http1.head.BodyKind)
    (h : http1.head.bodiless a st = ok (some k)) : k = .None ∨ k = .Tunnel ∨ k = .Switched := by
  unfold http1.head.bodiless at h
  cases a <;> simp only [bind_ok] at h <;> split_ifs at h <;> simp only [ok.injEq,
    Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp

/-- `response_head` on a whole response head gives `ResponseAgrees` for
it. The hypotheses are what the other files read, in the spec's words:
* `status_line` reads the start-line `start` exactly when `parseStatusLine`
  does, with its version and code;
* `field_section` reads the field lines, after `unfold`, as `«section»`, every
  line a field line exactly when `parseFieldsFold` reads the lines `fls`;
* on a head that reads: `framing` agrees with `framingF` (`framing_spec`, with
  the largest count `countLimit`), the Connection options are `hasConnOptB`'s,
  and the section has a Transfer-Encoding line exactly when the fields do;
* `upgrade` returns at the section's first Upgrade line. -/
theorem response_head_whole (ch : Choices) (hk : ch.honorKeepAlive = true)
    (understood : TransferCoding → Bool)
    (bytes : Slice U8) (lines : http1.lines.Scanner) (rows : Slice http1.lines.Row)
    (count : Usize) (m : Slice U8) (asked : http1.head.Asked) (read : http1.head.ResponseHead)
    (start : Bytes) (fls : List Bytes) (first : Slice U8) (o : Option http1.start.StatusLine)
    («section» : http1.head.Section) (rows1 : Slice http1.lines.Row)
    (hask : http1.head.asked m = ok asked)
    (hfirst : http1.class.part bytes (UScalar.cast .Usize lines.start.start)
      (UScalar.cast .Usize lines.start.end) = ok first)
    (hsl : http1.start.status_line first lines.start.clean = ok o)
    (hslv : o.isSome = (parseStatusLine start).isSome)
    (hsla : ∀ line sl, o = some line → parseStatusLine start = some sl →
      specVersion line.version = sl.version ∧ line.code.val = sl.code)
    (hsec : http1.head.field_section bytes rows count = ok («section», rows1))
    (hfields : (!(«section».bad || «section».ws_colon || «section».continuation)) =
      (parseFieldsFold fls).isSome)
    (hframing : ∀ fs, parseFieldsFold fls = some fs →
      ∃ framed, http1.head.framing bytes rows1 «section» false false core.num.U64.MAX =
        ok framed ∧ FramedAgrees countLimit understood framed fs
          (framingF ch ⟨false, [], 200, fs⟩))
    (hconn : ∃ ci opt, http1.head.first_of «section» http1.field.CONNECTION = ok ci ∧
      http1.field.connection bytes rows1 ci false = ok opt ∧
      ∀ fs, parseFieldsFold fls = some fs →
        opt.close = hasConnOptB fs (str "close") ∧
        opt.keep_alive = hasConnOptB fs (str "keep-alive"))
    (hte : ∃ ln, http1.head.lines_of «section» http1.field.TRANSFER_ENCODING = ok ln ∧
      ∀ fs, parseFieldsFold fls = some fs →
        (ln != 0#usize) = decide (countOf fs (str "Transfer-Encoding") > 0))
    (hupg : ∃ ui b, http1.head.first_of «section» http1.field.UPGRADE = ok ui ∧
      http1.field.upgrade bytes rows1 ui = ok b) :
    ∃ res rows' read', http1.head.response_head bytes lines rows count asked read =
        ok (res, rows', read') ∧ ResponseAgrees ch (sb m) start fls res read' := by
  obtain ⟨ci, opt, hci, hopt, hoptA⟩ := hconn
  obtain ⟨ln, hln, hlnA⟩ := hte
  unfold http1.head.response_head
  simp only [lift, bind_ok, hfirst, hsl]
  cases hp : parseStatusLine start with
  | none =>
    have ho : o = none := by cases o <;> simp_all
    subst ho
    exact ⟨_, _, _, rfl, by simp [ResponseAgrees, hp]⟩
  | some sl =>
    obtain ⟨line, ho⟩ : ∃ line, o = some line := by cases o <;> simp_all
    subst ho
    obtain ⟨hver, hcode⟩ := hsla line sl rfl hp
    simp only [hsec, bind_ok, Aeneas.Std.uncurry_apply_pair]
    unfold ResponseAgrees
    rw [hp]
    cases hq : parseFieldsFold fls with
    | none =>
      have hb : («section».bad || «section».ws_colon || «section».continuation) = true := by
        revert hfields; rw [hq]
        generalize («section».bad || «section».ws_colon || «section».continuation) = x
        cases x <;> simp
      simp only [hb, ↓reduceIte]
      exact ⟨_, _, _, rfl, by simp⟩
    | some fs =>
      have hb : («section».bad || «section».ws_colon || «section».continuation) = false := by
        revert hfields; rw [hq]
        generalize («section».bad || «section».ws_colon || «section».continuation) = x
        cases x <;> simp
      obtain ⟨hclose, hka⟩ := hoptA fs hq
      have hps := persists_spec ch hk opt line.version fs hclose hka
      simp only [hb, Bool.false_eq_true, ↓reduceIte, http1.head.span, hln, is_10_eq, hci, hopt,
        hps, bind_ok]
      obtain ⟨ui, b1, hui, hb1⟩ := hupg
      rw [first_of_spec] at hui
      simp only [ok.injEq] at hui
      subst hui
      rw [first_of_spec]
      simp only [bind_ok]
      rw [hb1]
      simp only [bind_ok]
      have hfaulty : ((specVersion line.version == http10) && (ln != 0#usize)) =
          faultyFramingB sl fs := by
        rw [hver, hlnA fs hq]; rfl
      rw [hfaulty, hver]
      obtain ⟨a, ha, hcase⟩ := bodiless_spec ch m line.code fs
      rw [ha] at hask
      simp only [ok.injEq] at hask
      subst hask
      rw [hcode] at hcase
      rcases hcase with ⟨k, k', hbk, hfk, hkk⟩ | ⟨hbn, hfn⟩
      · rw [hbk]
        simp only [follows_spec ch sl fs k k' hkk, bind_ok, hfk]
        rcases bodiless_kind a line.code k hbk with h | h | h <;> subst h <;>
          cases k' <;> simp only [KindAgrees] at hkk <;>
          exact ⟨_, _, _, rfl, by simp [overCountB, KindAgrees, codingsOf, afterOf,
            http1.head.ResponseHead.EMPTY, hver, hcode]⟩
      · rw [hbn, hfn]
        simp only [bind_ok]
        obtain ⟨framed, hfr, hfa⟩ := hframing fs hq
        rw [hfr]
        simp only [bind_ok]
        have hk0 := hfa.kind
        have hx := hfa.exceeds
        generalize framingF ch ⟨false, [], 200, fs⟩ = fr at hfa hk0 hx ⊢
        cases fr with
        | error e =>
          cases hk : framed.kind with
          | Ok kind => rw [hk] at hk0; simp [KindResultAgrees] at hk0
          | Err e' =>
            rw [hk] at hk0
            simp only [KindResultAgrees] at hk0
            simp only at hx
            simp only [hx, Bool.false_eq_true, ↓reduceIte]
            exact ⟨_, _, _, rfl, e', rfl, hk0⟩
        | ok kd =>
          simp only [lengthOver_countLimit] at hx
          cases hov : overCountB kd with
          | true =>
            rw [hov] at hx
            simp only [hx, ↓reduceIte]
            exact ⟨_, _, _, rfl, by simp [hov]⟩
          | false =>
            rw [hov] at hx
            rw [hx] at hk0
            simp only [Bool.false_eq_true, ↓reduceIte, hx, hov]
            cases hk : framed.kind with
            | Err e' => rw [hk] at hk0; simp [KindResultAgrees] at hk0
            | Ok kind =>
              rw [hk] at hk0
              simp only [KindResultAgrees] at hk0
              simp only [follows_spec ch sl fs kind kd hk0, bind_ok]
              exact ⟨_, _, _, rfl, rfl, hk0, hfa.codings kd rfl, hver, hcode, by cases kd <;> rfl⟩

#print axioms lengthOver_countLimit
#print axioms bodiless_kind
#print axioms response_head_whole

end Http1Bridge.Head
