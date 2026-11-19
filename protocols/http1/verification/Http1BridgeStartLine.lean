import Http1BridgeUriHost4
import Http1BridgeStartVersion

/-! # Bridge: what `start::request_line` computes

`requestLineM` reads spec octets the way `start::request_line` reads a line:
the method is the leading token run, then SP, the request-target as
`requestTargetM` reads it, and SP and an HTTP-version that end the line.
When the target or the version is not there, the words still bound the
target: it runs to the next SP. `Http1BridgeStartLineSpec` shows the
translated function is this one; `Http1BridgeStartLineRef` ties it to
`parseRequestLine` and `parseRequestWords`. -/

open Aeneas Aeneas.Std
open Http1Spec Http1Spec.Ref

namespace Http1Bridge

set_option autoImplicit false

/-- What `start::RequestLine` holds, with positions as numbers. -/
structure RLM where
  words : Bool
  valid : Bool
  methodEnd : Nat
  targetStart : Nat
  targetEnd : Nat
  version : Http1Spec.Version
  target : TgtM

/-- A translated `start::RequestLine` as numbers. -/
def ofRequestLine (r : fictionet_proto_http1.http1.start.RequestLine) : RLM :=
  ⟨r.words, r.valid, r.method_end.val, r.target_start.val, r.target_end.val,
    viewVersion r.version, ofTarget r.target⟩

/-- `usize::wrapping_add` on a position, as a number. -/
def wrapPos (n : Nat) : Nat := n % (Usize.max + 1)

/-- A line that is not a valid request-line: the target runs from `ts` to
`te`, and `w` and `v` are what the words read. -/
def badLine (me ts te : Nat) (w : Bool) (v : Http1Spec.Version) : RLM :=
  ⟨w, false, me, ts, te, v, plainM .Origin ts⟩

/-- The words of a line that is not a valid request-line, the target read up
to `stop`: it runs on to the next SP, and SP and an HTTP-version must end the
line after it. -/
def wordsFrom (s : Http1Spec.Bytes) (noCr : Bool) (me stop : Nat) : RLM :=
  let e := stop + ((s.drop stop).takeWhile (· != bSP)).length
  if e = me + 1 then badLine me (me + 1) e false http11
  else
    match tailVersion (s.drop e) with
    | none => badLine me (me + 1) e false http11
    | some v => badLine me (me + 1) e noCr v

/-- `start::request_line`. -/
def requestLineM (s : Http1Spec.Bytes) (noCr : Bool) : RLM :=
  let me := (s.takeWhile isTchar).length
  if me = 0 ∨ s[me]? ≠ some bSP then
    badLine me (wrapPos (me + 1)) (wrapPos (me + 1)) false http11
  else
    let m := s.take me
    match requestTargetM (s.drop (me + 1)) (m == str "CONNECT") (m == str "OPTIONS") with
    | none => wordsFrom s noCr me (me + 1)
    | some t =>
      match tailVersion (s.drop (me + 1 + t.stop)) with
      | some v => ⟨true, true, me, me + 1, me + 1 + t.stop, v, t.shift (me + 1)⟩
      | none => wordsFrom s noCr me (me + 1 + t.stop)

end Http1Bridge
