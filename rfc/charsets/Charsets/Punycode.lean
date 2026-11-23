/-!
# Punycode (RFC 3492)

RFC 9549 2.3 (the text that replaces RFC 5280 7.2) defines the A-label as
RFC 5891 4.4 does. RFC 5891 4.4: “The A-label is the encoding of the
U-label according to the Punycode algorithm [RFC3492] with the ACE prefix
"xn--" added at the beginning of the string”. RFC 5891 4.4 adds: “This
document does not update or alter the Punycode algorithm specified in RFC
3492 in any way.”

This file states the Bootstring parameters of Punycode (RFC 3492 5), the bias
adaptation function (6.1), the decoding procedure (6.2), the encoding
procedure (6.3) and their overflow failures (6.4), and checks them on sample
strings of 7.1.

| RFC 3492 section | Rule | Stated by |
| --- | --- | --- |
| 5 | base 36, tmin 1, tmax 26, skew 38, damp 700, initial_bias 72, initial_n 128 | `base`, `tmin`, `tmax`, `skew`, `damp`, `initialBias`, `initialN` |
| 5 | basic code points 0..7F, delimiter U+002D, digit values | `IsBasic`, `delimiter`, `digitValue` |
| 5 | a decoder MUST recognize both letter cases | `digitValue` |
| 5 | an encoder SHOULD output only one case (unless it uses mixed-case annotation) | `digitCode` (lowercase only) |
| 6.1 | adapt(delta, numpoints, firsttime) | `adapt` |
| 6.2 | decoding, failing on non-basic code points before the last delimiter, end of input, a non-digit, overflow | `decode` |
| 6.3 | encoding, failing on overflow | `encode` |
| 6.4 | overflow is judged against the largest representable integer `maxint` | the `maxint` argument of `encode` and `decode` |
| 7.1 | sample strings (A), (B), (I), (L), (S) | `sample_A`, `sample_B`, `sample_I`, `sample_L`, `sample_S` |

Choices the RFC leaves, and how they are taken here:

* The braces of 6.2 and 6.3 mark statements that "can be omitted" for
  Punycode's parameters. They are omitted: `threshold` clamps without the
  "+ tmin", and neither procedure tests for basic code points below
  `initialN`, which cannot occur with code points that are natural numbers.
* Overflow (6.4) depends on the integer width of an implementation. Both
  procedures take `maxint`, "the greatest integer for which maxint + 1 cannot
  be represented", and fail where the pseudocode says "fail on overflow".
  RFC 3492 6.4: "For IDNA, 26-bit unsigned integers are sufficient to handle all
  valid IDNA labels without overflow"; `idnaMaxint` is that width.
* Mixed-case annotation (Appendix A) is optional and not used: RFC 5890
  2.3.1 says it "is never useful" for IDNA and "A-labels should be produced
  only in lowercase". `digitCode` writes lowercase letters.
* The loops of the RFC 3492 pseudocode run "for k = base to infinity" and
  "while"; here they are recursions bounded by a count of steps that is
  never reached (stated beside each one), so each is a total function.
-/

namespace Charsets.Punycode

/-! ## Parameters (RFC 3492 5) -/

/- RFC text (verbatim):
RFC 3492 5:
   Punycode uses the following Bootstring parameter values:

      base         = 36
      tmin         = 1
      tmax         = 26
      skew         = 38
      damp         = 700
      initial_bias = 72
      initial_n    = 128 = 0x80
-/
/-- base = 36. -/
def base : Nat := 36

/- RFC text (verbatim):
RFC 3492 5:
   Punycode uses the following Bootstring parameter values:

      base         = 36
      tmin         = 1
      tmax         = 26
      skew         = 38
      damp         = 700
      initial_bias = 72
      initial_n    = 128 = 0x80
-/
/-- tmin = 1. -/
def tmin : Nat := 1

/- RFC text (verbatim):
RFC 3492 5:
   Punycode uses the following Bootstring parameter values:

      base         = 36
      tmin         = 1
      tmax         = 26
      skew         = 38
      damp         = 700
      initial_bias = 72
      initial_n    = 128 = 0x80
-/
/-- tmax = 26. -/
def tmax : Nat := 26

/- RFC text (verbatim):
RFC 3492 5:
   Punycode uses the following Bootstring parameter values:

      base         = 36
      tmin         = 1
      tmax         = 26
      skew         = 38
      damp         = 700
      initial_bias = 72
      initial_n    = 128 = 0x80
-/
/-- skew = 38. -/
def skew : Nat := 38

/- RFC text (verbatim):
RFC 3492 5:
   Punycode uses the following Bootstring parameter values:

      base         = 36
      tmin         = 1
      tmax         = 26
      skew         = 38
      damp         = 700
      initial_bias = 72
      initial_n    = 128 = 0x80
-/
/-- damp = 700. -/
def damp : Nat := 700

/- RFC text (verbatim):
RFC 3492 5:
   Punycode uses the following Bootstring parameter values:

      base         = 36
      tmin         = 1
      tmax         = 26
      skew         = 38
      damp         = 700
      initial_bias = 72
      initial_n    = 128 = 0x80
-/
/-- initial_bias = 72. -/
def initialBias : Nat := 72

/- RFC text (verbatim):
RFC 3492 5:
   Punycode uses the following Bootstring parameter values:

      base         = 36
      tmin         = 1
      tmax         = 26
      skew         = 38
      damp         = 700
      initial_bias = 72
      initial_n    = 128 = 0x80
-/
/-- initial_n = 128. -/
def initialN : Nat := 0x80

/- RFC text (verbatim):
RFC 3492 5:
   in the range 0..10FFFF (but not D800..DFFF, which are reserved for

   use by the UTF-16 encoding of Unicode).  The basic code points are
   the ASCII [ASCII] code points (0..7F), of which U+002D (-) is the
   delimiter, and some of the others have digit-values as follows:

      code points    digit-values
      ------------   ----------------------
      41..5A (A-Z) =  0 to 25, respectively
      61..7A (a-z) =  0 to 25, respectively
      30..39 (0-9) = 26 to 35, respectively
-/
/-- A basic code point: an ASCII code point, 0..7F. -/
def IsBasic (c : Nat) : Prop := c < 0x80

instance (c : Nat) : Decidable (IsBasic c) := inferInstanceAs (Decidable (c < 0x80))

/- RFC text (verbatim):
RFC 3492 5:
   in the range 0..10FFFF (but not D800..DFFF, which are reserved for

   use by the UTF-16 encoding of Unicode).  The basic code points are
   the ASCII [ASCII] code points (0..7F), of which U+002D (-) is the
   delimiter, and some of the others have digit-values as follows:

      code points    digit-values
      ------------   ----------------------
      41..5A (A-Z) =  0 to 25, respectively
      61..7A (a-z) =  0 to 25, respectively
      30..39 (0-9) = 26 to 35, respectively
-/
/-- The delimiter, U+002D (-). -/
def delimiter : Nat := 0x2D

/- RFC text (verbatim):
RFC 3492 5:
   in the range 0..10FFFF (but not D800..DFFF, which are reserved for

   use by the UTF-16 encoding of Unicode).  The basic code points are
   the ASCII [ASCII] code points (0..7F), of which U+002D (-) is the
   delimiter, and some of the others have digit-values as follows:

      code points    digit-values
      ------------   ----------------------
      41..5A (A-Z) =  0 to 25, respectively
      61..7A (a-z) =  0 to 25, respectively
      30..39 (0-9) = 26 to 35, respectively

RFC 3492 5:
   A decoder MUST recognize the letters in both uppercase and lowercase
   forms (including mixtures of both forms).  An encoder SHOULD output
   only uppercase forms or only lowercase forms, unless it uses mixed-
   case annotation (see appendix A).
-/
/-- The digit-value of a code point: A-Z and a-z are 0 to 25, 0-9 are 26 to
35; other code points have none. Both letter cases are recognized. -/
def digitValue (c : Nat) : Option Nat :=
  if 0x41 ≤ c ∧ c ≤ 0x5A then some (c - 0x41)
  else if 0x61 ≤ c ∧ c ≤ 0x7A then some (c - 0x61)
  else if 0x30 ≤ c ∧ c ≤ 0x39 then some (c - 0x30 + 26)
  else none

/- RFC text (verbatim):
RFC 3492 5:
   in the range 0..10FFFF (but not D800..DFFF, which are reserved for

   use by the UTF-16 encoding of Unicode).  The basic code points are
   the ASCII [ASCII] code points (0..7F), of which U+002D (-) is the
   delimiter, and some of the others have digit-values as follows:

      code points    digit-values
      ------------   ----------------------
      41..5A (A-Z) =  0 to 25, respectively
      61..7A (a-z) =  0 to 25, respectively
      30..39 (0-9) = 26 to 35, respectively

RFC 3492 5:
   A decoder MUST recognize the letters in both uppercase and lowercase
   forms (including mixtures of both forms).  An encoder SHOULD output
   only uppercase forms or only lowercase forms, unless it uses mixed-
   case annotation (see appendix A).

RFC 5890 2.3.1:
   A consequence of the restrictions on valid characters in the native
   Unicode character form (see U-labels) turns out to be that mixed-case
   annotation, of the sort outlined in Appendix A of RFC 3492 [RFC3492],
   is never useful.  Therefore, since a valid A-label is the result of
   Punycode encoding of a U-label, A-labels should be produced only in
   lowercase, despite matching other (mixed-case or uppercase) potential
-/
/-- "the code point for digit" d (6.3), d < 36: the lowercase letter for 0
to 25, the digit for 26 to 35. Only lowercase forms are output. -/
def digitCode (d : Nat) : Nat := if d < 26 then 0x61 + d else 0x30 + (d - 26)

/-! ## Bias adaptation (RFC 3492 6.1) -/

/- No RFC rule: the while loop of `adapt`. Each pass divides delta by
base - tmin = 35 and runs only while delta > 455, so `fuel` passes with
fuel ≥ delta always reach the end (`adaptLoop_enough`). -/
def adaptLoop : (fuel delta k : Nat) → Nat
  | 0, delta, k => k + ((base - tmin + 1) * delta) / (delta + skew)
  | fuel + 1, delta, k =>
    if delta > ((base - tmin) * tmax) / 2 then adaptLoop fuel (delta / (base - tmin)) (k + base)
    else k + ((base - tmin + 1) * delta) / (delta + skew)

/- RFC text (verbatim):
RFC 3492 6.1:
   function adapt(delta,numpoints,firsttime):
     if firsttime then let delta = delta div damp
     else let delta = delta div 2
     let delta = delta + (delta div numpoints)
     let k = 0
     while delta > ((base - tmin) * tmax) div 2 do begin
       let delta = delta div (base - tmin)
       let k = k + base
     end
     return k + (((base - tmin + 1) * delta) div (delta + skew))

   It does not matter whether the modifications to delta and k inside
   adapt() affect variables of the same name inside the
   encoding/decoding procedures, because after calling adapt() the
   caller does not read those variables before overwriting them.
-/
/-- adapt(delta, numpoints, firsttime). `numpoints` is never zero where the
procedures call it. -/
def adapt (delta numpoints : Nat) (firsttime : Bool) : Nat :=
  let delta := if firsttime then delta / damp else delta / 2
  let delta := delta + delta / numpoints
  adaptLoop delta delta 0

/- No RFC rule: more passes than delta do not change the loop's result, so
`adaptLoop delta delta` is the while loop. -/
theorem adaptLoop_enough : ∀ (fuel delta k : Nat), delta ≤ fuel →
    adaptLoop (fuel + 1) delta k = adaptLoop fuel delta k := by
  intro fuel
  induction fuel with
  | zero =>
    intro delta k h
    have : delta = 0 := by omega
    subst this
    simp [adaptLoop, base, tmin, tmax]
  | succ fuel ih =>
    intro delta k h
    by_cases hc : delta > ((base - tmin) * tmax) / 2
    · rw [adaptLoop.eq_2 delta k (fuel + 1), adaptLoop.eq_2 delta k fuel, ite_eq_left hc, ite_eq_left hc]
      exact ih _ _ (by simp only [base, tmin, tmax] at hc ⊢; omega)
    · rw [adaptLoop.eq_2 delta k (fuel + 1), adaptLoop.eq_2 delta k fuel, ite_eq_right hc, ite_eq_right hc]

/-! ## The clamped threshold (RFC 3492 6.2, 6.3) -/

/- RFC text (verbatim):
RFC 3492 6.2:
       let t = tmin if k <= bias {+ tmin}, or
               tmax if k >= bias + tmax, or k - bias otherwise

RFC 3492 6.2:
   In the assignment of t, where t is clamped to the range tmin through
   tmax, "+ tmin" can always be omitted.  This makes the clamping
   calculation incorrect when bias < k < bias + tmin, but that cannot
   happen because of the way bias is computed and because of the
   constraints on the parameters.
-/
/-- t for position k under the current bias, clamped to tmin..tmax (the
"+ tmin" omitted, as 6.2 and 6.3 allow). -/
def threshold (bias k : Nat) : Nat :=
  if k ≤ bias then tmin else if k ≥ bias + tmax then tmax else k - bias

/-! ## Decoding (RFC 3492 6.2) -/

/- No RFC rule: inserts `a` at position `i` of a string indexed from 0. -/
def insertAt (a : Nat) : Nat → List Nat → List Nat
  | 0, s => a :: s
  | _ + 1, [] => [a]
  | i + 1, c :: s => c :: insertAt a i s

/- RFC text (verbatim):
RFC 3492 6.2:
     let oldi = i
     let w = 1
     for k = base to infinity in steps of base do begin
       consume a code point, or fail if there was none to consume
       let digit = the code point's digit-value, fail if it has none
       let i = i + digit * w, fail on overflow
       let t = tmin if k <= bias {+ tmin}, or
               tmax if k >= bias + tmax, or k - bias otherwise
       if digit < t then break
       let w = w * (base - t), fail on overflow
-/
/-- The inner loop of 6.2: reads one generalized variable-length integer,
adding it to `i`. Returns the new `i` and the rest of the input, or fails on
end of input, a code point with no digit-value, or overflow past `maxint`.
`k` runs base, 2·base, ... -/
def decodeInt (maxint bias : Nat) : (input : List Nat) → (k i w : Nat) → Option (Nat × List Nat)
  | [], _, _, _ => none
  | c :: rest, k, i, w =>
    match digitValue c with
    | none => none
    | some digit =>
      if i + digit * w > maxint then none
      else
        let i := i + digit * w
        let t := threshold bias k
        if digit < t then some (i, rest)
        else if w * (base - t) > maxint then none
        else decodeInt maxint bias rest (k + base) i (w * (base - t))

/- No RFC rule: `decodeInt` consumes at least one code point. -/
theorem decodeInt_consumes (maxint bias : Nat) : ∀ (input : List Nat) (k i w i' : Nat) (rest : List Nat),
    decodeInt maxint bias input k i w = some (i', rest) → rest.length < input.length := by
  intro input
  induction input with
  | nil => intro k i w i' rest h; simp [decodeInt] at h
  | cons c tl ih =>
    intro k i w i' rest h
    simp only [decodeInt] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h; obtain ⟨_, rfl⟩ := h; simp
        · split at h
          · simp at h
          · have := ih _ _ _ _ _ h; simp; omega

/- RFC text (verbatim):
RFC 3492 6.2:
   while the input is not exhausted do begin
     let oldi = i
     let w = 1
     for k = base to infinity in steps of base do begin
       consume a code point, or fail if there was none to consume
       let digit = the code point's digit-value, fail if it has none
       let i = i + digit * w, fail on overflow
       let t = tmin if k <= bias {+ tmin}, or
               tmax if k >= bias + tmax, or k - bias otherwise
       if digit < t then break
       let w = w * (base - t), fail on overflow
     end
-/
/-- The outer loop of 6.2 over the code points after the last delimiter.
Each pass consumes at least one code point (`decodeInt_consumes`), so
`fuel` = the input length is never exhausted first. -/
def decodeLoop (maxint : Nat) : (fuel : Nat) → (input : List Nat) → (n i bias : Nat) → (output : List Nat) → Option (List Nat)
  | _, [], _, _, _, output => some output
  | 0, _ :: _, _, _, _, _ => none
  | fuel + 1, c :: rest, n, i, bias, output =>
    match decodeInt maxint bias (c :: rest) base i 1 with
    | none => none
    | some (i', rest') =>
      let bias := adapt (i' - i) (output.length + 1) (i == 0)
      if n + i' / (output.length + 1) > maxint then none
      else
        let n := n + i' / (output.length + 1)
        let i := i' % (output.length + 1)
        decodeLoop maxint fuel rest' n (i + 1) bias (insertAt n i output)

/- No RFC rule: the position of the last delimiter, if there is one. -/
def lastDelimiter (input : List Nat) : Option Nat :=
  (List.range input.length).foldl (fun acc j => if input[j]? = some delimiter then some j else acc) none

/- RFC text (verbatim):
RFC 3492 6.2:
   let n = initial_n
   let i = 0
   let bias = initial_bias
   let output = an empty string indexed from 0
   consume all code points before the last delimiter (if there is one)
     and copy them to output, fail on any non-basic code point
   if more than zero code points were consumed then consume one more
     (which will be the last delimiter)

RFC 3492 6.2:
   Because the decoder state can only advance monotonically, and there
   is only one representation of any delta, there is therefore only one
   encoded string that can represent a given sequence of integers.  The
   only error conditions are invalid code points, unexpected end-of-
   input, overflow, and basic code points encoded using deltas instead
   of appearing literally.  If the decoder fails on these errors as
   shown above, then it cannot produce the same output for two distinct
   inputs.  Without this property it would have been necessary to re-

   encode the output and verify that it matches the input in order to
   guarantee the uniqueness of the encoding.
-/
/-- Punycode decoding of `input` with integers up to `maxint`. The code
points before the last delimiter are copied (and must be basic); when at
least one was copied the delimiter itself is consumed; the rest is decoded. -/
def decode (maxint : Nat) (input : List Nat) : Option (List Nat) :=
  let (basic, rest) :=
    match lastDelimiter input with
    | some j => if j > 0 then (input.take j, input.drop (j + 1)) else ([], input)
    | none => ([], input)
  if basic.all (fun c => decide (IsBasic c)) then
    decodeLoop maxint rest.length rest initialN 0 initialBias basic
  else none

/-! ## Encoding (RFC 3492 6.3) -/

/- RFC text (verbatim):
RFC 3492 6.3:
         let q = delta
         for k = base to infinity in steps of base do begin
           let t = tmin if k <= bias {+ tmin}, or
                   tmax if k >= bias + tmax, or k - bias otherwise
           if q < t then break
           output the code point for digit t + ((q - t) mod (base - t))
           let q = (q - t) div (base - t)
         end
         output the code point for digit q
-/
/-- The digits of the generalized variable-length integer q, with k from
`k` in steps of base. Each step divides q by base - t ≥ 10 and stops once
q < t, so `fuel` = q + 1 steps suffice. -/
def encodeInt (bias : Nat) : (fuel k q : Nat) → List Nat
  | 0, _, q => [digitCode q]
  | fuel + 1, k, q =>
    let t := threshold bias k
    if q < t then [digitCode q]
    else digitCode (t + (q - t) % (base - t)) :: encodeInt bias fuel (k + base) ((q - t) / (base - t))

/- No RFC rule: the state of the encoder between code points. -/
structure EncState where
  delta : Nat
  bias : Nat
  h : Nat
  output : List Nat

/- RFC text (verbatim):
RFC 3492 6.3:
     for each code point c in the input (in order) do begin
       if c < n {or c is basic} then increment delta, fail on overflow
       if c == n then begin
         let q = delta
         for k = base to infinity in steps of base do begin
           let t = tmin if k <= bias {+ tmin}, or
                   tmax if k >= bias + tmax, or k - bias otherwise
           if q < t then break
           output the code point for digit t + ((q - t) mod (base - t))
           let q = (q - t) div (base - t)
         end
-/
/-- One pass of the inner loop of 6.3 over the input, for the current n.
`b` is the number of basic code points. -/
def encodePass (maxint n b : Nat) : List Nat → EncState → Option EncState
  | [], st => some st
  | c :: rest, st =>
    if c < n then
      if st.delta + 1 > maxint then none
      else encodePass maxint n b rest { st with delta := st.delta + 1 }
    else if c == n then
      let out := st.output ++ encodeInt st.bias (st.delta + 1) base st.delta
      let bias := adapt st.delta (st.h + 1) (st.h == b)
      encodePass maxint n b rest { delta := 0, bias := bias, h := st.h + 1, output := out }
    else encodePass maxint n b rest st

/- RFC text (verbatim):
RFC 3492 6.3:
   while h < length(input) do begin
     let m = the minimum {non-basic} code point >= n in the input
     let delta = delta + (m - n) * (h + 1), fail on overflow
     let n = m
     for each code point c in the input (in order) do begin
       if c < n {or c is basic} then increment delta, fail on overflow
       if c == n then begin
         let q = delta
         for k = base to infinity in steps of base do begin
           let t = tmin if k <= bias {+ tmin}, or
                   tmax if k >= bias + tmax, or k - bias otherwise
           if q < t then break
           output the code point for digit t + ((q - t) mod (base - t))
           let q = (q - t) div (base - t)
         end
         output the code point for digit q
         let bias = adapt(delta, h + 1, test h equals b?)
         let delta = 0
         increment h
       end
     end
     increment delta and n

RFC 3492 6.3:
   The checks for overflow are necessary to avoid producing invalid
   output when the input contains very large values or is very long.

   The increment of delta at the bottom of the outer loop cannot
   overflow because delta < length(input) before the increment, and
   length(input) is already assumed to be representable.  The increment
   of n could overflow, but only if h == length(input), in which case
   the procedure is finished anyway.
-/
/-- The outer loop of 6.3. Each pass handles every occurrence of the least
code point not yet handled, so h grows each pass and `fuel` = the input
length passes suffice. -/
def encodeLoop (maxint b : Nat) (input : List Nat) : (fuel n : Nat) → EncState → Option (List Nat)
  | 0, _, st => if st.h < input.length then none else some st.output
  | fuel + 1, n, st =>
    if st.h < input.length then
      match (input.filter (fun c => n ≤ c)).min? with
      | none => none
      | some m =>
        if st.delta + (m - n) * (st.h + 1) > maxint then none
        else
          match encodePass maxint m b input { st with delta := st.delta + (m - n) * (st.h + 1) } with
          | none => none
          | some st' => encodeLoop maxint b input fuel (m + 1) { st' with delta := st'.delta + 1 }
    else some st.output

/- RFC text (verbatim):
RFC 3492 6.2:
   let n = initial_n
   let i = 0
   let bias = initial_bias
   let output = an empty string indexed from 0
   consume all code points before the last delimiter (if there is one)
     and copy them to output, fail on any non-basic code point
   if more than zero code points were consumed then consume one more
     (which will be the last delimiter)
   while the input is not exhausted do begin
     let oldi = i
     let w = 1
     for k = base to infinity in steps of base do begin
       consume a code point, or fail if there was none to consume
       let digit = the code point's digit-value, fail if it has none
       let i = i + digit * w, fail on overflow
       let t = tmin if k <= bias {+ tmin}, or
               tmax if k >= bias + tmax, or k - bias otherwise
       if digit < t then break
       let w = w * (base - t), fail on overflow
     end
     let bias = adapt(i - oldi, length(output) + 1, test oldi is 0?)
     let n = n + i div (length(output) + 1), fail on overflow
     let i = i mod (length(output) + 1)
     {if n is a basic code point then fail}
     insert n into output at position i
     increment i
   end

   The full statement enclosed in braces (checking whether n is a basic
   code point) can be omitted if initial_n exceeds all basic code points
   (which is true for Punycode), because n is never less than initial_n.

   In the assignment of t, where t is clamped to the range tmin through
   tmax, "+ tmin" can always be omitted.  This makes the clamping
   calculation incorrect when bias < k < bias + tmin, but that cannot
   happen because of the way bias is computed and because of the
   constraints on the parameters.

   Because the decoder state can only advance monotonically, and there
   is only one representation of any delta, there is therefore only one
   encoded string that can represent a given sequence of integers.  The
   only error conditions are invalid code points, unexpected end-of-
   input, overflow, and basic code points encoded using deltas instead
   of appearing literally.  If the decoder fails on these errors as
   shown above, then it cannot produce the same output for two distinct
   inputs.  Without this property it would have been necessary to re-

   encode the output and verify that it matches the input in order to
   guarantee the uniqueness of the encoding.

6.3 Encoding procedure

   let n = initial_n
   let delta = 0
   let bias = initial_bias
   let h = b = the number of basic code points in the input
   copy them to the output in order, followed by a delimiter if b > 0

RFC 3492 6.3:
   The full statement enclosed in braces (checking whether the input
   contains a non-basic code point less than n) can be omitted if all
   code points less than initial_n are basic code points (which is true
   for Punycode if code points are unsigned).

   The brace-enclosed conditions "non-basic" and "or c is basic" can be
   omitted if initial_n exceeds all basic code points (which is true for
   Punycode), because the code point being tested is never less than
   initial_n.
-/
/-- Punycode encoding of `input` with integers up to `maxint`: the basic code
points in order, a delimiter if there was at least one, then the deltas. -/
def encode (maxint : Nat) (input : List Nat) : Option (List Nat) :=
  let basic := input.filter (fun c => decide (IsBasic c))
  let b := basic.length
  let out := if b > 0 then basic ++ [delimiter] else basic
  encodeLoop maxint b input input.length initialN { delta := 0, bias := initialBias, h := b, output := out }

/- RFC text (verbatim):
RFC 3492 6.4:
   For IDNA, 26-bit unsigned integers are sufficient to handle all valid
   IDNA labels without overflow, because any string that needed a 27-bit
   delta would have to exceed either the code point limit (0..10FFFF) or
   the label length limit (63 characters).  However, overflow handling
   is necessary because the inputs are not necessarily valid IDNA
   labels.
-/
/-- The largest 26-bit unsigned integer. -/
def idnaMaxint : Nat := 2 ^ 26 - 1

/-! ## Sample strings (RFC 3492 7.1) -/

/- No RFC rule: the code points of an ASCII string literal. -/
def ascii (s : String) : List Nat := s.toList.map Char.toNat

/- RFC text (verbatim):
RFC 3492 7.1:
   (A) Arabic (Egyptian):
       u+0644 u+064A u+0647 u+0645 u+0627 u+0628 u+062A u+0643 u+0644
       u+0645 u+0648 u+0634 u+0639 u+0631 u+0628 u+064A u+061F
       Punycode: egbpdaj6bu4bxfgehfvwxn
-/
theorem sample_A :
    encode idnaMaxint [0x0644, 0x064A, 0x0647, 0x0645, 0x0627, 0x0628, 0x062A, 0x0643, 0x0644,
      0x0645, 0x0648, 0x0634, 0x0639, 0x0631, 0x0628, 0x064A, 0x061F] = some (ascii "egbpdaj6bu4bxfgehfvwxn") ∧
    decode idnaMaxint (ascii "egbpdaj6bu4bxfgehfvwxn") = some [0x0644, 0x064A, 0x0647, 0x0645, 0x0627,
      0x0628, 0x062A, 0x0643, 0x0644, 0x0645, 0x0648, 0x0634, 0x0639, 0x0631, 0x0628, 0x064A, 0x061F] := by
  decide

/- RFC text (verbatim):
RFC 3492 7.1:
   (B) Chinese (simplified):
       u+4ED6 u+4EEC u+4E3A u+4EC0 u+4E48 u+4E0D u+8BF4 u+4E2D u+6587
       Punycode: ihqwcrb4cv8a8dqg056pqjye
-/
theorem sample_B :
    encode idnaMaxint [0x4ED6, 0x4EEC, 0x4E3A, 0x4EC0, 0x4E48, 0x4E0D, 0x8BF4, 0x4E2D, 0x6587] =
      some (ascii "ihqwcrb4cv8a8dqg056pqjye") ∧
    decode idnaMaxint (ascii "ihqwcrb4cv8a8dqg056pqjye") =
      some [0x4ED6, 0x4EEC, 0x4E3A, 0x4EC0, 0x4E48, 0x4E0D, 0x8BF4, 0x4E2D, 0x6587] := by
  decide

/- RFC text (verbatim):
RFC 3492 7.1:
   (L) 3<nen>B<gumi><kinpachi><sensei>
       u+0033 u+5E74 U+0042 u+7D44 u+91D1 u+516B u+5148 u+751F
       Punycode: 3B-ww4c5e180e575a65lsy2b
-/
theorem sample_L :
    encode idnaMaxint [0x0033, 0x5E74, 0x0042, 0x7D44, 0x91D1, 0x516B, 0x5148, 0x751F] =
      some (ascii "3B-ww4c5e180e575a65lsy2b") ∧
    decode idnaMaxint (ascii "3B-ww4c5e180e575a65lsy2b") =
      some [0x0033, 0x5E74, 0x0042, 0x7D44, 0x91D1, 0x516B, 0x5148, 0x751F] := by
  decide

/- RFC text (verbatim):
RFC 3492 7.1:
   (S) -> $1.00 <-
       u+002D u+003E u+0020 u+0024 u+0031 u+002E u+0030 u+0030 u+0020
       u+003C u+002D
       Punycode: -> $1.00 <--
-/
theorem sample_S :
    encode idnaMaxint (ascii "-> $1.00 <-") = some (ascii "-> $1.00 <--") ∧
    decode idnaMaxint (ascii "-> $1.00 <--") = some (ascii "-> $1.00 <-") := by
  decide

/- RFC text (verbatim):
RFC 3492 7.1:
   (I) Russian (Cyrillic):
       U+043F u+043E u+0447 u+0435 u+043C u+0443 u+0436 u+0435 u+043E
       u+043D u+0438 u+043D u+0435 u+0433 u+043E u+0432 u+043E u+0440
       u+044F u+0442 u+043F u+043E u+0440 u+0443 u+0441 u+0441 u+043A
       u+0438
       Punycode: b1abfaaepdrnnbgefbaDotcwatmq2g4l
-/
/-- The decoder reads uppercase digits too: sample (I) has a "D". -/
theorem sample_I :
    decode idnaMaxint (ascii "b1abfaaepdrnnbgefbaDotcwatmq2g4l") = some [0x043F, 0x043E, 0x0447,
      0x0435, 0x043C, 0x0443, 0x0436, 0x0435, 0x043E, 0x043D, 0x0438, 0x043D, 0x0435, 0x0433, 0x043E,
      0x0432, 0x043E, 0x0440, 0x044F, 0x0442, 0x043F, 0x043E, 0x0440, 0x0443, 0x0441, 0x0441, 0x043A,
      0x0438] := by
  decide

end Charsets.Punycode
