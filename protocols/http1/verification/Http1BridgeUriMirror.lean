import Http1BridgeUri
import Http1BridgeIpDecimal

/-! # Bridge: what the rest of `uri.rs` and `start.rs`'s target reader compute

Each function here reads spec octets from the front the way one function of
`uri.rs` or `start.rs` reads a slice from `from`, and gives its positions
relative to the front. `Http1BridgeUriHost` shows the translated function is
this one. `Http1BridgeTargetFacts` ties these to the reference parsers: the
reader of a request-target ends at the octet that ends its word exactly when
the reference parses that word, and then gives what the reference gives.

Where a reference scanner reads the same way, the translation is tied to it
directly (`scanIpvFuture`, `ciEq`, `connectPortValid`). -/

open Http1Spec Http1Spec.Ref

namespace Http1Bridge

/-! ## IPv6address: one `h16` at a time (`uri::piece`, `uri::ipv6_address`) -/

/-- Where an IPv6 address stands after a number of pieces (`uri::Pieces`). -/
structure PSt where
  pos : Nat
  count : Nat
  compressed : Bool
  opn : Bool
  done : Bool
  refused : Bool
deriving DecidableEq, Repr

/-- One `h16`, with the ":" or "::" after it, or the closing IPv4 address
(`uri::piece`). -/
def pieceM (s : Http1Spec.Bytes) (st : PSt) : PSt :=
  let e := st.pos + ((s.drop st.pos).takeWhile isHexdig).length
  if e - st.pos = 0 then { st with done := true, refused := !st.opn }
  else if s[e]? = some bDot then
    match ipv4RunLen (s.drop st.pos) with
    | none => { st with count := st.count + 2, done := true, refused := true }
    | some n => { st with pos := st.pos + n, count := st.count + 2, done := true }
  else if e - st.pos > 4 then { st with count := st.count + 1, done := true, refused := true }
  else if s[e]? ≠ some bColon then { st with pos := e, count := st.count + 1, done := true }
  else if s[e + 1]? = some bColon then
    { pos := e + 2, count := st.count + 1, compressed := true, opn := true,
      done := st.compressed, refused := st.compressed }
  else { st with pos := e + 1, count := st.count + 1, opn := false }

/-- Pieces read while the address can go on and fewer than nine were read,
for at most `n` pieces. Every piece that does not end the address adds one to
the count, so ten pieces are always enough. -/
def piecesM (s : Http1Spec.Bytes) : Nat → PSt → PSt
  | 0, st => st
  | n + 1, st => if !st.done && decide (st.count < 9) then piecesM s n (pieceM s st) else st

/-- The state `uri::ipv6_address` starts from, or none when the input starts
with a ":" that is not "::". -/
def ipv6Start (s : Http1Spec.Bytes) : Option PSt :=
  if s[0]? = some bColon then
    if s[1]? = some bColon then some ⟨2, 0, true, true, false, false⟩ else none
  else some ⟨0, 0, false, false, false, false⟩

/-- `uri::ipv6_address`: where the address ends. -/
def ipv6Len (s : Http1Spec.Bytes) : Option Nat :=
  match ipv6Start s with
  | none => none
  | some st0 =>
    let st := piecesM s 10 st0
    if st.refused || !st.done then none
    else if st.compressed then (if st.count > 7 then none else some st.pos)
    else if st.count ≠ 8 then none else some st.pos

/-! ## IP-literal, host, host and port -/

/-- `uri::ip_literal`: "[", an IPvFuture when "v" or "V" follows and an
IPv6address otherwise, and "]". -/
def ipLiteralLen : Http1Spec.Bytes → Option Nat
  | [] => none
  | b :: r =>
    if b == bLBracket then
      match (if startsV r then (scanIpvFuture r).map (fun p => p.1.length) else ipv6Len r) with
      | some e => if r[e]? = some bRBracket then some (e + 2) else none
      | none => none
    else none

/-- `uri::host`: an IP-literal when the input starts with "[", otherwise the
longest reg-name. -/
def hostLen (s : Http1Spec.Bytes) : Option Nat :=
  if startsBracket s then ipLiteralLen s else some (pctLen isRegChar s)

/-- `uri::host_port`: where the host ends, where the port's digits start,
where the whole ends, and whether a ":" follows the host. -/
def hostPortM (s : Http1Spec.Bytes) : Option (Nat × Nat × Nat × Bool) :=
  match hostLen s with
  | none => none
  | some he =>
    if s[he]? = some bColon then
      some (he, he + 1, he + 1 + ((s.drop (he + 1)).takeWhile isDigit).length, true)
    else some (he, he, he, false)

/-! ## authority -/

/-- `uri::lead`'s loop over the octets left: the position, the first ":",
whether a ":" was seen, and whether every octet after the first ":" is a
DIGIT. -/
def leadGo : Http1Spec.Bytes → Nat → Nat → Bool → Bool → Nat × Nat × Bool × Bool
  | [], pos, colon, seen, digits => (pos, colon, seen, digits)
  | x :: r, pos, colon, seen, digits =>
    if x == bColon then
      leadGo r (pos + 1) (if seen then colon else pos) true (if seen then false else digits)
    else if isRegChar x then leadGo r (pos + 1) colon seen (digits && (!seen || isDigit x))
    else if pctAt (x :: r) then leadGo (r.drop 2) (pos + 3) colon seen (digits && !seen)
    else (pos, colon, seen, digits)
termination_by s => s.length
decreasing_by
  all_goals simp_wf

/-- `uri::lead`: the end of the longest `*( unreserved / pct-encoded /
sub-delims / ":" )`, where its first ":" is (the end when it has none), and
whether every octet after that ":" is a DIGIT. -/
def leadM (s : Http1Spec.Bytes) : Nat × Nat × Bool :=
  match leadGo s 0 0 false true with
  | (e, c, seen, d) => (e, if seen then c else e, d)

/-- `uri::authority`: whether a userinfo and "@" come first, where the host
starts and ends, and where the authority ends. -/
def authorityM (s : Http1Spec.Bytes) : Option (Bool × Nat × Nat × Nat) :=
  if startsBracket s then
    (hostPortM s).map (fun hp => (false, 0, hp.1, hp.2.2.1))
  else
    match leadM s with
    | (e, c, d) =>
      if s[e]? = some bAt then
        (hostPortM (s.drop (e + 1))).map
          (fun hp => (true, e + 1, e + 1 + hp.1, e + 1 + hp.2.2.1))
      else if d then some (false, 0, c, e) else none

/-! ## absolute-URI -/

/-- `uri::absolute_form`: where the scheme ends, whether "//" and an
authority follow, the authority (as `authorityM` gives it, from the front),
and where the URI ends. -/
def absoluteM (s : Http1Spec.Bytes) : Option (Nat × Bool × (Bool × Nat × Nat × Nat) × Nat) :=
  let se := schemeLen s
  if se = 0 ∨ s[se]? ≠ some bColon then none
  else
    if s[se + 1]? = some bSlash ∧ s[se + 2]? = some bSlash then
      match authorityM (s.drop (se + 3)) with
      | none => none
      | some (u, hs, he, ae) =>
        let e0 := se + 3 + ae
        let e1 := if s[e0]? = some bSlash then e0 + pctLen isPathChar (s.drop e0) else e0
        some (se, true, (u, se + 3 + hs, se + 3 + he, e0), e1 + queryPartLen (s.drop e1))
    else
      let p := se + 1 + pctLen isPathChar (s.drop (se + 1))
      some (se, false, (false, se + 1, se + 1, se + 1), p + queryPartLen (s.drop p))

/-- "http" or "https", in any case (`AbsUri.isHttpOrHttps`). -/
def httpSchemeB (w : Http1Spec.Bytes) : Bool := ciEq w (str "http") || ciEq w (str "https")

/-! ## request-target (`start::request_target`) -/

/-- What `start::Target` holds, with positions as numbers. -/
structure TgtM where
  form : fictionet_proto_http1.http1.start.Form
  stop : Nat
  http : Bool
  hasAuthority : Bool
  userinfo : Bool
  hostStart : Nat
  hostEnd : Nat
  infoEnd : Nat
  portOk : Bool

/-- The positions moved on by `k`. -/
def TgtM.shift (k : Nat) (t : TgtM) : TgtM :=
  ⟨t.form, k + t.stop, t.http, t.hasAuthority, t.userinfo, k + t.hostStart, k + t.hostEnd,
    k + t.infoEnd, t.portOk⟩

/-- A translated `start::Target` as numbers. -/
def ofTarget (t : fictionet_proto_http1.http1.start.Target) : TgtM :=
  ⟨t.form, t.«end».val, t.http, t.has_authority, t.userinfo, t.host_start.val, t.host_end.val,
    t.info_end.val, t.port_ok⟩

/-- `start::plain`. -/
def plainM (f : fictionet_proto_http1.http1.start.Form) (e : Nat) : TgtM :=
  ⟨f, e, false, false, false, e, e, e, true⟩

/-- `connectPortValid` as a test: not empty and at most 65535. -/
def connectPortB (p : Http1Spec.Bytes) : Bool := !p.isEmpty && decide (decValue p ≤ 65535)

theorem connectPortB_iff (p : Http1Spec.Bytes) : connectPortB p = true ↔ connectPortValid p := by
  unfold connectPortB connectPortValid
  cases p <;> simp

/-- `start::authority_form`: `uri-host ":" port`; the port is valid for
CONNECT when it is not empty and at most 65535. -/
def authorityFormM (s : Http1Spec.Bytes) : Option TgtM :=
  match hostPortM s with
  | some (he, p, e, true) =>
    some ⟨.Authority, e, false, false, false, 0, he, e,
      connectPortB ((s.drop p).take (e - p))⟩
  | _ => none

/-- `start::request_target`: authority-form for CONNECT and only for it;
asterisk-form only for OPTIONS; origin-form when the target starts with "/";
otherwise absolute-form. -/
def requestTargetM (s : Http1Spec.Bytes) (connect options : Bool) : Option TgtM :=
  if connect then authorityFormM s
  else
    match s with
    | x :: _ =>
      if x == bSlash then (originLen s).map (plainM .Origin)
      else if x == bStar then (if options then some (plainM .Asterisk 1) else none)
      else
        (absoluteM s).map (fun a =>
          ⟨.Absolute, a.2.2.2, httpSchemeB (s.take a.1), a.2.1, a.2.2.1.1, a.2.2.1.2.1,
            a.2.2.1.2.2.1, a.2.2.1.2.2.2, true⟩)
    | [] => none

end Http1Bridge
