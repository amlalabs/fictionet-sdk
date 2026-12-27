import FictionetProtoHttp1
import Http1BridgeClass
import Http1BridgeStartVersion
import Http1BridgeLines
import Http1DecoderBody.HeadSpecs
import Http1Reference.Client

/-! # Bridge: `head.rs`, the decisions

`crates/protocols/http1/src/http1/head.rs` reads a complete head in two passes: the
scanner, the start-line and the field lines find what the head holds (the
bridges of `lines.rs`, `start.rs` and `field.rs`), and the functions here
decide what that comes to. Each theorem below says that one translated
function of `head.rs` returns `ok` and gives what the reference codec
(`Http1Reference`) gives for the same message.

A theorem whose function reads what another file found takes that finding as
a hypothesis in the reference's words: for example `persists_spec` takes
`o.close = hasConnOptB fs "close"`, which the bridge of `field::connection`
proves. Those hypotheses are about the function's inputs and are discharged
when the theorems are put together.

Vocabulary, shared with the other bridge files:
* `specVersion` reads a translated version as the spec's;
* `KindAgrees k k'` says a translated body kind is the spec's `k'`, coding
  lists aside (the translation counts the codings, the spec lists them);
* `framingErr` and `requestErr` name the spec's error for a translated one. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes specBytes_inj)
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1Bridge.Head

open Http1Bridge (sb)

/-! ## Vocabulary -/

/-- A translated version as the spec's. -/
def specVersion (v : http1.start.Version) : Version := ⟨v.major.val, v.minor.val⟩

/-- A translated body kind is the spec's, coding lists aside. -/
def KindAgrees : http1.head.BodyKind → BodyKind → Prop
  | .None, .none => True
  | .Tunnel, .tunnel => True
  | .Switched, .switched => True
  | .Chunked, .chunked _ => True
  | .UntilClose, .untilClose _ => True
  | .Length n, .length m => n.val = m
  | _, _ => False

/-- The spec's framing error for a translated one. -/
def framingErr : http1.head.FramingError → FramingError
  | .TeNotChunkedFinal => .teNotChunkedFinal
  | .InvalidContentLength => .invalidContentLength
  | .BothClTe => .bothClTe
  | .RepeatedCl => .repeatedClRejected
  | .InvalidTransferEncoding => .invalidTransferEncoding

/-- The spec's request error for a translated one. -/
def requestErr : http1.head.RequestError → RequestError
  | .WsBeforeColon => .wsBeforeColon
  | .ObsFold => .obsFold
  | .Host => .host
  | .TargetTooLong => .targetTooLong
  | .HeaderTooLarge => .headerTooLarge
  | .TrailerTooLarge => .trailerTooLarge
  | .MethodTooLong => .methodTooLong
  | .ConnectPort => .connectPort
  | .HttpEmptyHost => .httpEmptyHost
  | .Userinfo => .userinfo
  | .Framing e => .framing (framingErr e)
  | .UnknownCoding => .unknownCoding
  | .ChunkedParams => .chunkedParams
  | .CompressionParams => .compressionParams
  | .BadChunked => .badChunked
  | .BadRequestLine => .badRequestLine
  | .VersionNotSupported => .versionNotSupported
  | .ContentTooLarge => .contentTooLarge
  | .Malformed => .malformed

theorem framingErr_inj {a b : http1.head.FramingError} (h : framingErr a = framingErr b) :
    a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem requestErr_inj {a b : http1.head.RequestError} (h : requestErr a = requestErr b) :
    a = b := by
  cases a <;> cases b <;> first | rfl | cases h |
    (simp only [requestErr, RequestError.framing.injEq] at h; rw [framingErr_inj h])

/-- What follows a message, as the translation names it: the spec's `After`
without the octets after the message. -/
def afterShape : After → http1.head.After
  | .next _ => .Next
  | .tunnel _ => .Tunnel
  | .switched _ => .Switched
  | .close => .Close

/-! ## `start::Version` (as `head.rs` reads it) -/

theorem is_10_eq (v : http1.start.Version) :
    http1.start.Version.is_10 v = ok (specVersion v == http10) := by
  rw [Http1Bridge.is_10_spec]
  congr 1

theorem at_least_11_eq (v : http1.start.Version) :
    http1.start.Version.at_least_11 v = ok (specVersion v).atLeast11 :=
  Http1Bridge.at_least_11_spec v

/-! ## Persistence (RFC 9112 9.3) -/

/-- `persists`: the connection persists after a message of this version
whose Connection options are `o` (`persistsB`, with keep-alive honored). -/
theorem persists_spec (ch : Choices) (hk : ch.honorKeepAlive = true)
    (o : http1.field.Connection) (v : http1.start.Version) (fs : List Field)
    (hc : o.close = hasConnOptB fs (str "close"))
    (hka : o.keep_alive = hasConnOptB fs (str "keep-alive")) :
    http1.head.persists o v = ok (persistsB ch (specVersion v) fs) := by
  unfold http1.head.persists persistsB
  rw [← hc, ← hka, hk]
  cases o.close
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, at_least_11_eq, Bool.not_false,
      Bool.true_and, Bool.and_true]
    cases (specVersion v).atLeast11
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, is_10_eq, Bool.false_or]
    · simp
  · simp

theorem persists_total (o : http1.field.Connection) (v : http1.start.Version) :
    ∃ p, http1.head.persists o v = ok p := by
  unfold http1.head.persists
  simp only [at_least_11_eq, is_10_eq, bind_ok]
  cases o.close <;> cases (specVersion v).atLeast11 <;> simp

/-! ## The method a response answers, and items 1 and 2 of RFC 9112 6.3 -/

theorem str_HEAD : str "HEAD" = specBytes [72#u8, 69#u8, 65#u8, 68#u8] := by decide

theorem str_CONNECT :
    str "CONNECT" = specBytes [67#u8, 79#u8, 78#u8, 78#u8, 69#u8, 67#u8, 84#u8] := by decide

/-- `asked`: HEAD, CONNECT or another method, compared case-sensitively
(RFC 9110 9.1), as the spec compares `requestMethod`. -/
theorem asked_spec (m : Slice U8) :
    http1.head.asked m = ok (if sb m = str "HEAD" then .Head
      else if sb m = str "CONNECT" then .Connect else .Other) := by
  unfold http1.head.asked
  simp only [lift, bind_ok, Http1Bridge.exact_spec, Std.Array.val_to_slice, Std.Array.make_val]
  have eH : (m.val = [72#u8, 69#u8, 65#u8, 68#u8]) ↔ sb m = str "HEAD" := by
    rw [str_HEAD]
    exact ⟨fun h => by rw [Http1Bridge.sb, h], fun h => specBytes_inj h⟩
  have eC : (m.val = [67#u8, 79#u8, 78#u8, 78#u8, 69#u8, 67#u8, 84#u8]) ↔
      sb m = str "CONNECT" := by
    rw [str_CONNECT]
    exact ⟨fun h => by rw [Http1Bridge.sb, h], fun h => specBytes_inj h⟩
  by_cases hH : sb m = str "HEAD"
  · simp [eH.mpr hH, hH]
  · by_cases hC : sb m = str "CONNECT"
    · have hCH : ¬ str "CONNECT" = str "HEAD" := by decide
      simp [hC, eC.mpr hC, hCH]
    · simp [hH, hC, show ¬ m.val = [72#u8, 69#u8, 65#u8, 68#u8] from fun h => hH (eH.mp h),
        show ¬ m.val = [67#u8, 79#u8, 78#u8, 78#u8, 69#u8, 67#u8, 84#u8] from
          fun h => hC (eC.mp h)]

theorem inf_eq (s : U16) :
    (decide (s ≥ 100#u16) && decide (s ≤ 199#u16)) = isInformational s.val := by
  unfold isInformational
  simp only [GE.ge, UScalar.le_equiv]
  rfl

theorem suc_eq (s : U16) :
    (decide (s ≥ 200#u16) && decide (s ≤ 299#u16)) = isSuccessful s.val := by
  unfold isSuccessful
  simp only [GE.ge, UScalar.le_equiv]
  rfl

theorem eq204 (s : U16) : decide (s = 204#u16) = (s.val == 204) := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, beq_iff_eq]
  constructor <;> intro h <;> scalar_tac

theorem eq304 (s : U16) : decide (s = 304#u16) = (s.val == 304) := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, beq_iff_eq]
  constructor <;> intro h <;> scalar_tac

theorem eq101 (s : U16) : (s = 101#u16) ↔ (s.val == 101) = true := by
  simp only [beq_iff_eq]
  constructor <;> intro h <;> scalar_tac

theorem status_101 (n : Nat) (h : (n == 101) = true) : isInformational n = true := by
  rw [beq_iff_eq] at h; subst h; decide
theorem status_204 (n : Nat) (h : (n == 204) = true) :
    isInformational n = false ∧ isSuccessful n = true := by
  rw [beq_iff_eq] at h; subst h; decide
theorem status_304 (n : Nat) (h : (n == 304) = true) :
    isInformational n = false ∧ isSuccessful n = false := by
  rw [beq_iff_eq] at h; subst h; decide
theorem status_inf_suc (n : Nat) (h : isInformational n = true) : isSuccessful n = false := by
  unfold isInformational at h
  unfold isSuccessful
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- `framingF` for a response: items 1 and 2 of RFC 9112 6.3, then what the
fields alone say (its result where items 1 and 2 do not apply). -/
theorem framingF_response (ch : Choices) (m : Bytes) (st : Nat) (fs : List Field) :
    framingF ch ⟨false, m, st, fs⟩ =
      if (m == str "HEAD" || isInformational st || st == 204 || st == 304) then
        (if st == 101 then .ok .switched
         else if m == str "CONNECT" && isSuccessful st then .ok .tunnel
         else .ok .none)
      else if m == str "CONNECT" && isSuccessful st then .ok .tunnel
      else framingF ch ⟨false, [], 200, fs⟩ := by
  conv => rhs; rhs; rhs; unfold framingF
  unfold framingF
  have nH : (([] : Bytes) == str "HEAD") = false := by decide
  have nC : (([] : Bytes) == str "CONNECT") = false := by decide
  have i200 : isInformational 200 = false := by decide
  have n204 : ((200 : Nat) == 204) = false := by decide
  have n304 : ((200 : Nat) == 304) = false := by decide
  simp only [Bool.not_false, Bool.true_and, nH, nC, i200, n204, n304, Bool.or_self,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- `bodiless` after `asked`: when items 1 and 2 of RFC 9112 6.3 decide a
response's body (the request was HEAD, the status is 1xx, 204 or 304, or a
2xx answers CONNECT), it gives the kind `framingF` gives, whatever the
fields. Otherwise it gives nothing, and `framingF` is what the fields alone
say: its result for a context where items 1 and 2 do not apply. -/
theorem bodiless_spec (ch : Choices) (m : Slice U8) (status : U16) (fs : List Field) :
    ∃ a, http1.head.asked m = ok a ∧
      ((∃ k k', http1.head.bodiless a status = ok (some k) ∧
          framingF ch ⟨false, sb m, status.val, fs⟩ = .ok k' ∧ KindAgrees k k') ∨
       (http1.head.bodiless a status = ok none ∧
          framingF ch ⟨false, sb m, status.val, fs⟩ = framingF ch ⟨false, [], 200, fs⟩)) := by
  have hHC : str "HEAD" ≠ str "CONNECT" := by decide
  have nH : (([] : Bytes) == str "HEAD") = false := by decide
  have nC : (([] : Bytes) == str "CONNECT") = false := by decide
  have i200 : isInformational 200 = false := by decide
  have s200 : isSuccessful 200 = true := by decide
  have n101 : ((200 : Nat) == 101) = false := by decide
  have n204 : ((200 : Nat) == 204) = false := by decide
  have n304 : ((200 : Nat) == 304) = false := by decide
  -- The method, as two Booleans: which of HEAD and CONNECT it is.
  obtain ⟨a, ha, bH, bC, hb, hbH, hbC, hb_a⟩ : ∃ a, http1.head.asked m = ok a ∧
      ∃ bH bC : Bool, (bH && bC) = false ∧ (sb m == str "HEAD") = bH ∧
        (sb m == str "CONNECT") = bC ∧
        a = (if bH then .Head else if bC then .Connect else .Other) := by
    refine ⟨_, asked_spec m, (sb m == str "HEAD"), (sb m == str "CONNECT"), ?_, rfl, rfl, ?_⟩
    · by_cases hH : sb m = str "HEAD"
      · simp [hH, hHC]
      · simp [hH]
    · by_cases hH : sb m = str "HEAD"
      · simp [hH]
      · by_cases hC : sb m = str "CONNECT" <;> simp [hH, hC]
  refine ⟨a, ha, ?_⟩
  subst hb_a
  rw [framingF_response]
  generalize framingF ch ⟨false, [], 200, fs⟩ = T
  rw [Http1DecoderBody.bodiless_eq]
  dsimp only
  simp only [hbH, hbC, inf_eq, suc_eq, eq204, eq304, eq101]
  clear hbH hbC ha hHC nH nC i200 s200 n101 n204 n304
  have f101 := status_101 status.val
  have f204 := status_204 status.val
  have f304 := status_304 status.val
  have fis := status_inf_suc status.val
  generalize isInformational status.val = i at *
  generalize isSuccessful status.val = s at *
  generalize (status.val == 101) = e101 at *
  generalize (status.val == 204) = e204 at *
  generalize (status.val == 304) = e304 at *
  cases bH <;> cases bC <;> cases i <;> cases s <;> cases e101 <;> cases e204 <;>
    cases e304 <;> simp [KindAgrees] at hb fis f101 f204 f304 ⊢


/-! ## What follows a response (RFC 9112 6.3, 9.3) -/

/-- `follows`: what follows a response of kind `k` once its body is over, as
`responseBody` and `responseEnd` say: a tunnel or the new protocol after a
2xx to CONNECT or a 101, the close after a body that runs to the close or an
HTTP/1.0 response with Transfer-Encoding (`faultyFramingB`), else
`afterMessage` (the next response when the connection persists). -/
theorem follows_spec (ch : Choices) (sl : StatusLine) (fs : List Field)
    (k : http1.head.BodyKind) (k' : BodyKind) (hk : KindAgrees k k') :
    http1.head.follows k (faultyFramingB sl fs) (persistsB ch sl.version fs) =
      ok (afterShape (match k' with
        | .tunnel => if faultyFramingB sl fs then .close else .tunnel []
        | .switched => if faultyFramingB sl fs then .close else .switched []
        | .untilClose _ | .untilCloseOpaque => .close
        | _ => afterMessage ch sl fs [])) := by
  unfold http1.head.follows afterMessage
  cases k <;> cases k' <;> simp only [KindAgrees] at hk <;>
    cases faultyFramingB sl fs <;> cases persistsB ch sl.version fs <;> rfl

/-! ## Errors of a head that decodes -/

/-- A body length over `most` (RFC 9110 15.5.14, `Choices.maxContent`). -/
def lengthOver (most : Nat) : BodyKind → Bool
  | .length n => decide (n > most)
  | _ => false

/-- An authority-form target whose port is empty or over 65535 (RFC 9110
9.3.6). -/
def connectPortBad : Target → Bool
  | .authority _ p => !connectPortValidB p
  | _ => false

/-- An http or https absolute-form target without a host (RFC 9110 4.2.1,
4.2.2). -/
def httpHostBad : Target → Bool
  | .absolute u => !httpHostOkB u
  | _ => false

/-- The translated form is authority-form. -/
def isAuthority : http1.start.Form → Bool
  | .Authority => true
  | _ => false

/-- A translated framing outcome is the spec's: the same error, or the same
kind. A length over the reader's limit `most` is kept as `most` with
`exceeds` set (the spec keeps the length). -/
def KindResultAgrees (most : Nat) (exceeds : Bool) :
    core.result.Result http1.head.BodyKind http1.head.FramingError →
      Except FramingError BodyKind → Prop
  | .Err e, .error e' => framingErr e = e'
  | .Ok k, .ok k' =>
    match exceeds with
    | true => ∃ n, k' = .length n ∧ most < n
    | false => KindAgrees k k'
  | _, _ => False

/-- What `framing` gives agrees with `framingF` and the coding facts of the
fields: the outcome, whether the length is over `most`, the codings left on
the content, and the parameter and coding errors. The last four are read
only when the framing has no error, so they are stated for that case; and
`unknown` only when no chunked coding has parameters (that error comes
first). -/
structure FramedAgrees (most : Nat) (understood : TransferCoding → Bool)
    (framed : http1.head.Framed) (fs : List Field) (fr : Except FramingError BodyKind) :
    Prop where
  kind : KindResultAgrees most framed.exceeds framed.kind fr
  exceeds : framed.exceeds =
    (match fr with
     | .ok k => lengthOver most k
     | .error _ => false)
  codings : ∀ k', fr = .ok k' → framed.codings.val = (codingsOf k').length
  chunked_params : ∀ k', fr = .ok k' → framed.chunked_params = chunkedHasParamsB fs
  compression_params : ∀ k', fr = .ok k' →
    framed.compression_params = compressionHasParamsB fs
  unknown : ∀ k', fr = .ok k' → framed.chunked_params = false →
    framed.unknown = (codingsOf k').any (fun tc => !understood tc)

/-- `exact_error`: the Host rules (RFC 9112 3.2), then the framing errors of
RFC 9112 6.3 items 4 and 5, as `headVerdict` orders them (`framingExact`). -/
theorem exact_error_spec (most : Nat) (understood : TransferCoding → Bool)
    (framed : http1.head.Framed) (fs : List Field) (fr : Except FramingError BodyKind)
    (hf : FramedAgrees most understood framed fs fr) (host : Bool) :
    ∃ r, http1.head.exact_error framed host = ok r ∧
      r.map requestErr =
        (if !host then some .host
         else match fr with
           | .error e => if framingExact e then some (.framing e) else none
           | .ok _ => none) := by
  have hk := hf.kind
  unfold http1.head.exact_error
  cases host
  · exact ⟨_, rfl, rfl⟩
  · cases hfk : framed.kind <;> rw [hfk] at hk <;> cases fr <;>
      simp only [KindResultAgrees] at hk
    · exact ⟨_, rfl, rfl⟩
    · rename_i e e'
      subst hk
      cases e <;> exact ⟨_, rfl, rfl⟩

/-- The lines read so far settle an error with an exact status
(`settled`): an overlong target (414), whitespace before a colon, an obs-fold
on a whole head (400), in `headVerdict`'s order. The hypotheses are what the
request-line and the field section were read as: `named` is that the
start-line is not empty, `long` that the target is over the limit
(`targetLongB`), and the section's flags are `wsColonLine` and `hasFoldB` over
the field lines. -/
theorem settled_spec (line : http1.start.RequestLine) («section» : http1.head.Section)
    (limits : http1.head.Limits) (named whole : Bool) (start : Bytes) (fls : List Bytes)
    (maxTarget : Nat)
    (hnamed : named = !start.isEmpty)
    (hlong : (line.words &&
        decide ((core.num.Usize.wrapping_sub line.target_end line.target_start).val >
          limits.max_target.val)) = targetLongB maxTarget start)
    (hws : «section».ws_colon = fls.any wsColonLine)
    (hfold : («section».fold && !«section».bare_cr) = hasFoldB fls) :
    ∃ r, http1.head.settled line «section» limits named whole = ok r ∧
      r.map requestErr =
        (if targetLongB maxTarget start then some .targetTooLong
         else if !start.isEmpty && fls.any wsColonLine then some .wsBeforeColon
         else if whole && !start.isEmpty && hasFoldB fls then some .obsFold
         else none) := by
  unfold http1.head.settled
  simp only [lift, bind_ok, GT.gt, UScalar.lt_equiv]
  rw [← hlong, ← hws, ← hfold, ← hnamed]
  generalize core.num.Usize.wrapping_sub line.target_end line.target_start = w
  cases line.words <;> cases named <;> cases whole <;> cases «section».ws_colon <;>
    cases «section».fold <;> cases «section».bare_cr <;>
    by_cases hl : limits.max_target.val < w.val <;>
    simp [hl, requestErr]

theorem settled_total (line : http1.start.RequestLine) («section» : http1.head.Section)
    (limits : http1.head.Limits) (started whole : Bool) :
    ∃ r, http1.head.settled line «section» limits started whole = ok r := by
  unfold http1.head.settled
  simp only [lift, Std.bind_ok]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩

theorem other_error_err (read : http1.head.RequestHead) (line : http1.start.RequestLine)
    (framed : http1.head.Framed) (limits : http1.head.Limits) (e : http1.head.FramingError)
    (hk : framed.kind = .Err e) :
    http1.head.other_error read line framed limits ≠ ok none := by
  unfold http1.head.other_error
  simp [hk]


/-- What the request-line was read as, in the facts `other_error` reads: the
form and port of the target, an http or https target's host and userinfo,
the version and the length of the method. The bridge of `start.rs` proves
these of `request_line` on a line that `parseRequestLine` reads as `rl`. -/
structure LineAgrees (line : http1.start.RequestLine) (rl : RequestLine) : Prop where
  port : (isAuthority line.target.form && !line.target.port_ok) = connectPortBad rl.target
  host : (line.target.http &&
      !(line.target.has_authority && line.target.host_end != line.target.host_start)) =
    httpHostBad rl.target
  version : specVersion line.version = rl.version
  method : line.method_end.val = rl.method.length
  userinfo : (line.target.http && line.target.userinfo) = targetUserinfoB rl.target

theorem dnot (x : Bool) : decide (¬ x = true) = !x := by cases x <;> rfl

/-- `other_error`: the errors of a head that decodes after the exact ones
and the size limits, as `headVerdict` gives them: a framing error, then the
CONNECT port, an http target without a host, the version, the method length,
userinfo, the coding parameters, an unknown coding, and the content over the
limit. `read.version` is the request-line's version, as `request_head`
writes it. -/
theorem other_error_spec (maxContent maxMethod : Nat) (understood : TransferCoding → Bool)
    (read : http1.head.RequestHead)
    (line : http1.start.RequestLine) (framed : http1.head.Framed) (limits : http1.head.Limits)
    (rl : RequestLine) (fs : List Field) (fr : Except FramingError BodyKind)
    (hl : LineAgrees line rl) (hread : read.version = line.version)
    (hf : FramedAgrees maxContent understood framed fs fr)
    (hmethod : limits.max_method.val = maxMethod) :
    ∃ r, http1.head.other_error read line framed limits = ok r ∧
      r.map requestErr =
        (match fr with
         | .error e => some (.framing e)
         | .ok kind =>
          if connectPortBad rl.target then some .connectPort
          else if httpHostBad rl.target then some .httpEmptyHost
          else if rl.version.major != 1 then some .versionNotSupported
          else if decide (rl.method.length > maxMethod) then some .methodTooLong
          else if targetUserinfoB rl.target then some .userinfo
          else if chunkedHasParamsB fs then some .chunkedParams
          else if compressionHasParamsB fs then some .compressionParams
          else if (codingsOf kind).any (fun tc => !understood tc) then some .unknownCoding
          else if lengthOver maxContent kind then some .contentTooLarge
          else none) := by
  have hk := hf.kind
  unfold http1.head.other_error
  cases hfk : framed.kind <;> rw [hfk] at hk <;> cases fr <;>
    simp only [KindResultAgrees] at hk
  · rename_i k k'
    have hp := hl.port
    have hh := hl.host
    have hui := hl.userinfo
    have hcp := hf.chunked_params k' rfl
    have hco := hf.compression_params k' rfl
    have hu := hf.unknown k' rfl
    have hx := hf.exceeds
    simp only at hx
    have hv : (read.version.major != 1#u8) = (rl.version.major != 1) := by
      rw [hread, ← hl.version]
      simp only [specVersion]
      rw [Bool.eq_iff_iff]
      simp only [bne_iff_ne, ne_eq]
      constructor <;> intro h1 h2 <;> apply h1 <;> scalar_tac
    have hm : (line.method_end > limits.max_method) ↔
        (rl.method.length > maxMethod) := by
      simp only [GT.gt, UScalar.lt_equiv, hl.method, hmethod]
    dsimp only
    rw [← hp, ← hh, ← hui, ← hcp, ← hco, ← hx, ← hv]
    simp only [decide_eq_true_eq, dnot, hm]
    generalize (codingsOf k').any (fun tc => !understood tc) = UN at hu ⊢
    have hok : ∀ (c : Prop) [Decidable c] (a b : Option http1.head.RequestError),
        (if c then (ok a : Result (Option http1.head.RequestError)) else ok b) =
          ok (if c then a else b) := by
      intro c _ a b
      split <;> rfl
    have hcases : framed.chunked_params = true ∨ framed.unknown = UN := by
      cases h : framed.chunked_params
      · exact Or.inr (hu h)
      · exact Or.inl rfl
    rcases hcases with hc0 | hc0 <;>
      cases hform : line.target.form <;>
      simp only [isAuthority, bind_ok, Bool.true_and, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, hok, hc0] <;>
      refine ⟨_, rfl, ?_⟩ <;>
      simp only [apply_ite (Option.map requestErr), Option.map_some, Option.map_none, requestErr]
  · rename_i e e'
    subst hk
    exact ⟨_, rfl, rfl⟩


/-! ## The body length of a head (RFC 9112 6.3 items 3 to 8) -/

/-- What `field::transfer_encoding` read, as the reference reads the
Transfer-Encoding field of `fs` (`transferCodingsOf`): whether the value
is a list of transfer codings, whether chunked is the final one, how many
codings there are and how many are chunked, and the parameter errors. The
bridge of `field.rs` proves it. -/
def TeAgrees (found : http1.field.TransferEncoding) (fs : List Field) : Prop :=
  match transferCodingsOf fs with
  | none => found.valid = false
  | some tcs =>
    found.valid = true ∧ found.chunked_final = chunkedFinal tcs ∧
      found.count.val = tcs.length ∧ found.chunked.val = (tcs.filter isChunked).length ∧
      found.chunked_params = chunkedHasParamsB fs ∧
      found.compression_params = compressionHasParamsB fs

/-- What `field::content_length` read, as the reference reads the
Content-Length field of `fs` (`contentLengthF`), with lengths over `most`
reported as `Exceeds`. The bridge of `field.rs` proves it. -/
def ClAgrees (ch : Choices) (most : Nat) : http1.field.ContentLength → List Field → Prop
  | .Absent, fs => contentLengthF ch fs = .absent
  | .Value n, fs => contentLengthF ch fs = .value n.val ∧ n.val ≤ most
  | .Exceeds, fs => ∃ n, contentLengthF ch fs = .value n ∧ most < n
  | .Repeated, fs => contentLengthF ch fs = .rejected
  | .Invalid, fs => contentLengthF ch fs = .invalid

/-- `framingF` where items 1 and 2 do not apply: the fields alone. -/
theorem framingF_fields (ch : Choices) (r : Bool) (fs : List Field) :
    framingF ch ⟨r, [], 200, fs⟩ =
      match combinedValue fs (str "Transfer-Encoding") with
      | some tv =>
        if decide (countOf fs (str "Content-Length") > 0) && ch.bothClTe == .reject then
          .error .bothClTe
        else
          match parseTransferEncoding tv with
          | none =>
            if !r && ch.invalidTeUntilClose then .ok .untilCloseOpaque
            else .error .invalidTransferEncoding
          | some tcs =>
            if chunkedFinal tcs then .ok (.chunked tcs.dropLast)
            else if r then .error .teNotChunkedFinal
            else .ok (.untilClose tcs)
      | none =>
        match contentLengthF ch fs with
        | .invalid => .error .invalidContentLength
        | .rejected => .error .repeatedClRejected
        | .value n => .ok (.length n)
        | .absent => if r then .ok .none else .ok (.untilClose []) := by
  cases r <;> rfl

/-- A request's framing does not read the method or status. -/
theorem framingF_request (ch : Choices) (m : Bytes) (st : Nat) (fs : List Field) :
    framingF ch ⟨true, m, st, fs⟩ = framingF ch ⟨true, [], 200, fs⟩ := rfl

/-- Some coding other than the final chunked one is not chunked, read two
ways: the translation compares how many codings are chunked with how many
there are; the reference asks whether a coding before the final one is not
understood. The two agree when no chunked coding has parameters. -/
theorem unknown_chunked (understood : TransferCoding → Bool)
    (hund : ∀ tc, understood tc = (isChunked tc && tc.params.isEmpty))
    (tcs : List TransferCoding) (hfin : chunkedFinal tcs = true)
    (hpar : tcs.any (fun tc => isChunked tc && !tc.params.isEmpty) = false) :
    decide ((tcs.filter isChunked).length ≠ tcs.length) =
      tcs.dropLast.any (fun tc => !understood tc) := by
  have hne : tcs ≠ [] := by
    intro h; subst h; simp [chunkedFinal] at hfin
  have hlast : isChunked (tcs.getLast hne) = true := by
    unfold chunkedFinal at hfin
    rw [List.getLast?_eq_some_getLast hne] at hfin
    exact hfin
  have hsplit := List.dropLast_append_getLast hne
  have hund' : ∀ tc ∈ tcs, (!understood tc) = !isChunked tc := by
    intro tc htc
    rw [hund]
    have := List.any_eq_false.mp hpar tc htc
    cases hc : isChunked tc <;> simp_all
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Ne, List.length_filter_eq_length_iff, List.any_eq_true]
  constructor
  · intro h
    simp only [not_forall] at h
    obtain ⟨tc, htc, hn⟩ := h
    refine ⟨tc, ?_, ?_⟩
    · rw [← hsplit] at htc
      rcases List.mem_append.mp htc with h1 | h1
      · exact h1
      · simp only [List.mem_singleton] at h1
        subst h1
        exact absurd hlast hn
    · rw [hund' tc htc]
      simpa using hn
  · rintro ⟨tc, htc, hn⟩ hall
    have htc' : tc ∈ tcs := List.mem_of_mem_dropLast htc
    rw [hund' tc htc'] at hn
    simp [hall tc htc'] at hn

theorem first_of_spec («section» : http1.head.Section) (known : U8) :
    http1.head.first_of «section» known =
      ok (UScalar.cast .Usize («section».first.val[known.val]?.getD 0#u32)) := by
  unfold http1.head.first_of
  simp only [lift, bind_ok, Http1Bridge.word_spec, Std.Array.val_to_slice]
  congr 3
  rw [UScalar.cast_val_mod_pow_greater_numBits_eq]
  simp only [UScalarTy.numBits]
  cases System.Platform.numBits_eq <;> simp [*]

theorem lines_of_spec («section» : http1.head.Section) (known : U8) :
    http1.head.lines_of «section» known =
      ok (UScalar.cast .Usize («section».lines.val[known.val]?.getD 0#u32)) := by
  unfold http1.head.lines_of
  simp only [lift, bind_ok, Http1Bridge.word_spec, Std.Array.val_to_slice]
  congr 3
  rw [UScalar.cast_val_mod_pow_greater_numBits_eq]
  simp only [UScalarTy.numBits]
  cases System.Platform.numBits_eq <;> simp [*]


/-- `framing`: the body length of a message by its Transfer-Encoding and
Content-Length fields, RFC 9112 6.3 items 3 to 8, as `framingF` gives it
where items 1 and 2 do not apply, for the strict choices (both fields
refused, an invalid Transfer-Encoding an error). It reads the fields
through the section's first line of each (`te`, `cl`, zero for none) and
what `field::transfer_encoding` and `field::content_length` read there. -/
theorem framing_spec (ch : Choices) (hboth : ch.bothClTe = .reject)
    (hinv : ch.invalidTeUntilClose = false)
    (understood : TransferCoding → Bool)
    (hund : ∀ tc, understood tc = (isChunked tc && tc.params.isEmpty))
    (bytes : Slice U8) (rows : Slice http1.lines.Row) («section» : http1.head.Section)
    (request sender : Bool) (most : U64) (fs : List Field) (te cl : Usize)
    (hte_at : http1.head.first_of «section» http1.field.TRANSFER_ENCODING = ok te)
    (hcl_at : http1.head.first_of «section» http1.field.CONTENT_LENGTH = ok cl)
    (hteP : te ≠ 0#usize ↔ (combinedValue fs (str "Transfer-Encoding")).isSome)
    (hclP : cl ≠ 0#usize ↔ countOf fs (str "Content-Length") > 0)
    (hte : (combinedValue fs (str "Transfer-Encoding")).isSome →
      ∃ found, http1.field.transfer_encoding bytes rows te sender = ok found ∧
        TeAgrees found fs)
    (hcl : combinedValue fs (str "Transfer-Encoding") = none →
      ∃ r, http1.field.content_length bytes rows cl most = ok r ∧ ClAgrees ch most.val r fs) :
    ∃ framed, http1.head.framing bytes rows «section» request sender most = ok framed ∧
      FramedAgrees most.val understood framed fs (framingF ch ⟨request, [], 200, fs⟩) := by
  unfold http1.head.framing
  rw [hte_at, hcl_at]
  simp only [bind_ok]
  rw [framingF_fields]
  cases hcv : combinedValue fs (str "Transfer-Encoding") with
  | none =>
    have hte0 : te = 0#usize := by
      by_contra h
      have := hteP.mp h
      rw [hcv] at this
      simp at this
    have hno : transferCodingsOf fs = none := by simp [transferCodingsOf, hcv]
    have hcp : chunkedHasParamsB fs = false := by simp [chunkedHasParamsB, hno]
    have hco : compressionHasParamsB fs = false := by simp [compressionHasParamsB, hno]
    obtain ⟨r, hr, hra⟩ := hcl hcv
    subst hte0
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hr, bind_ok]
    cases r <;> simp only [ClAgrees] at hra
    · rw [hra]
      cases request <;>
        exact ⟨_, rfl, ⟨by simp [KindResultAgrees, KindAgrees], by simp [lengthOver],
          by simp [codingsOf], by simp [hcp], by simp [hco], by simp [codingsOf]⟩⟩
    · rename_i n
      obtain ⟨hv, hle⟩ := hra
      rw [hv]
      exact ⟨_, rfl, ⟨by simp [KindResultAgrees, KindAgrees], by simp [lengthOver]; omega,
        by simp [codingsOf], by simp [hcp], by simp [hco], by simp [codingsOf]⟩⟩
    · obtain ⟨n, hv, hlt⟩ := hra
      rw [hv]
      exact ⟨_, rfl, ⟨⟨n, rfl, hlt⟩, by simp [lengthOver]; omega,
        by simp [codingsOf], by simp [hcp], by simp [hco], by simp [codingsOf]⟩⟩
    · rw [hra]
      exact ⟨_, rfl, ⟨rfl, rfl, by simp, by simp, by simp, by simp⟩⟩
    · rw [hra]
      exact ⟨_, rfl, ⟨rfl, rfl, by simp, by simp, by simp, by simp⟩⟩
  | some tv =>
    have hte1 : te ≠ 0#usize := hteP.mpr (by simp [hcv])
    have hne : (te != 0#usize) = true := by simpa using hte1
    simp only [hne, ↓reduceIte, hboth]
    by_cases hc : countOf fs (str "Content-Length") > 0
    · have hcl1 : (cl != 0#usize) = true := by simpa using hclP.mpr hc
      simp only [hcl1, ↓reduceIte, hc, decide_true, Bool.true_and]
      exact ⟨_, rfl, ⟨rfl, rfl, by simp, by simp, by simp, by simp⟩⟩
    · have hcl0 : cl = 0#usize := by
        by_contra h
        exact hc (hclP.mp h)
      subst hcl0
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hc, decide_false, Bool.false_and]
      obtain ⟨found, hf, hfa⟩ := hte (by simp [hcv])
      rw [hf]
      simp only [bind_ok]
      have htc : transferCodingsOf fs = parseTransferEncoding tv := by
        simp [transferCodingsOf, hcv]
      unfold TeAgrees at hfa
      rw [htc] at hfa
      cases hp : parseTransferEncoding tv with
      | none =>
        rw [hp] at hfa
        simp only [hfa, Bool.false_eq_true, ↓reduceIte, hinv, Bool.and_false]
        exact ⟨_, rfl, ⟨rfl, rfl, by simp, by simp, by simp, by simp⟩⟩
      | some tcs =>
        rw [hp] at hfa
        obtain ⟨hv, hfin, hcount, hchunked, hcp, hco⟩ := hfa
        have hcpB : chunkedHasParamsB fs =
            tcs.any (fun tc => isChunked tc && !tc.params.isEmpty) := by
          simp [chunkedHasParamsB, htc, hp]
        simp only [hv, ↓reduceIte, hfin]
        cases hcf : chunkedFinal tcs
        · cases request
          · refine ⟨_, rfl, ⟨by simp [KindResultAgrees, KindAgrees], by simp [lengthOver],
              ?_, ?_, ?_, ?_⟩⟩
            · intro k' hk'; cases hk'; simp [codingsOf, hcount]
            · intro k' _; exact hcp
            · intro k' _; exact hco
            · intro k' hk' hc0
              cases hk'
              rw [hcp, hcpB] at hc0
              simp only [codingsOf]
              rw [Bool.eq_iff_iff]
              simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, hchunked, hcount,
                List.any_eq_true]
              rw [List.length_filter_eq_length_iff]
              constructor
              · intro h
                simp only [not_forall] at h
                obtain ⟨tc, htc, hn⟩ := h
                refine ⟨tc, htc, ?_⟩
                rw [hund]
                simp [hn]
              · rintro ⟨tc, htc, hn⟩ hall
                have h1 := hall tc htc
                have h2 := List.any_eq_false.mp hc0 tc htc
                rw [hund, h1] at hn
                rw [h1] at h2
                cases hpe : tc.params.isEmpty <;> simp [hpe] at hn h2
          · exact ⟨_, rfl, ⟨rfl, rfl, by simp, by simp, by simp, by simp⟩⟩
        · simp only [↓reduceIte, lift, bind_ok]
          have hne' : tcs ≠ [] := by
            intro h; subst h; simp [chunkedFinal] at hcf
          have hlen : 1 ≤ found.count.val := by
            rw [hcount]
            exact List.length_pos_iff.mpr hne'
          refine ⟨_, rfl, ⟨by simp [KindResultAgrees, KindAgrees], by simp [lengthOver],
            ?_, ?_, ?_, ?_⟩⟩
          · intro k' hk'
            cases hk'
            simp only [codingsOf, List.length_dropLast, ← hcount]
            exact Http1Bridge.wsub_val _ _ (by simpa using hlen)
          · intro k' _; exact hcp
          · intro k' _; exact hco
          · intro k' hk' hc0
            cases hk'
            rw [hcp, hcpB] at hc0
            simp only [codingsOf]
            rw [← unknown_chunked understood hund tcs hcf hc0]
            rw [← hchunked, ← hcount]
            by_cases h : found.chunked = found.count
            · simp [h]
            · have hv : found.chunked.val ≠ found.count.val := fun e => h (UScalar.eq_of_val_eq e)
              simp [h, hv]



theorem section_EMPTY_eq :
    http1.head.Section.EMPTY =
      ⟨false, false, false, false, false, false,
        Array.repeat 8#usize 0#u32, Array.repeat 8#usize 0#u32, Array.repeat 8#usize 0#u32⟩ := by
  unfold http1.head.Section.EMPTY; rfl

theorem first_of_EMPTY (known : U8) (hk : known.val < 8) :
    http1.head.first_of http1.head.Section.EMPTY known = ok 0#usize := by
  rw [first_of_spec]
  have h8 : known.val < (8#usize : Usize).val := hk
  simp only [section_EMPTY_eq, Std.Array.repeat_val, List.getElem?_replicate, h8,
    ↓reduceIte, Option.getD_some]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  rfl

theorem lines_of_EMPTY (known : U8) (hk : known.val < 8) :
    http1.head.lines_of http1.head.Section.EMPTY known = ok 0#usize := by
  rw [lines_of_spec]
  have h8 : known.val < (8#usize : Usize).val := hk
  simp only [section_EMPTY_eq, Std.Array.repeat_val, List.getElem?_replicate, h8,
    ↓reduceIte, Option.getD_some]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  rfl

theorem framing_empty (bytes : Slice U8) (rows : Slice http1.lines.Row)
    («section» : http1.head.Section) (request sender : Bool) (most : U64)
    (hcl : http1.head.first_of «section» http1.field.CONTENT_LENGTH = ok 0#usize)
    (hte : http1.head.first_of «section» http1.field.TRANSFER_ENCODING = ok 0#usize)
    (habs : http1.field.content_length bytes rows 0#usize most = ok .Absent) :
    http1.head.framing bytes rows «section» request sender most =
      ok ⟨.Ok (if request then .None else .UntilClose), false, 0#usize, false, false,
        0#usize, false⟩ := by
  unfold http1.head.framing
  rw [hcl, hte]
  simp only [bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, habs]
  cases request <;> rfl

theorem framing_te_ok (bytes : Slice U8) (rows : Slice http1.lines.Row)
    (sec : http1.head.Section) (req sender : Bool) (most : U64)
    (framed : http1.head.Framed) (kind : http1.head.BodyKind)
    (hf : http1.head.framing bytes rows sec req sender most = ok framed)
    (hk : framed.kind = .Ok kind) :
    ∃ te : Usize, http1.head.first_of sec http1.field.TRANSFER_ENCODING = ok te ∧
      (te.val = 0 → kind ≠ .Chunked) ∧
      (te.val ≠ 0 → ∃ tf, http1.field.transfer_encoding bytes rows te sender = ok tf ∧
        tf.valid = true ∧ (tf.chunked_final = true ↔ kind = .Chunked) ∧
        (kind = .Chunked ∨ kind = .UntilClose)) := by
  unfold http1.head.framing at hf
  obtain ⟨lengths, -, hf⟩ := Http1DecoderBody.bind_eq_ok.mp hf
  obtain ⟨te, hte, hf⟩ := Http1DecoderBody.bind_eq_ok.mp hf
  refine ⟨te, hte, ?_⟩
  split at hf
  · rename_i hte0
    have hne : te.val ≠ 0 := by
      intro h0
      simp [show te = 0#usize from UScalar.eq_of_val_eq (by rw [h0]; rfl)] at hte0
    refine ⟨fun h0 => absurd h0 hne, fun _ => ?_⟩
    split at hf
    · simp only [ok.injEq] at hf; subst hf; simp at hk
    obtain ⟨tf, htf, hf⟩ := Http1DecoderBody.bind_eq_ok.mp hf
    refine ⟨tf, htf, ?_⟩
    split at hf
    · rename_i hvalid
      refine ⟨hvalid, ?_⟩
      split at hf
      · rename_i hcf
        simp only [lift, bind_ok, ok.injEq] at hf; subst hf; simp at hk; subst hk
        exact ⟨by simp [hcf], Or.inl rfl⟩
      · rename_i hcf
        split at hf
        · simp only [ok.injEq] at hf; subst hf; simp at hk
        · simp only [ok.injEq] at hf; subst hf; simp at hk; subst hk
          exact ⟨by simp [hcf], Or.inr rfl⟩
    · simp only [ok.injEq] at hf; subst hf; simp at hk
  · rename_i hte0
    have h0 : te.val = 0 := by simpa using hte0
    refine ⟨fun _ => ?_, fun hne => absurd h0 hne⟩
    obtain ⟨cl, -, hf⟩ := Http1DecoderBody.bind_eq_ok.mp hf
    cases cl <;> dsimp only at hf <;> (try split at hf) <;> simp only [ok.injEq] at hf <;>
      subst hf <;> simp at hk <;> subst hk <;> simp

/-! ## The field section: which lines are which known field -/

/-- `lines::row` (as `head.rs` reads rows): the row at an index, or the
empty row past the end. -/
theorem row_eq (rows : Slice http1.lines.Row) (i : Usize) :
    http1.lines.row rows i = ok (rows.val[i.val]?.getD http1.lines.Row.EMPTY) :=
  Http1BridgeLines.row_spec rows i

/-- `lines::set_row`: the row written at an index inside the table. -/
theorem set_row_eq (rows : Slice http1.lines.Row) (i : Usize) (r : http1.lines.Row) :
    ∃ out, http1.lines.set_row rows i r = ok out ∧ out.val = rows.val.set i.val r :=
  Http1BridgeLines.set_row_spec rows i r

/-- A word of a section's table: the number at an index, zero past the end. -/
def wordAt {n : Usize} (a : Std.Array U32 n) (k : Nat) : U32 := a.val[k]?.getD 0#u32

theorem wordAt_eq {n : Usize} (a : Std.Array U32 n) (k : Nat) :
    a.val[k]?.getD 0#u32 = wordAt a k := rfl

/-- A row number widened to a position keeps its value. -/
theorem cast32 (w : U32) : (UScalar.cast .Usize w).val = w.val := by
  rw [UScalar.cast_val_mod_pow_greater_numBits_eq]
  simp only [UScalarTy.numBits]
  cases System.Platform.numBits_eq <;> simp [*]

theorem set_word_array {n : Usize} (a : Std.Array U32 n) (k : Usize) (w : U32) :
    ∃ s, http1.class.set_word (Std.Array.to_slice a) k w = ok s ∧
      (Std.Array.from_slice a s).val = a.val.set k.val w := by
  obtain ⟨s, hs, hv⟩ := Http1Bridge.set_word_spec (Std.Array.to_slice a) k w
  refine ⟨s, hs, ?_⟩
  rw [Std.Array.from_slice_val]
  · rw [hv, Std.Array.val_to_slice]
  · rw [hv, List.length_set, Std.Array.val_to_slice]
    exact a.property

/-- `link`: row `number` (counted from one) is the next line of known field
`known`. Nothing changes for a line of no known field. Otherwise the field's
first line is set when it had none, else its last line so far is chained to
this one; this line becomes its last, and its line count goes up by one. -/
theorem link_spec (out : http1.head.Section) (rows : Slice http1.lines.Row) (known : Usize)
    (number : U32) :
    ∃ out' rows', http1.head.link out rows known number = ok (out', rows') ∧
      out'.bad = out.bad ∧ out'.ws_colon = out.ws_colon ∧
      out'.continuation = out.continuation ∧ out'.leading = out.leading ∧
      out'.fold = out.fold ∧ out'.bare_cr = out.bare_cr ∧
      (known.val = 0 → out'.first = out.first ∧ out'.last = out.last ∧
        out'.lines = out.lines ∧ rows' = rows) ∧
      (known.val ≠ 0 →
        out'.first.val = (if wordAt out.last known.val = 0#u32 then
            out.first.val.set known.val number else out.first.val) ∧
        out'.last.val = out.last.val.set known.val number ∧
        out'.lines.val = out.lines.val.set known.val
          (core.num.U32.wrapping_add (wordAt out.lines known.val) 1#u32) ∧
        rows'.val = (if wordAt out.last known.val = 0#u32 then rows.val
          else rows.val.set ((wordAt out.last known.val).val - 1)
            { rows.val[(wordAt out.last known.val).val - 1]?.getD http1.lines.Row.EMPTY with
              next := number })) := by
  unfold http1.head.link
  by_cases h0 : known = 0#usize
  · have hv : known.val = 0 := by rw [h0]; rfl
    simp only [h0, ↓reduceIte]
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
      fun h => (h (by simp)).elim⟩
  · have hv : known.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
    generalize (1#u32 : U32) = one
    simp only [h0, ↓reduceIte, lift, bind_ok, Http1Bridge.word_spec, Std.Array.val_to_slice,
      Std.Array.to_slice_mut, wordAt_eq]
    obtain ⟨s2, hs2, hv2⟩ := set_word_array out.last known number
    obtain ⟨s5, hs5, hv5⟩ := set_word_array out.lines known
      (core.num.U32.wrapping_add (wordAt out.lines known.val) one)
    by_cases hl : wordAt out.last known.val = 0#u32
    · obtain ⟨s1, hs1, hv1⟩ := set_word_array out.first known number
      refine ⟨(⟨out.bad, out.ws_colon, out.continuation, out.leading, out.fold, out.bare_cr,
          Std.Array.from_slice out.first s1, Std.Array.from_slice out.last s2,
          Std.Array.from_slice out.lines s5⟩ : http1.head.Section),
        rows, ?_, rfl, rfl, rfl, rfl, rfl, rfl, fun h => absurd h hv,
        fun _ => ⟨by simp only [hl, ↓reduceIte]; exact hv1, hv2, hv5, by simp [hl]⟩⟩
      simp [hl, hs1, hs2, hs5]
    · have hpos : 1 ≤ (wordAt out.last known.val).val := by
        have : (wordAt out.last known.val).val ≠ 0 := fun e => hl (UScalar.eq_of_val_eq (by simpa using e))
        omega
      have hidx : (core.num.Usize.wrapping_sub
          (UScalar.cast .Usize (wordAt out.last known.val)) 1#usize).val =
          (wordAt out.last known.val).val - 1 := by
        rw [Http1Bridge.wsub_val _ _ (by rw [cast32]; simpa using hpos), cast32]
        rfl
      obtain ⟨r2, hr2, hvr⟩ := set_row_eq rows
        (core.num.Usize.wrapping_sub (UScalar.cast .Usize (wordAt out.last known.val)) 1#usize)
        { rows.val[(core.num.Usize.wrapping_sub
            (UScalar.cast .Usize (wordAt out.last known.val)) 1#usize).val]?.getD
              http1.lines.Row.EMPTY with next := number }
      refine ⟨(⟨out.bad, out.ws_colon, out.continuation, out.leading, out.fold, out.bare_cr,
          out.first, Std.Array.from_slice out.last s2, Std.Array.from_slice out.lines s5⟩ :
          http1.head.Section),
        r2, ?_, rfl, rfl, rfl, rfl, rfl, rfl, fun h => absurd h hv,
        fun _ => ⟨by simp [hl], hv2, hv5, by rw [hvr, hidx]; simp [hl]⟩⟩
      simp only at hr2
      rw [hidx] at hr2
      simp only [hl, ↓reduceIte, bind_ok, row_eq, hidx, hr2]
      simp [hs2, hs5]

#print axioms is_10_eq
#print axioms at_least_11_eq
#print axioms persists_spec
#print axioms asked_spec
#print axioms framingF_response
#print axioms bodiless_spec
#print axioms follows_spec
#print axioms exact_error_spec
#print axioms settled_spec
#print axioms other_error_spec
#print axioms framingF_fields
#print axioms framingF_request
#print axioms unknown_chunked
#print axioms first_of_spec
#print axioms lines_of_spec
#print axioms framing_spec
#print axioms row_eq
#print axioms set_row_eq
#print axioms link_spec

end Http1Bridge.Head
