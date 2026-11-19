import FictionetProtoHttp1
import Http1BridgeClass
import Http1Reference.Client

/-! # Bridge: `head.rs`, the decisions

`protocols/http1/src/http1/head.rs` reads a complete head in two passes: the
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
open Http1Spec.Interface (DecoderConfig)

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
  unfold http1.start.Version.is_10
  congr 1
  simp only [specVersion, http10, UScalar.eq_equiv]
  by_cases h1 : v.major.val = 1 <;> by_cases h0 : v.minor.val = 0 <;> simp [h1, h0]

theorem at_least_11_eq (v : http1.start.Version) :
    http1.start.Version.at_least_11 v = ok (specVersion v).atLeast11 := by
  unfold http1.start.Version.at_least_11
  congr 1
  simp only [specVersion, Version.atLeast11, UScalar.eq_equiv, GE.ge, UScalar.le_equiv]
  by_cases h1 : v.major.val = 1 <;> by_cases h0 : 1 ≤ v.minor.val <;> simp [h1, h0]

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
  unfold http1.head.bodiless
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
the content, and the parameter and coding errors. `unknown` is only read when
no chunked coding has parameters (that error comes first), so it is stated
under that condition. -/
structure FramedAgrees (most : Nat) (understood : TransferCoding → Bool)
    (framed : http1.head.Framed) (fs : List Field) (fr : Except FramingError BodyKind) :
    Prop where
  kind : KindResultAgrees most framed.exceeds framed.kind fr
  exceeds : framed.exceeds =
    (match fr with
     | .ok k => lengthOver most k
     | .error _ => false)
  codings : ∀ k', fr = .ok k' → framed.codings.val = (codingsOf k').length
  chunked_params : framed.chunked_params = chunkedHasParamsB fs
  compression_params : framed.compression_params = compressionHasParamsB fs
  unknown : ∀ k', fr = .ok k' → framed.chunked_params = false →
    framed.unknown = (codingsOf k').any (fun tc => !understood tc)

/-- `exact_error`: the Host rules (RFC 9112 3.2), then the framing errors of
RFC 9112 6.3 items 4 and 5, as `judgeHead` orders them (`framingExact`). -/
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
on a whole head (400), in `judgeHead`'s order. The hypotheses are what the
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
and the size limits, as `judgeHead` gives them: a framing error, then the
CONNECT port, an http target without a host, the version, the method length,
userinfo, the coding parameters, an unknown coding, and the content over the
limit. `read.version` is the request-line's version, as `request_head`
writes it. -/
theorem other_error_spec (cfg : DecoderConfig) (read : http1.head.RequestHead)
    (line : http1.start.RequestLine) (framed : http1.head.Framed) (limits : http1.head.Limits)
    (rl : RequestLine) (fs : List Field) (fr : Except FramingError BodyKind)
    (hl : LineAgrees line rl) (hread : read.version = line.version)
    (hf : FramedAgrees cfg.choices.maxContent cfg.understood framed fs fr)
    (hmethod : limits.max_method.val = cfg.limits.maxMethod) :
    ∃ r, http1.head.other_error read line framed limits = ok r ∧
      r.map requestErr =
        (match fr with
         | .error e => some (.framing e)
         | .ok kind =>
          if connectPortBad rl.target then some .connectPort
          else if httpHostBad rl.target then some .httpEmptyHost
          else if rl.version.major != 1 then some .versionNotSupported
          else if decide (rl.method.length > cfg.limits.maxMethod) then some .methodTooLong
          else if targetUserinfoB rl.target then some .userinfo
          else if chunkedHasParamsB fs then some .chunkedParams
          else if compressionHasParamsB fs then some .compressionParams
          else if (codingsOf kind).any (fun tc => !cfg.understood tc) then some .unknownCoding
          else if lengthOver cfg.choices.maxContent kind then some .contentTooLarge
          else none) := by
  have hk := hf.kind
  unfold http1.head.other_error
  cases hfk : framed.kind <;> rw [hfk] at hk <;> cases fr <;>
    simp only [KindResultAgrees] at hk
  · rename_i k k'
    have hp := hl.port
    have hh := hl.host
    have hui := hl.userinfo
    have hcp := hf.chunked_params
    have hco := hf.compression_params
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
        (rl.method.length > cfg.limits.maxMethod) := by
      simp only [GT.gt, UScalar.lt_equiv, hl.method, hmethod]
    dsimp only
    rw [← hp, ← hh, ← hui, ← hcp, ← hco, ← hx, ← hv]
    simp only [decide_eq_true_eq, dnot, hm]
    generalize (codingsOf k').any (fun tc => !cfg.understood tc) = UN at hu ⊢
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

end Http1Bridge.Head
