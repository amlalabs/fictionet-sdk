module

public import JoseProofs.Top.FieldsRfc
public import JoseProofs.Top.UriRfc

/-!
# The translated claim validation meets RFC 7519

Stated over the RFC spec alone (`rfc/jose`, `JoseProtoSpec`):

* `validate_claims_rfc`: every claims object the translated
  `validate_claims` accepts meets the RFC 7519 §4.1 grammar
  (`ClaimsGrammar`) and the recipient's RFC 7519 §§4.1.1–4.1.5 checks
  (`ClaimsValid`) with the RFC 3986 URI grammar for `StringOrURI`: `iss`,
  `sub` and every `aud` value are `StringOrURI`, a present `aud` names the
  recipient, the current time is before `exp` and at or after `nbf`.

As in `JoseFieldsRfc`, the JSON object the Rust reads through its
`JsonObject` trait is described by the RFC's `Object` and a map from the
trait's handles to RFC `Value`s.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JoseProtoSpec JoseCodec JoseJwkRfc

namespace JoseClaimsRfc

theorem lit_iss : (Array.to_slice (Array.make 3#usize [105#u8, 115#u8, 115#u8])).val = utf8 "iss" := by
  decide
theorem lit_sub : (Array.to_slice (Array.make 3#usize [115#u8, 117#u8, 98#u8])).val = utf8 "sub" := by
  decide
theorem lit_aud : (Array.to_slice (Array.make 3#usize [97#u8, 117#u8, 100#u8])).val = utf8 "aud" := by
  decide
theorem lit_exp : (Array.to_slice (Array.make 3#usize [101#u8, 120#u8, 112#u8])).val = utf8 "exp" := by
  decide
theorem lit_nbf : (Array.to_slice (Array.make 3#usize [110#u8, 98#u8, 102#u8])).val = utf8 "nbf" := by
  decide

/-- A `?` on a success continues with its value. -/
theorem continue_inv {E α β : Type} {x : α}
    {f : core.ops.control_flow.ControlFlow (core.result.Result Never E) α → Result β}
    {v : β} (h : (core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok x : core.result.Result α E) >>= f) = ok v) :
    f (.Continue x) = ok v := by
  obtain ⟨flow, run, h⟩ := bind_inv h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at run
  subst run
  exact h

section

variable {J : Type} (jsonImpl : json.JsonObject J) (doc : J) (source : Slice U8)
  (value : Usize → Value) (handle : Bytes → Option Usize)

/-- A string the translated `text_uri` accepts is a `StringOrURI`. -/
theorem text_uri_sound
    (copies : ∀ (i : Usize) (output final : Slice U8) (n : Usize),
      jsonImpl.copy_text doc source i output = ok (.Ok n, final) →
      final.length = output.length ∧ n.val ≤ output.length ∧ value i = .text (final.val.take n.val))
    (i : Usize) (text text' : Slice U8)
    (h : jwt.text_uri jsonImpl doc source i text = ok (.Ok (), text')) :
    ∃ t, value i = .text t ∧ StringOrURI Uri3986 t := by
  unfold jwt.text_uri at h
  obtain ⟨⟨r, text1⟩, copyRun, h⟩ := bind_inv h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok n =>
  obtain ⟨_, fits, meaning⟩ := copies _ _ _ _ copyRun
  replace h := continue_inv h
  simp only at h
  obtain ⟨piece, pieceRun, h⟩ := bind_inv h
  obtain ⟨view, viewRun, viewVal, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ text1 (by
      change n.val ≤ text1.val.length
      have := fits
      simp only [Slice.length] at *
      omega))
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst, viewRun] at pieceRun
  simp only [ok.injEq] at pieceRun
  subst pieceRun
  obtain ⟨b, bRun, h⟩ := bind_inv h
  cases b
  · simp at h
  have spelled : view.val = text1.val.take n.val := by
    change view.val = text1.val.slice 0 n.val at viewVal
    simp [viewVal, List.slice]
  refine ⟨_, meaning, ?_⟩
  rw [← spelled]
  exact JoseUriRfc.string_or_uri_rfc view bRun

/-- The `iss` or `sub` value the translated `claim_uri` accepts is a
`StringOrURI`. -/
theorem claim_uri_sound
    (member : ∀ fieldName : Slice U8, jsonImpl.member doc source fieldName = ok (handle fieldName.val))
    (copies : ∀ (i : Usize) (output final : Slice U8) (n : Usize),
      jsonImpl.copy_text doc source i output = ok (.Ok n, final) →
      final.length = output.length ∧ n.val ≤ output.length ∧ value i = .text (final.val.take n.val))
    (key text text' : Slice U8)
    (h : jwt.claim_uri jsonImpl doc source key text = ok (.Ok (), text')) :
    ∀ i, handle key.val = some i → ∃ t, value i = .text t ∧ StringOrURI Uri3986 t := by
  intro i found
  unfold jwt.claim_uri at h
  obtain ⟨o, oRun, h⟩ := bind_inv h
  rw [member, found, ok.injEq] at oRun
  subst oRun
  simp only at h
  exact text_uri_sound jsonImpl doc source value copies i text text' h

/-- Every element of an array the translated loop accepts is a `StringOrURI`. -/
theorem audience_loop_sound
    (copies : ∀ (i : Usize) (output final : Slice U8) (n : Usize),
      jsonImpl.copy_text doc source i output = ok (.Ok n, final) →
      final.length = output.length ∧ n.val ≤ output.length ∧ value i = .text (final.val.take n.val))
    (i : Usize) (ss : List Bytes)
    (elements : ∀ k : Usize, ∃ r, jsonImpl.element doc i k = ok r ∧
      r.map value = (ss[k.val]?).map .text)
    (index : Usize) (text text' : Slice U8)
    (h : jwt.audience_uris_loop jsonImpl index doc source text i = ok (.Ok (), text')) :
    ∀ k, index.val ≤ k → (inside : k < ss.length) → StringOrURI Uri3986 ss[k] := by
  rw [jwt.audience_uris_loop] at h
  obtain ⟨o, oRun, h⟩ := bind_inv h
  obtain ⟨r, rRun, rMeaning⟩ := elements index
  rw [rRun] at oRun
  simp only [ok.injEq] at oRun
  subst oRun
  intro k lo inside
  cases r with
  | none =>
    exfalso
    have : ss[index.val]? = none := by
      cases e : ss[index.val]? with
      | none => rfl
      | some _ => rw [e] at rMeaning; simp at rMeaning
    rw [List.getElem?_eq_none_iff] at this
    omega
  | some element =>
  simp only at h
  obtain ⟨⟨res, text1⟩, uriRun, h⟩ := bind_inv h
  cases res with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u =>
  cases u
  obtain ⟨t, isText, uri⟩ := text_uri_sound jsonImpl doc source value copies element text text1 uriRun
  have here : index.val < ss.length := by
    by_contra outside
    have : ss[index.val]? = none := by simp; omega
    rw [this] at rMeaning
    simp at rMeaning
  rcases Nat.lt_or_eq_of_le lo with later | same
  · replace h := continue_inv h
    simp only at h
    obtain ⟨index1, index1Run, h⟩ := bind_inv h
    have index1v := JoseUriRfc.add_ok index1Run
    replace index1v : index1.val = index.val + 1 := by scalar_tac
    exact audience_loop_sound copies i ss elements index1 text1 text' h k (by omega) inside
  · subst same
    rw [List.getElem?_eq_getElem here] at rMeaning
    simp only [Option.map_some, Option.some.injEq] at rMeaning
    rw [isText] at rMeaning
    simp only [Value.text.injEq] at rMeaning
    rw [← rMeaning]
    exact uri
termination_by ss.length - index.val
decreasing_by all_goals omega

/-- The audience values the translated `audience_uris` accepts are
`StringOrURI`. -/
theorem audience_uris_sound
    (member : ∀ fieldName : Slice U8, jsonImpl.member doc source fieldName = ok (handle fieldName.val))
    (kind : ∀ i, ∃ k : json.Kind, jsonImpl.kind doc i = ok k ∧
      match value i with
      | .text _ => k = .String
      | .number _ => k = .Number
      | .texts _ => k = .Array
      | .bool _ => k ≠ .String ∧ k ≠ .Number
      | .other => k ≠ .String ∧ k ≠ .Number)
    (copies : ∀ (i : Usize) (output final : Slice U8) (n : Usize),
      jsonImpl.copy_text doc source i output = ok (.Ok n, final) →
      final.length = output.length ∧ n.val ≤ output.length ∧ value i = .text (final.val.take n.val))
    (elements : ∀ i ss, value i = .texts ss → ∀ k : Usize, ∃ r, jsonImpl.element doc i k = ok r ∧
      r.map value = (ss[k.val]?).map .text)
    (text text' : Slice U8)
    (h : jwt.audience_uris jsonImpl doc source text = ok (.Ok (), text')) :
    ∀ i, handle (utf8 "aud") = some i →
      (∀ t, value i = .text t → StringOrURI Uri3986 t) ∧
      (∀ ss, value i = .texts ss → ∀ t ∈ ss, StringOrURI Uri3986 t) := by
  intro i found
  unfold jwt.audience_uris at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, oRun, h⟩ := bind_inv h
  rw [member, lit_aud, found, ok.injEq] at oRun
  subst oRun
  simp only at h
  obtain ⟨k, kRun, kMeaning⟩ := kind i
  obtain ⟨kk, kkRun, h⟩ := bind_inv h
  rw [kRun, ok.injEq] at kkRun
  subst kkRun
  obtain ⟨b, bRun, h⟩ := bind_inv h
  cases hv : value i with
  | text t =>
    rw [hv] at kMeaning
    simp only at kMeaning
    subst kMeaning
    simp only [ok.injEq] at bRun
    subst bRun
    simp only [↓reduceIte] at h
    obtain ⟨t', isText, uri⟩ := text_uri_sound jsonImpl doc source value copies i text text' h
    refine ⟨fun t'' same => ?_, fun _ wrong => by simp at wrong⟩
    rw [hv, Value.text.injEq] at isText
    rw [Value.text.injEq] at same
    rw [← same, isText]
    exact uri
  | texts ss =>
    rw [hv] at kMeaning
    simp only at kMeaning
    subst kMeaning
    simp only [ok.injEq] at bRun
    subst bRun
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨fun _ wrong => by simp at wrong, fun ss' same t member => ?_⟩
    rw [Value.texts.injEq] at same
    subst same
    obtain ⟨k, inside, rfl⟩ := List.getElem_of_mem member
    exact audience_loop_sound jsonImpl doc source value copies i ss (elements i ss hv) 0#usize text
      text' h k (by simp) inside
  | number q => exact ⟨fun _ wrong => by simp at wrong, fun _ wrong => by simp at wrong⟩
  | bool q => exact ⟨fun _ wrong => by simp at wrong, fun _ wrong => by simp at wrong⟩
  | other => exact ⟨fun _ wrong => by simp at wrong, fun _ wrong => by simp at wrong⟩

/-- A present `aud` the translated `check_audience` accepts names the
recipient. -/
theorem check_audience_sound
    (member : ∀ fieldName : Slice U8, jsonImpl.member doc source fieldName = ok (handle fieldName.val))
    (kind : ∀ i, ∃ k : json.Kind, jsonImpl.kind doc i = ok k ∧
      match value i with
      | .text _ => k = .String
      | .number _ => k = .Number
      | .texts _ => k = .Array
      | .bool _ => k ≠ .String ∧ k ≠ .Number
      | .other => k ≠ .String ∧ k ≠ .Number)
    (string : ∀ (i : Usize) (query : Slice U8),
      jsonImpl.string_eq doc source i query = ok (decide (value i = .text query.val)))
    (hasString : ∀ (i : Usize) (query : Slice U8) (ss : List Bytes), value i = .texts ss →
      jsonImpl.has_string doc source i query = ok true → query.val ∈ ss)
    (audience : Slice U8)
    (h : jwt.check_audience jsonImpl doc source audience = ok (.Ok ())) :
    ∀ i, handle (utf8 "aud") = some i →
      value i = .text audience.val ∨
        ((∀ t, value i ≠ .text t) ∧ ∀ ss, value i = .texts ss → audience.val ∈ ss) := by
  intro i found
  unfold jwt.check_audience at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, oRun, h⟩ := bind_inv h
  rw [member, lit_aud, found, ok.injEq] at oRun
  subst oRun
  simp only at h
  obtain ⟨k, kRun, kindMeaning⟩ := kind i
  obtain ⟨kk, kkRun, h⟩ := bind_inv h
  rw [kRun, ok.injEq] at kkRun
  subst kkRun
  obtain ⟨named, namedRun, h⟩ := bind_inv h
  cases named
  · simp at h
  cases k
  · rw [string] at namedRun
    simp only [ok.injEq, decide_eq_true_eq] at namedRun
    exact .inl namedRun
  · simp at namedRun
  · refine .inr ⟨fun t same => ?_, fun ss same => hasString i audience ss same namedRun⟩
    rw [same] at kindMeaning
    cases kindMeaning
  · simp at namedRun

theorem order_greater {q : Rat} {n : Nat}
    (h : (if q < n then fictionet_proto_json.Order.Less else if q = n then .Equal else .Greater) =
      .Greater) : (n : Rat) < q := by
  by_contra le
  rcases lt_or_eq_of_le (not_lt.mp le) with less | same
  · simp [less] at h
  · simp [same] at h

theorem order_not_greater {q : Rat} {n : Nat}
    (h : (if q < n then fictionet_proto_json.Order.Less else if q = n then .Equal else .Greater) ≠
      .Greater) : q ≤ (n : Rat) := by
  by_contra late
  have notLess : ¬ q < n := fun x => late (le_of_lt x)
  have notEq : ¬ q = n := fun x => late (le_of_eq x)
  simp [notLess, notEq] at h

/-- The dates the translated `check_dates` accepts. -/
theorem check_dates_sound
    (member : ∀ fieldName : Slice U8, jsonImpl.member doc source fieldName = ok (handle fieldName.val))
    (orders : ∀ (i : Usize) (q : Rat) (now : U64), value i = .number q →
      jsonImpl.number_order doc source i now =
        ok (.Ok (if q < now.val then .Less else if q = now.val then .Equal else .Greater)))
    (now : U64) (h : jwt.check_dates jsonImpl doc source now = ok (.Ok ())) :
    (∀ i q, handle (utf8 "exp") = some i → value i = .number q → (now.val : Rat) < q) ∧
      (∀ i q, handle (utf8 "nbf") = some i → value i = .number q → q ≤ (now.val : Rat)) := by
  unfold jwt.check_dates at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, oRun, h⟩ := bind_inv h
  rw [member, lit_exp, ok.injEq] at oRun
  subst oRun
  cases e : handle (utf8 "exp") with
  | none =>
    simp only [e] at h
    refine ⟨?_, fun i' q found isNumber => ?_⟩
    rotate_left
    · obtain ⟨o1, o1Run, h⟩ := bind_inv h
      rw [member, lit_nbf, found, ok.injEq] at o1Run
      subst o1Run
      simp only at h
      obtain ⟨r, rRun, h⟩ := bind_inv h
      rw [orders i' q now isNumber, ok.injEq] at rRun
      subst rRun
      replace h := continue_inv h
      simp only at h
      apply order_not_greater
      intro greater
      rw [greater] at h
      simp at h
    · intro _ _ wrong
      simp at wrong
  | some i =>
    simp only [e] at h
    obtain ⟨r, rRun, h⟩ := bind_inv h
    cases r with
    | Err err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok val =>
    replace h := continue_inv h
    simp only at h
    cases val with
    | Less => simp at h
    | Equal => simp at h
    | Greater =>
    obtain ⟨b, bRun, h⟩ := bind_inv h
    simp only [ok.injEq] at bRun
    subst bRun
    simp only [↓reduceIte] at h
    refine ⟨?_, fun i' q found isNumber => ?_⟩
    rotate_left
    · obtain ⟨o1, o1Run, h⟩ := bind_inv h
      rw [member, lit_nbf, found, ok.injEq] at o1Run
      subst o1Run
      simp only at h
      obtain ⟨r, rRun, h⟩ := bind_inv h
      rw [orders i' q now isNumber, ok.injEq] at rRun
      subst rRun
      replace h := continue_inv h
      simp only at h
      apply order_not_greater
      intro greater
      rw [greater] at h
      simp at h
    · intro i' q found isNumber
      rw [Option.some.injEq] at found
      subst found
      rw [orders i q now isNumber, ok.injEq, core.result.Result.Ok.injEq] at rRun
      exact order_greater rRun

theorem present {α : Type} {view : Value → Option α} {m : Option Value} {c : Option α} {x : α}
    (h : OptionalClaim view m c) (hc : c = some x) : ∃ v, m = some v ∧ view v = some x := by
  cases m with
  | none => simp [OptionalClaim] at h; rw [h] at hc; simp at hc
  | some v =>
    obtain ⟨a, va, ca⟩ := h
    rw [ca] at hc
    simp only [Option.some.injEq] at hc
    exact ⟨v, rfl, by rw [va, hc]⟩

theorem handle_of {members : Object}
    (found : ∀ fieldName : Bytes, (handle fieldName).map value = lookup fieldName members)
    {n : Bytes} {v : Value} (h : lookup n members = some v) : ∃ i, handle n = some i ∧ value i = v := by
  rw [← found] at h
  cases e : handle n with
  | none => rw [e] at h; simp at h
  | some i => rw [e] at h; simp only [Option.map_some, Option.some.injEq] at h; exact ⟨i, rfl, h⟩

end

/-- RFC 7519 §§2, 4 and 4.1.1–4.1.7, RFC 3986 §3. For a JSON object view
whose member lookups, kinds, spans, string comparisons and copies, array
elements and number comparisons are those of the RFC object `members`,
which has unique names, every claims object the translated
`validate_claims` accepts meets the RFC 7519 claims grammar and the
recipient's checks: `iss`, `sub` and every `aud` value are `StringOrURI`
under the RFC 3986 `URI` grammar, a present `aud` names the recipient, and
the recipient's clock is before `exp` and at or after `nbf`, with no
leeway. -/
theorem validate_claims_rfc {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
    (source : Slice U8) (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value)
    (handle : Bytes → Option Usize) (range : Usize → json.Span)
    (unique : JoseProtoSpec.NamesUnique members)
    (member : ∀ fieldName : Slice U8, jsonImpl.member doc source fieldName = ok (handle fieldName.val))
    (found : ∀ fieldName : Bytes, (handle fieldName).map value = JoseProtoSpec.lookup fieldName members)
    (kind : ∀ i, ∃ k : json.Kind, jsonImpl.kind doc i = ok k ∧
      match value i with
      | .text _ => k = .String
      | .number _ => k = .Number
      | .texts _ => k = .Array
      | .bool _ => k ≠ .String ∧ k ≠ .Number
      | .other => k ≠ .String ∧ k ≠ .Number)
    (strings : ∀ i, jsonImpl.kind doc i = ok .Array →
      jsonImpl.strings doc i = ok (match value i with | .texts _ => true | _ => false))
    (span : ∀ i, jsonImpl.span doc i = ok (range i))
    (string : ∀ (i : Usize) (query : Slice U8),
      jsonImpl.string_eq doc source i query = ok (decide (value i = .text query.val)))
    (hasString : ∀ (i : Usize) (query : Slice U8) (ss : List Bytes), value i = .texts ss →
      jsonImpl.has_string doc source i query = ok true → query.val ∈ ss)
    (copies : ∀ (i : Usize) (output final : Slice U8) (n : Usize),
      jsonImpl.copy_text doc source i output = ok (.Ok n, final) →
      final.length = output.length ∧ n.val ≤ output.length ∧ value i = .text (final.val.take n.val))
    (elements : ∀ i ss, value i = .texts ss → ∀ k : Usize, ∃ r, jsonImpl.element doc i k = ok r ∧
      r.map value = (ss[k.val]?).map .text)
    (orders : ∀ (i : Usize) (q : Rat) (now : U64), value i = .number q →
      jsonImpl.number_order doc source i now =
        ok (.Ok (if q < now.val then .Less else if q = now.val then .Equal else .Greater)))
    (recipient : jwt.Recipient) (text : Slice U8) (r : jwt.RegisteredClaims) (text' : Slice U8)
    (accepted : jwt.validate_claims jsonImpl doc source recipient text = ok (.Ok r, text')) :
    ∃ claims, JoseProtoSpec.ClaimsGrammar members claims ∧
      JoseProtoSpec.ClaimsValid JoseProtoSpec.Uri3986 recipient.audience.val
        (recipient.now.val : Rat) claims := by
  unfold jwt.validate_claims at accepted
  obtain ⟨parsed, parseRun, h⟩ := bind_inv accepted
  cases parsed with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok spans =>
  obtain ⟨_, claims, grammar⟩ := (JoseFieldsRfc.parse_claims_rfc jsonImpl doc source members value
    handle range unique member found kind strings span spans).mp parseRun
  replace h := continue_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨r1, text1⟩, issRun, h⟩ := bind_inv h
  cases r1 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u1 =>
  cases u1
  have issUri := claim_uri_sound jsonImpl doc source value handle member copies _ text text1 issRun
  rw [lit_iss] at issUri
  replace h := continue_inv h
  obtain ⟨⟨r2, text2⟩, subRun, h⟩ := bind_inv h
  cases r2 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u2 =>
  cases u2
  have subUri := claim_uri_sound jsonImpl doc source value handle member copies _ text1 text2 subRun
  rw [lit_sub] at subUri
  replace h := continue_inv h
  simp only at h
  obtain ⟨⟨r3, text3⟩, audRun, h⟩ := bind_inv h
  cases r3 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u3 =>
  cases u3
  have audUri := audience_uris_sound jsonImpl doc source value handle member kind copies elements
    text2 text3 audRun
  replace h := continue_inv h
  simp only at h
  obtain ⟨r4, namesRun, h⟩ := bind_inv h
  cases r4 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u4 =>
  cases u4
  have names := check_audience_sound jsonImpl doc source value handle member kind string hasString
    recipient.audience namesRun
  replace h := continue_inv h
  simp only at h
  obtain ⟨r5, datesRun, h⟩ := bind_inv h
  cases r5 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u5 =>
  cases u5
  obtain ⟨expOk, nbfOk⟩ := check_dates_sound jsonImpl doc source value handle member orders
    recipient.now datesRun
  have grammar' := grammar
  obtain ⟨_, issC, subC, audC, expC, nbfC, _, _⟩ := grammar'
  refine ⟨claims, grammar, ?_, ?_, ?_, ?_, ?_⟩
  · intro iss is
    obtain ⟨v, lv, tv⟩ := present issC is
    obtain ⟨i, hi, vi⟩ := handle_of value handle found lv
    obtain ⟨t, vt, uri⟩ := issUri i hi
    rw [vi] at vt
    subst vt
    simp only [TextValue, Option.some.injEq] at tv
    rw [← tv]
    exact uri
  · intro sub is
    obtain ⟨v, lv, tv⟩ := present subC is
    obtain ⟨i, hi, vi⟩ := handle_of value handle found lv
    obtain ⟨t, vt, uri⟩ := subUri i hi
    rw [vi] at vt
    subst vt
    simp only [TextValue, Option.some.injEq] at tv
    rw [← tv]
    exact uri
  · intro aud is
    obtain ⟨v, lv, av⟩ := present audC is
    obtain ⟨i, hi, vi⟩ := handle_of value handle found lv
    obtain ⟨onText, onTexts⟩ := audUri i hi
    have named := names i hi
    rw [vi] at onText onTexts named
    cases v with
    | text t =>
      simp only [AudienceValue, Option.some.injEq] at av
      subst av
      refine ⟨?_, fun s m => ?_⟩
      · rcases named with same | ⟨notText, _⟩
        · simp only [Value.text.injEq] at same; simp [same]
        · exact absurd rfl (notText t)
      · rw [List.mem_singleton.mp m]
        exact onText t rfl
    | texts ss =>
      simp only [AudienceValue, Option.some.injEq] at av
      subst av
      refine ⟨?_, fun s m => onTexts ss rfl s m⟩
      rcases named with wrong | ⟨_, inside⟩
      · simp at wrong
      · exact inside ss rfl
    | number _ => simp [AudienceValue] at av
    | bool _ => simp [AudienceValue] at av
    | other => simp [AudienceValue] at av
  · intro exp is
    obtain ⟨v, lv, nv⟩ := present expC is
    obtain ⟨i, hi, vi⟩ := handle_of value handle found lv
    cases v with
    | number q =>
      simp only [NumberValue, Option.some.injEq] at nv
      subst nv
      exact expOk i q hi vi
    | _ => simp [NumberValue] at nv
  · intro nbf is
    obtain ⟨v, lv, nv⟩ := present nbfC is
    obtain ⟨i, hi, vi⟩ := handle_of value handle found lv
    cases v with
    | number q =>
      simp only [NumberValue, Option.some.injEq] at nv
      subst nv
      exact nbfOk i q hi vi
    | _ => simp [NumberValue] at nv

/-- The claims record `validate_claims` returns is the one `parse_claims`
returns for the same object. -/
theorem validate_claims_parsed {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
    (source : Slice U8) (recipient : jwt.Recipient) (text : Slice U8) (r : jwt.RegisteredClaims)
    (text' : Slice U8)
    (accepted : jwt.validate_claims jsonImpl doc source recipient text = ok (.Ok r, text')) :
    jwt.parse_claims jsonImpl doc source = ok (.Ok r) := by
  unfold jwt.validate_claims at accepted
  obtain ⟨parsed, parseRun, h⟩ := bind_inv accepted
  cases parsed with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok spans =>
  rw [parseRun]
  replace h := continue_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨r1, text1⟩, _, h⟩ := bind_inv h
  cases r1 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u1 =>
  replace h := continue_inv h
  obtain ⟨⟨r2, text2⟩, _, h⟩ := bind_inv h
  cases r2 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u2 =>
  replace h := continue_inv h
  simp only at h
  obtain ⟨⟨r3, text3⟩, _, h⟩ := bind_inv h
  cases r3 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u3 =>
  replace h := continue_inv h
  simp only at h
  obtain ⟨r4, _, h⟩ := bind_inv h
  cases r4 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u4 =>
  replace h := continue_inv h
  simp only at h
  obtain ⟨r5, _, h⟩ := bind_inv h
  cases r5 with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u5 =>
  replace h := continue_inv h
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
  rw [h.1]

/-- RFC 7519 §§4.1.4–4.1.5 allow a recipient a small leeway for clock skew;
the translated `validate_claims` allows none. Under the hypotheses of
`validate_claims_rfc`, every claims object it accepts meets the claims
grammar and the recipient checks with zero leeway for `exp` and `nbf`. -/
theorem validate_claims_leeway_rfc {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
    (source : Slice U8) (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value)
    (handle : Bytes → Option Usize) (range : Usize → json.Span)
    (unique : JoseProtoSpec.NamesUnique members)
    (member : ∀ fieldName : Slice U8, jsonImpl.member doc source fieldName = ok (handle fieldName.val))
    (found : ∀ fieldName : Bytes, (handle fieldName).map value = JoseProtoSpec.lookup fieldName members)
    (kind : ∀ i, ∃ k : json.Kind, jsonImpl.kind doc i = ok k ∧
      match value i with
      | .text _ => k = .String
      | .number _ => k = .Number
      | .texts _ => k = .Array
      | .bool _ => k ≠ .String ∧ k ≠ .Number
      | .other => k ≠ .String ∧ k ≠ .Number)
    (strings : ∀ i, jsonImpl.kind doc i = ok .Array →
      jsonImpl.strings doc i = ok (match value i with | .texts _ => true | _ => false))
    (span : ∀ i, jsonImpl.span doc i = ok (range i))
    (string : ∀ (i : Usize) (query : Slice U8),
      jsonImpl.string_eq doc source i query = ok (decide (value i = .text query.val)))
    (hasString : ∀ (i : Usize) (query : Slice U8) (ss : List Bytes), value i = .texts ss →
      jsonImpl.has_string doc source i query = ok true → query.val ∈ ss)
    (copies : ∀ (i : Usize) (output final : Slice U8) (n : Usize),
      jsonImpl.copy_text doc source i output = ok (.Ok n, final) →
      final.length = output.length ∧ n.val ≤ output.length ∧ value i = .text (final.val.take n.val))
    (elements : ∀ i ss, value i = .texts ss → ∀ k : Usize, ∃ r, jsonImpl.element doc i k = ok r ∧
      r.map value = (ss[k.val]?).map .text)
    (orders : ∀ (i : Usize) (q : Rat) (now : U64), value i = .number q →
      jsonImpl.number_order doc source i now =
        ok (.Ok (if q < now.val then .Less else if q = now.val then .Equal else .Greater)))
    (recipient : jwt.Recipient) (text : Slice U8) (r : jwt.RegisteredClaims) (text' : Slice U8)
    (accepted : jwt.validate_claims jsonImpl doc source recipient text = ok (.Ok r, text')) :
    ∃ claims, JoseProtoSpec.ClaimsGrammar members claims ∧
      JoseProtoSpec.ClaimsValidWithLeeway JoseProtoSpec.Uri3986 recipient.audience.val
        (recipient.now.val : Rat) 0 0 claims := by
  obtain ⟨claims, grammar, valid⟩ := validate_claims_rfc jsonImpl doc source members value handle
    range unique member found kind strings span string hasString copies elements orders recipient
    text r text' accepted
  exact ⟨claims, grammar, claims_valid_zero_leeway valid⟩

end JoseClaimsRfc