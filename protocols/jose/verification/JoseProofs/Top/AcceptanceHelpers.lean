import JoseProofs.Top.CodecRfc
import JoseProofs.Top.FieldsRfc
import JoseProofs.Top.JwkRfc
import JoseProofs.Top.VerifyRfc
import JoseProofs.Top.VerifyExample
import JoseProofs.Top.UriRfc
import JoseProofs.Top.ClaimsRfc
import JoseProofs.Top.JwtRfc
import JoseProofs.Effect.Jwt
import JoseProofs.Top.PublicRfc
import JoseProofs.Top.PublicExample

/-!
# Witness models and refutation helpers for `ProtoJoseAcceptance`
-/

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose

namespace JoseAcceptance

/-- A `usize` from a length that fits one. -/
def usz (n : Nat) (h : n ≤ Usize.max) : Usize :=
  UScalar.ofNatCore n (by
    rw [← UScalar.max_USize_eq, UScalar.max] at h
    have := Nat.two_pow_pos UScalarTy.Usize.numBits
    omega)

theorem usz_val (n : Nat) (h : n ≤ Usize.max) : (usz n h).val = n := by
  simp [usz]

/-- `output` with `raw` written at its start. -/
def putSlice (raw : Bytes) (output : Slice U8) (h : raw.length ≤ output.val.length) : Slice U8 :=
  Slice.from (raw ++ output.val.drop raw.length) (by
    simp only [List.length_append, List.length_drop]
    have := output.property
    omega)

/-- Writes `raw` at the start of `output`, if it fits. -/
def put (raw : Bytes) (output : Slice U8) :
    Result (core.result.Result Usize fictionet_proto_jose.Error × Slice U8) :=
  if h : raw.length ≤ output.val.length then
    ok (.Ok (usz raw.length (le_trans h output.property)), putSlice raw output h)
  else ok (.Err .Capacity, output)

theorem put_fits (raw : Bytes) (output : Slice U8) (h : raw.length ≤ output.val.length) :
    ∃ n output', put raw output = ok (.Ok n, output') ∧ n.val = raw.length ∧
      output'.val = raw ++ output.val.drop n.val := by
  exists usz raw.length (le_trans h output.property), putSlice raw output h
  exact ⟨by simp only [put, h, ↓reduceDIte], usz_val _ _, by simp [putSlice, usz_val]⟩

/-- The RFC's own base64url: `JoseProtoSpec.base64url` to encode, the
RFC 4648 decoder that refuses nonzero pad bits to decode. -/
def model : compact.Base64Url Unit where
  decode text output :=
    match JsonProtoSpec.Base64.decodeWith .reject (text.val.map UScalar.val) with
    | some octets => put (octets.map byte) output
    | none => ok (.Err .Base64, output)
  encode raw output := put (JoseProtoSpec.base64url raw.val) output

theorem model_encodes (raw output : Slice U8)
    (h : (JoseProtoSpec.base64url raw.val).length ≤ output.length) :
    ∃ n output', model.encode raw output = ok (.Ok n, output') ∧
      n.val = (JoseProtoSpec.base64url raw.val).length ∧
      output'.val = JoseProtoSpec.base64url raw.val ++ output.val.drop n.val :=
  put_fits _ output h

theorem model_decodes (text : Slice U8) (raw : Bytes) (output : Slice U8)
    (htext : text.val = JoseProtoSpec.base64url raw) (hfit : raw.length ≤ output.val.length) :
    ∃ n final, model.decode text output = ok (.Ok n, final) ∧
      n.val = raw.length ∧ final.val = raw ++ output.val.drop n.val := by
  obtain ⟨octets, hdec, hraw⟩ := JoseProtoSpec.Satisfiable.decode64_base64url raw
  have hm : model.decode text output = put (octets.map byte) output := by
    simp only [model, htext, hdec]
  rw [hm, ← hraw]
  exact put_fits raw output hfit

/-- An empty slice. -/
def none0 : Slice U8 := Slice.from [] (by simp)

/-- A 64-octet zero signature. -/
def sig0 : Array U8 64#usize := Array.make 64#usize (List.replicate 64 0#u8) (by simp)

/-- The compact serialization of an empty header and payload and `sig0`. -/
def wire0 : Bytes := JoseProtoSpec.compact JoseProtoSpec.base64url [] [] sig0.val

theorem wire0_length : wire0.length = 88 := by
  simp [wire0, JoseProtoSpec.compact, JoseProtoSpec.signingInput, JoseProtoSpec.base64url_length,
    sig0]

/-- Room for `wire0`. -/
def room : Slice U8 := Slice.from (List.replicate 100 0#u8) (by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  simp; omega)

theorem wire0_fits : wire0.length ≤ room.val.length := by
  rw [wire0_length]; simp [room]

/-- `wire0` as a slice. -/
def wire0s : Slice U8 := Slice.from wire0 (by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  rw [wire0_length]; omega)

/-- The two periods, a compact serialization with three empty segments. -/
def dots : Slice U8 := Slice.from [JoseProtoSpec.dot, JoseProtoSpec.dot] (by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  simp; omega)

/-- The RFC 8037 A.4 protected header. -/
def hdrA4 : Slice U8 := Slice.from JoseProtoSpec.Satisfiable.header (by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  have : JoseProtoSpec.Satisfiable.header.length = 15 := by decide +kernel
  omega)

/-- The RFC 8037 A.4 payload. -/
def payloadA4 : Slice U8 := Slice.from JoseProtoSpec.Satisfiable.payload (by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  have : JoseProtoSpec.Satisfiable.payload.length = 26 := by decide +kernel
  omega)

/-- RFC 8032 §5.1.6 signing of the A.4 signing input with the A.1 key. -/
def sigA4 : Array U8 64#usize :=
  Array.make 64#usize (CryptoSpec.ed25519Sign JoseProtoSpec.Satisfiable.privateKey
    (JoseProtoSpec.signingInput JoseProtoSpec.base64url JoseProtoSpec.Satisfiable.header
      JoseProtoSpec.Satisfiable.payload))
    (by simp [CryptoSpec.ed25519Sign, CryptoSpec.length_edEncode])

/-- Room for the A.4 compact JWS. -/
def roomA4 : Slice U8 := Slice.from (List.replicate 150 0#u8) (by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  rw [List.length_replicate]; omega)

theorem a4_fits : (JoseProtoSpec.compact JoseProtoSpec.base64url hdrA4.val payloadA4.val
    sigA4.val).length ≤ roomA4.val.length := by
  have h : JoseProtoSpec.Satisfiable.header.length = 15 := by decide +kernel
  have p : JoseProtoSpec.Satisfiable.payload.length = 26 := by decide +kernel
  have hv : hdrA4.val = JoseProtoSpec.Satisfiable.header := rfl
  have pv : payloadA4.val = JoseProtoSpec.Satisfiable.payload := rfl
  have sv : sigA4.val.length = 64 := by simp
  have rv : roomA4.val.length = 150 := by simp [roomA4]
  rw [hv, pv, rv]
  simp only [JoseProtoSpec.compact, JoseProtoSpec.signingInput, List.length_append,
    JoseProtoSpec.base64url_length, h, p, sv, List.length_cons, List.length_nil]
  omega

theorem a4_header : ∃ members, JoseProtoSpec.JoseObject hdrA4.val members ∧
    JoseProtoSpec.NamesUnique members ∧
    JoseProtoSpec.lookup (JoseProtoSpec.utf8 "alg") members =
      some (.text (JoseProtoSpec.utf8 "EdDSA")) ∧
    JoseProtoSpec.CriticalProducer (fun _ => True) members := by
  simpa [hdrA4] using (JoseProtoSpec.Satisfiable.rfc8037_creation (fun _ => True)).protectedHeader

theorem a4_signed : sigA4.val = CryptoSpec.ed25519Sign JoseProtoSpec.Satisfiable.privateKey
    (JoseProtoSpec.signingInput JoseProtoSpec.base64url hdrA4.val payloadA4.val) := by
  simp [sigA4, hdrA4, payloadA4]

/-- A JSON object view with no members. -/
def emptyJson : json.JsonObject Unit where
  member _ _ _ := ok none
  kind _ _ := ok .Other
  span _ _ := ok (json.Span.mk 0#usize 0#usize)
  strings _ _ := ok false
  string_eq _ _ _ _ := ok false
  has_string _ _ _ _ := ok false
  copy_text _ _ _ output := ok (.Err .Json, output)
  element _ _ _ := ok none
  number_order _ _ _ _ := ok (.Err .Json)

/-- A zero Ed25519 public key. -/
def key0 : jwk.PublicJwk :=
  jwk.PublicJwk.mk (Array.make 32#usize (List.replicate 32 0#u8) (by simp))

/-- A zeroed thumbprint input buffer. -/
def thumb0 : Array U8 79#usize := Array.make 79#usize (List.replicate 79 0#u8) (by simp)

/-- The model decoder returns only the octets whose base64url it read. -/
theorem model_decodes_only (text output final : Slice U8) (n : Usize)
    (h : model.decode text output = ok (.Ok n, final)) :
    ∃ raw, text.val = JoseProtoSpec.base64url raw ∧ n.val = raw.length ∧
      raw.length ≤ output.length ∧ final.val = raw ++ output.val.drop n.val := by
  simp only [model] at h
  cases hdec : JsonProtoSpec.Base64.decodeWith .reject (text.val.map UScalar.val) with
  | none => simp [hdec] at h
  | some octets =>
    rw [hdec] at h
    obtain ⟨small, spelled⟩ := JsonProtoSpec.Base64.decode_sound
      (by simpa [JsonProtoSpec.Base64.decodeWith] using hdec)
    by_cases fits : (octets.map byte).length ≤ output.val.length
    · simp only [put, fits, ↓reduceDIte, ok.injEq, Prod.mk.injEq,
        core.result.Result.Ok.injEq] at h
      obtain ⟨hn, hf⟩ := h
      have back : (octets.map byte).map UScalar.val = octets := by
        rw [List.map_map]
        conv => rhs; rw [← List.map_id octets]
        apply List.map_congr_left
        intro m hm
        simp [byte_val, Nat.mod_eq_of_lt (small m hm)]
      exists octets.map byte
      refine ⟨?_, ?_, by simpa using fits, ?_⟩
      · simp only [JoseProtoSpec.base64url, back, spelled, List.map_map]
        conv => lhs; rw [← List.map_id text.val]
        apply List.map_congr_left
        intro b _
        exact (byte_val_self b).symm
      · rw [← hn, usz_val]
      · rw [← hf, ← hn, usz_val]
        simp [putSlice]
    · have short : ¬ octets.length ≤ output.val.length := by simpa using fits
      simp [put, short] at h

/-- The empty view copies no string. -/
theorem emptyJson_copies (i : Usize) (output final : Slice U8) (n : Usize)
    (h : emptyJson.copy_text () none0 i output = ok (.Ok n, final)) :
    final.length = output.length ∧ n.val ≤ output.length ∧
      (fun _ => JoseProtoSpec.Value.other) i = .text (final.val.take n.val) := by
  simp [emptyJson] at h

/-- The base64url of the zero key: 43 `A`s. -/
def x0 : Bytes := JoseProtoSpec.base64url key0.x.val

/-- An RFC 8037 Ed25519 public JWK for the zero key. -/
def jwkMembers : JoseProtoSpec.Object :=
  [(JoseProtoSpec.utf8 "alg", .text (JoseProtoSpec.utf8 "Ed25519")),
    (JoseProtoSpec.utf8 "kty", .text (JoseProtoSpec.utf8 "OKP")),
    (JoseProtoSpec.utf8 "crv", .text (JoseProtoSpec.utf8 "Ed25519")),
    (JoseProtoSpec.utf8 "x", .text x0)]

/-- Its member handles. -/
def jwkHandle (n : Bytes) : Option Usize :=
  if n = JoseProtoSpec.utf8 "alg" then some 0#usize
  else if n = JoseProtoSpec.utf8 "kty" then some 1#usize
  else if n = JoseProtoSpec.utf8 "crv" then some 2#usize
  else if n = JoseProtoSpec.utf8 "x" then some 3#usize
  else none

/-- Its member values. -/
def jwkValue (i : Usize) : JoseProtoSpec.Value :=
  if i = 0#usize then .text (JoseProtoSpec.utf8 "Ed25519")
  else if i = 1#usize then .text (JoseProtoSpec.utf8 "OKP")
  else if i = 2#usize then .text (JoseProtoSpec.utf8 "Ed25519")
  else if i = 3#usize then .text x0
  else .other

/-- A JSON object view of `jwkMembers`. -/
def jwkJson : json.JsonObject Unit where
  member _ _ fieldName := ok (jwkHandle fieldName.val)
  kind _ _ := ok .String
  span _ _ := ok (json.Span.mk 0#usize 0#usize)
  strings _ _ := ok false
  string_eq _ _ i query := ok (decide (jwkValue i = .text query.val))
  has_string _ _ _ _ := ok false
  copy_text _ _ i output :=
    match jwkValue i with
    | .text t => put t output
    | _ => ok (.Err .Json, output)
  element _ _ _ := ok none
  number_order _ _ _ _ := ok (.Err .Json)

theorem jwk_found (n : Bytes) : (jwkHandle n).map jwkValue = JoseProtoSpec.lookup n jwkMembers := by
  unfold jwkHandle
  by_cases a : n = JoseProtoSpec.utf8 "alg"
  · subst a; decide
  by_cases b : n = JoseProtoSpec.utf8 "kty"
  · subst b; decide
  by_cases c : n = JoseProtoSpec.utf8 "crv"
  · subst c; decide
  by_cases d : n = JoseProtoSpec.utf8 "x"
  · subst d; decide
  have a' : (JoseProtoSpec.utf8 "alg" == n) = false := by simpa using Ne.symm a
  have b' : (JoseProtoSpec.utf8 "kty" == n) = false := by simpa using Ne.symm b
  have c' : (JoseProtoSpec.utf8 "crv" == n) = false := by simpa using Ne.symm c
  have d' : (JoseProtoSpec.utf8 "x" == n) = false := by simpa using Ne.symm d
  simp only [a, b, c, d, ↓reduceIte, Option.map_none]
  simp only [JoseProtoSpec.lookup, jwkMembers, List.find?, a', b', c', d', Option.map_none]

theorem jwk_copies (i : Usize) (output final : Slice U8) (n : Usize)
    (h : jwkJson.copy_text () none0 i output = ok (.Ok n, final)) :
    final.length = output.length ∧ n.val ≤ output.length ∧ jwkValue i = .text (final.val.take n.val) := by
  simp only [jwkJson] at h
  cases hv : jwkValue i with
  | text t =>
    rw [hv] at h
    by_cases fits : t.length ≤ output.val.length
    · simp only [put, fits, ↓reduceDIte, ok.injEq, Prod.mk.injEq,
        core.result.Result.Ok.injEq] at h
      obtain ⟨hn, hf⟩ := h
      have nv : n.val = t.length := by rw [← hn, usz_val]
      have fv : final.val = t ++ output.val.drop t.length := by rw [← hf]; simp [putSlice]
      refine ⟨?_, by simpa [nv] using fits, ?_⟩
      · simp only [Slice.length, fv, List.length_append, List.length_drop]
        omega
      · rw [fv, nv]
        simp
    · simp [put, fits] at h
  | _ => simp [hv] at h

theorem jwk_copy_ok (i : Usize) (t : Bytes) (output : Slice U8) (hv : jwkValue i = .text t)
    (hfit : t.length ≤ output.val.length) :
    ∃ n final, jwkJson.copy_text () none0 i output = ok (.Ok n, final) := by
  obtain ⟨n, final, hrun, _⟩ := put_fits t output hfit
  exact ⟨n, final, by simp only [jwkJson, hv]; exact hrun⟩

theorem jwk_unique : JoseProtoSpec.NamesUnique jwkMembers := by
  unfold JoseProtoSpec.NamesUnique jwkMembers; decide

/-- The translated key decoder reads the zero key from `x`. -/
theorem jwk_decode_x : jwk.decode_key model jwkJson () none0 3#usize = ok (.Ok key0.x) := by
  have v3 : jwkValue 3#usize = .text (JoseProtoSpec.base64url key0.x.val) := by
    change jwkValue 3#usize = .text x0
    decide
  obtain ⟨k, hrun, hval⟩ := JoseJwkRfc.decode_key_accepts model jwkJson () none0 jwkValue
    model_decodes jwk_copies jwk_copy_ok 3#usize key0.x.val (by simp [key0]) v3
  have hk : k = key0.x := Aeneas.Std.Array.ext _ _ hval
  rwa [hk] at hrun

/-- The translated JWK reader accepts `jwkMembers`. -/
theorem jwk_accepted : jwk.key_members model jwkJson () none0 =
    ok (.Ok (jwk.Jwk.mk key0 none)) := by
  have hpair := JoseJwkRfc.jwk_readers_accept_effect model jwkJson () none0 jwkValue jwkHandle
    (fun _ => rfl) (fun _ _ => rfl) 0#usize 1#usize 2#usize 3#usize key0.x
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) jwk_decode_x
  simpa [key0] using hpair.1

/-- The translated public JWK reader accepts `jwkMembers`. -/
theorem jwk_public_accepted : jwk.public_key_members model jwkJson () none0 = ok (.Ok key0) := by
  have hpair := JoseJwkRfc.jwk_readers_accept_effect model jwkJson () none0 jwkValue jwkHandle
    (fun _ => rfl) (fun _ _ => rfl) 0#usize 1#usize 2#usize 3#usize key0.x
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) jwk_decode_x
  simpa [key0] using hpair.2

/-- The empty view's assumptions for a JWK. -/
theorem emptyJson_string (i : Usize) (query : Slice U8) :
    emptyJson.string_eq () none0 i query =
      ok (decide ((fun _ => JoseProtoSpec.Value.other) i = .text query.val)) := by
  simp [emptyJson]

/-- The model decoder always returns. -/
theorem model_progress (text output : Slice U8) :
    ∃ outcome final, model.decode text output = ok (outcome, final) := by
  simp only [model]
  cases JsonProtoSpec.Base64.decodeWith .reject (text.val.map UScalar.val) with
  | none => exact ⟨_, _, rfl⟩
  | some octets =>
    simp only [put]
    split
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩

/-- The header members' handles. -/
def hdrHandle (n : Bytes) : Option Usize :=
  if n = JoseProtoSpec.utf8 "alg" then some 0#usize
  else if n = JoseProtoSpec.utf8 "typ" then some 1#usize
  else none

/-- The header members' values. -/
def hdrValue (i : Usize) : JoseProtoSpec.Value :=
  if i = 0#usize then .text (JoseProtoSpec.utf8 "Ed25519")
  else if i = 1#usize then .text (JoseProtoSpec.utf8 "JWT")
  else .other

/-- A JSON object view of the example header. -/
def hdrJson : json.JsonObject Unit where
  member _ _ fieldName := ok (hdrHandle fieldName.val)
  kind _ _ := ok .String
  span _ _ := ok (json.Span.mk 0#usize 0#usize)
  strings _ _ := ok false
  string_eq _ _ i query := ok (decide (hdrValue i = .text query.val))
  has_string _ _ _ _ := ok false
  copy_text _ _ _ output := ok (.Err .Json, output)
  element _ _ _ := ok none
  number_order _ _ _ _ := ok (.Err .Json)

theorem hdr_found (n : Bytes) :
    (hdrHandle n).map hdrValue = JoseProtoSpec.lookup n JoseVerifyExample.members := by
  unfold hdrHandle
  by_cases a : n = JoseProtoSpec.utf8 "alg"
  · subst a; decide
  by_cases b : n = JoseProtoSpec.utf8 "typ"
  · subst b; decide
  have a' : (JoseProtoSpec.utf8 "alg" == n) = false := by simpa using Ne.symm a
  have b' : (JoseProtoSpec.utf8 "typ" == n) = false := by simpa using Ne.symm b
  simp only [a, b, ↓reduceIte, Option.map_none]
  simp only [JoseProtoSpec.lookup, JoseVerifyExample.members, List.find?, a', b', Option.map_none]

theorem hdr_unique : JoseProtoSpec.NamesUnique JoseVerifyExample.members := by
  unfold JoseProtoSpec.NamesUnique JoseVerifyExample.members; decide

/-- A parser that reads the example header and refuses every other input. -/
def hdrParser : json.ParseObject Unit Unit where
  JsonObjectInst := hdrJson
  object bytes _ := if bytes.val = JoseVerifyExample.header then ok (.Ok ()) else ok (.Err .Json)

theorem hdr_parses (bytes : Slice U8) (limits : fictionet_proto_json.Limits) (doc : Unit)
    (h : hdrParser.object bytes limits = ok (.Ok doc)) :
    ∃ (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value),
      JoseProtoSpec.JoseObject bytes.val members ∧ JoseProtoSpec.NamesUnique members ∧
      (∀ fieldName : Slice U8, ∃ found : Option Usize,
        hdrParser.JsonObjectInst.member doc bytes fieldName = ok found ∧
          found.map value = JoseProtoSpec.lookup fieldName.val members) ∧
      (∀ (i : Usize) (query : Slice U8), hdrParser.JsonObjectInst.string_eq doc bytes i query =
        ok (decide (value i = .text query.val))) := by
  by_cases hb : bytes.val = JoseVerifyExample.header
  · exists JoseVerifyExample.members, hdrValue
    refine ⟨?_, hdr_unique, fun fieldName => ⟨_, rfl, hdr_found _⟩, fun _ _ => rfl⟩
    rw [hb]
    exact JoseVerifyExample.header_object
  · simp [hdrParser, hb] at h

/-- The RFC 8032 §5.1.7 verifier with the cofactored equation. -/
def edVerifier : jwt.VerifyEd25519 Unit where
  verify key message signature :=
    ok (if CryptoSpec.ed25519Verify true key.val message.val signature.val then .Valid
      else .Invalid)

theorem ed_verifies (key : Array U8 32#usize) (message : Slice U8) (signature : Array U8 64#usize) :
    edVerifier.verify key message signature =
      ok (if CryptoSpec.ed25519Verify JoseProtoSpec.Equation.cofactored.usesCofactor key.val
        message.val signature.val then .Valid else .Invalid) := rfl

/-- The RFC 8037 A.1 public key. -/
def pk0 : Array U8 32#usize :=
  Array.make 32#usize JoseProtoSpec.Satisfiable.publicKey JoseVerifyExample.public_key_length

/-- The expected type, `JWT`. -/
def typJwt : Slice U8 := Slice.from (JoseProtoSpec.utf8 "JWT") (by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  have len : (JoseProtoSpec.utf8 "JWT").length = 3 := by decide
  omega)

/-- Buffers for the example. -/
def ws1 : jwt.Workspace :=
  jwt.Workspace.mk room room room (fictionet_proto_json.Limits.mk 0#usize 0#usize 0#usize 0#usize)

/-- The example's compact serialization. -/
def wire1 : Bytes := JoseProtoSpec.compact JoseProtoSpec.base64url JoseVerifyExample.header
  JoseProtoSpec.Satisfiable.payload JoseVerifyExample.signature

theorem wire1_length : wire1.length = 162 := by
  simp [wire1, JoseProtoSpec.compact, JoseProtoSpec.signingInput, JoseProtoSpec.base64url_length,
    JoseVerifyExample.signature_length]
  decide

/-- `wire1` as a slice. -/
def wire1s : Slice U8 := Slice.from wire1 (by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  rw [wire1_length]; omega)

theorem example_header_checked {J : Type} (jsonImpl : json.JsonObject J) (doc : J)
    (source : Slice U8)
    (member : ∀ fieldName : Slice U8, ∃ found : Option Usize,
      jsonImpl.member doc source fieldName = ok found ∧
        found.map hdrValue = JoseProtoSpec.lookup fieldName.val JoseVerifyExample.members)
    (string : ∀ (handle : Usize) (query : Slice U8),
      jsonImpl.string_eq doc source handle query = ok (decide (hdrValue handle = .text query.val))) :
    jwt.check_header jsonImpl doc source typJwt = ok (.Ok ()) := by
  have alg : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "alg") JoseVerifyExample.members =
      some (.text (JoseProtoSpec.utf8 "Ed25519")) := by decide
  have crit : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "crit") JoseVerifyExample.members = none := by
    decide
  have noCty : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "cty") JoseVerifyExample.members = none := by
    decide
  refine (JoseFieldsRfc.check_header_rfc jsonImpl doc source typJwt JoseVerifyExample.members
    hdrValue hdr_unique member string).mpr ?_
  refine ⟨⟨hdr_unique, ⟨_, alg, rfl⟩, by simp [JoseProtoSpec.CriticalRecipient, crit]⟩,
    fun critical => ?_, Or.inl (by decide), ?_⟩
  · cases critical <;> simp [JoseProtoSpec.CriticalChoice.Holds, JoseProtoSpec.CriticalProducer, crit]
  · refine ⟨by decide, by decide, crit, ?_⟩
    exact ⟨by decide, by simp [JoseProtoSpec.DirectJwtContent, noCty], noCty⟩

/-- The translated verifier accepts the example. -/
theorem verify_accepted : ∃ n final back,
    jwt.verify_compact model hdrParser edVerifier wire1s typJwt pk0 ws1 = ok (.Ok n, final, back) := by
  refine JoseVerifyRfc.verify_compact_accepts model hdrParser edVerifier .cofactored model_decodes
    ed_verifies JoseVerifyExample.header JoseProtoSpec.Satisfiable.payload JoseVerifyExample.signature
    wire1s typJwt pk0 ws1 (by simp [wire1s, wire1]) JoseVerifyExample.signature_length
    (by
      have : JoseVerifyExample.header.length = 29 := by decide
      simp [ws1, room]; omega)
    (by
      have : JoseProtoSpec.Satisfiable.payload.length = 26 := by decide
      simp [ws1, room]; omega) ?_
    JoseVerifyExample.signature_valid
  intro bytes hb
  exact ⟨(), by simp [hdrParser, hb],
    example_header_checked hdrJson () bytes (fun _ => ⟨_, rfl, hdr_found _⟩) (fun _ _ => rfl)⟩

/-- `s:`, the shortest URI. -/
def sColon : Slice U8 := Slice.from [115#u8, 58#u8] (by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  simp; omega)

/-- `1:`, which has a colon and is no URI. -/
def oneColon : Slice U8 := Slice.from [49#u8, 58#u8] (by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  simp; omega)

theorem sColon_uri : uri.is_uri sColon = ok true :=
  JoseUriRfc.is_uri_s_colon sColon (by simp [sColon])

theorem empty_string_or_uri : uri.string_or_uri none0 = ok true :=
  JoseUriRfc.string_or_uri_empty none0 (by simp [none0])

/-- No registered claim. -/
def noClaims : jwt.RegisteredClaims :=
  jwt.RegisteredClaims.mk none none none none none none none

theorem empty_claims_parse : jwt.parse_claims emptyJson () none0 = ok (.Ok noClaims) :=
  JoseFieldsEffect.parse_claims_none emptyJson () none0 (fun _ => rfl)

/-- A recipient at time 1. -/
def recipient1 : jwt.Recipient := jwt.Recipient.mk none0 1#u64

theorem empty_claims_valid :
    jwt.validate_claims emptyJson () none0 recipient1 none0 = ok (.Ok noClaims, none0) :=
  JoseClaimsRfc.validate_claims_empty emptyJson () none0 (fun _ => rfl) empty_claims_parse
    recipient1 none0

/-- A claims object whose `exp` is 0. -/
def expiredMembers : JoseProtoSpec.Object := [(JoseProtoSpec.utf8 "exp", .number 0)]

def expiredHandle (n : Bytes) : Option Usize := if n = JoseProtoSpec.utf8 "exp" then some 0#usize else none

def expiredValue (i : Usize) : JoseProtoSpec.Value := if i = 0#usize then .number 0 else .other

/-- A JSON object view of `expiredMembers`. -/
def expiredJson : json.JsonObject Unit where
  member _ _ fieldName := ok (expiredHandle fieldName.val)
  kind _ i := ok (if i = 0#usize then .Number else .Other)
  span _ _ := ok (json.Span.mk 0#usize 0#usize)
  strings _ _ := ok false
  string_eq _ _ i query := ok (decide (expiredValue i = .text query.val))
  has_string _ _ _ _ := ok false
  copy_text _ _ _ output := ok (.Err .Json, output)
  element _ _ _ := ok none
  number_order _ _ _ now := ok (.Ok (if (0 : Rat) < now.val then .Less
    else if (0 : Rat) = now.val then .Equal else .Greater))

theorem expired_found (n : Bytes) :
    (expiredHandle n).map expiredValue = JoseProtoSpec.lookup n expiredMembers := by
  unfold expiredHandle
  by_cases a : n = JoseProtoSpec.utf8 "exp"
  · subst a; decide
  have a' : (JoseProtoSpec.utf8 "exp" == n) = false := by simpa using Ne.symm a
  simp only [a, ↓reduceIte, Option.map_none]
  simp only [JoseProtoSpec.lookup, expiredMembers, List.find?, a', Option.map_none]

theorem expired_kind (i : Usize) : ∃ k : json.Kind, expiredJson.kind () i = ok k ∧
    match expiredValue i with
    | .text _ => k = .String
    | .number _ => k = .Number
    | .texts _ => k = .Array
    | .bool _ => k ≠ .String ∧ k ≠ .Number
    | .other => k ≠ .String ∧ k ≠ .Number := by
  by_cases zero : i = 0#usize
  · subst zero; exact ⟨.Number, rfl, by simp [expiredValue]⟩
  · exact ⟨.Other, by simp [expiredJson, zero], by simp [expiredValue, zero]⟩

theorem expired_orders (i : Usize) (q : Rat) (now : U64) (h : expiredValue i = .number q) :
    expiredJson.number_order () none0 i now =
      ok (.Ok (if q < now.val then .Less else if q = now.val then .Equal else .Greater)) := by
  have : q = 0 := by
    by_cases zero : i = 0#usize
    · simp [expiredValue, zero] at h; exact h.symm
    · simp [expiredValue, zero] at h
  subst this
  rfl

/-- A JSON view of the example JWT's two objects: `true` is the header and
`false` the empty claims set. -/
def jwtJson : json.JsonObject Bool where
  member doc _ fieldName := ok (if doc then hdrHandle fieldName.val else none)
  kind doc i := ok (if doc = true ∧ (i = 0#usize ∨ i = 1#usize) then .String else .Other)
  span _ _ := ok (json.Span.mk 0#usize 0#usize)
  strings _ _ := ok false
  string_eq doc _ i query :=
    ok (decide ((if doc then hdrValue i else .other) = .text query.val))
  has_string _ _ _ _ := ok false
  copy_text _ _ _ output := ok (.Err .Json, output)
  element _ _ _ := ok none
  number_order _ _ _ _ := ok (.Err .Json)

/-- A parser that reads the example JWT's header and claims set. -/
def jwtParser : json.ParseObject Unit Bool where
  JsonObjectInst := jwtJson
  object bytes _ :=
    if bytes.val = JoseVerifyExample.header then ok (.Ok true)
    else if bytes.val = JoseVerifyExample.claims then ok (.Ok false)
    else ok (.Err .Json)

theorem hdr_value_cases (i : Usize) :
    (i = 0#usize ∧ hdrValue i = .text (JoseProtoSpec.utf8 "Ed25519")) ∨
      (i = 1#usize ∧ hdrValue i = .text (JoseProtoSpec.utf8 "JWT")) ∨
      (i ≠ 0#usize ∧ i ≠ 1#usize ∧ hdrValue i = .other) := by
  by_cases z : i = 0#usize
  · subst z; exact .inl ⟨rfl, by decide⟩
  by_cases o : i = 1#usize
  · subst o; exact .inr (.inl ⟨rfl, by decide⟩)
  exact .inr (.inr ⟨z, o, by simp [hdrValue, z, o]⟩)

theorem jwt_parses (bytes : Slice U8) (limits : fictionet_proto_json.Limits) (doc : Bool)
    (h : jwtParser.object bytes limits = ok (.Ok doc)) :
    ∃ (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value)
      (handle : Bytes → Option Usize) (range : Usize → json.Span),
      JoseProtoSpec.JoseObject bytes.val members ∧ JoseProtoSpec.NamesUnique members ∧
      (∀ fieldName : Slice U8,
        jwtParser.JsonObjectInst.member doc bytes fieldName = ok (handle fieldName.val)) ∧
      (∀ fieldName : Bytes, (handle fieldName).map value = JoseProtoSpec.lookup fieldName members) ∧
      (∀ i, ∃ k : json.Kind, jwtParser.JsonObjectInst.kind doc i = ok k ∧
        match value i with
        | .text _ => k = .String
        | .number _ => k = .Number
        | .texts _ => k = .Array
        | .bool _ => k ≠ .String ∧ k ≠ .Number
        | .other => k ≠ .String ∧ k ≠ .Number) ∧
      (∀ i, jwtParser.JsonObjectInst.kind doc i = ok .Array →
        jwtParser.JsonObjectInst.strings doc i =
          ok (match value i with | .texts _ => true | _ => false)) ∧
      (∀ i, jwtParser.JsonObjectInst.span doc i = ok (range i)) ∧
      (∀ (i : Usize) (query : Slice U8), jwtParser.JsonObjectInst.string_eq doc bytes i query =
        ok (decide (value i = .text query.val))) ∧
      (∀ (i : Usize) (query : Slice U8) (ss : List Bytes), value i = .texts ss →
        jwtParser.JsonObjectInst.has_string doc bytes i query = ok true → query.val ∈ ss) ∧
      (∀ (i : Usize) (output final : Slice U8) (n : Usize),
        jwtParser.JsonObjectInst.copy_text doc bytes i output = ok (.Ok n, final) →
        final.length = output.length ∧ n.val ≤ output.length ∧
          value i = .text (final.val.take n.val)) ∧
      (∀ i ss, value i = .texts ss → ∀ k : Usize, ∃ r,
        jwtParser.JsonObjectInst.element doc i k = ok r ∧ r.map value = (ss[k.val]?).map .text) ∧
      (∀ (i : Usize) (q : Rat) (now : U64), value i = .number q →
        jwtParser.JsonObjectInst.number_order doc bytes i now =
          ok (.Ok (if q < now.val then .Less else if q = now.val then .Equal else .Greater))) := by
  by_cases hb : bytes.val = JoseVerifyExample.header
  · simp only [jwtParser, hb, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at h
    subst h
    exists JoseVerifyExample.members, hdrValue, hdrHandle, fun _ => json.Span.mk 0#usize 0#usize
    refine ⟨by rw [hb]; exact JoseVerifyExample.header_object, hdr_unique,
      fun _ => by simp [jwtParser, jwtJson], ?_⟩
    refine ⟨hdr_found, fun i => ?_, fun i k => ?_, ?_⟩
    · rcases hdr_value_cases i with ⟨z, v⟩ | ⟨o, v⟩ | ⟨z, o, v⟩
      · exact ⟨.String, by simp [jwtParser, jwtJson, z], by rw [v]⟩
      · exact ⟨.String, by simp [jwtParser, jwtJson, o], by rw [v]⟩
      · exact ⟨.Other, by simp [jwtParser, jwtJson, z, o], by rw [v]; simp⟩
    · exfalso
      rcases hdr_value_cases i with ⟨z, _⟩ | ⟨o, _⟩ | ⟨z, o, _⟩
      · simp [jwtParser, jwtJson, z] at k
      · simp [jwtParser, jwtJson, o] at k
      · simp [jwtParser, jwtJson, z, o] at k
    · refine ⟨fun _ => rfl, fun _ _ => by simp [jwtParser, jwtJson],
        fun _ _ _ _ k => by simp [jwtParser, jwtJson] at k, ?_⟩
      refine ⟨fun _ _ _ _ k => by simp [jwtParser, jwtJson] at k, fun i ss k => ?_,
        fun i q now k => ?_⟩
      · exfalso
        rcases hdr_value_cases i with ⟨_, v⟩ | ⟨_, v⟩ | ⟨_, _, v⟩ <;> rw [v] at k <;> simp at k
      · exfalso
        rcases hdr_value_cases i with ⟨_, v⟩ | ⟨_, v⟩ | ⟨_, _, v⟩ <;> rw [v] at k <;> simp at k
  by_cases hc : bytes.val = JoseVerifyExample.claims
  · have ne : JoseVerifyExample.claims ≠ JoseVerifyExample.header := by decide
    have parsedFalse : jwtParser.object bytes limits = ok (.Ok false) := by
      simp [jwtParser, hc, ne]
    rw [parsedFalse, ok.injEq, core.result.Result.Ok.injEq] at h
    subst h
    exists [], fun _ => .other, fun _ => none, fun _ => json.Span.mk 0#usize 0#usize
    refine ⟨by rw [hc]; exact JoseVerifyExample.claims_object, by simp [JoseProtoSpec.NamesUnique],
      fun _ => by simp [jwtParser, jwtJson], ?_⟩
    refine ⟨fun _ => by simp [JoseProtoSpec.lookup],
      fun _ => ⟨.Other, by simp [jwtParser, jwtJson], by simp⟩,
      fun _ k => by simp [jwtParser, jwtJson] at k, ?_⟩
    refine ⟨fun _ => rfl, fun _ _ => by simp [jwtParser, jwtJson],
      fun _ _ _ _ k => by simp [jwtParser, jwtJson] at k, ?_⟩
    exact ⟨fun _ _ _ _ k => by simp [jwtParser, jwtJson] at k, fun _ _ k => by simp at k,
      fun _ _ _ k => by simp at k⟩
  · simp [jwtParser, hb, hc] at h

theorem jwt_header_parses (bytes : Slice U8) (limits : fictionet_proto_json.Limits) (doc : Bool)
    (h : jwtParser.object bytes limits = ok (.Ok doc)) :
    ∃ (members : JoseProtoSpec.Object) (value : Usize → JoseProtoSpec.Value),
      JoseProtoSpec.JoseObject bytes.val members ∧ JoseProtoSpec.NamesUnique members ∧
      (∀ fieldName : Slice U8, ∃ found : Option Usize,
        jwtParser.JsonObjectInst.member doc bytes fieldName = ok found ∧
          found.map value = JoseProtoSpec.lookup fieldName.val members) ∧
      (∀ (i : Usize) (query : Slice U8), jwtParser.JsonObjectInst.string_eq doc bytes i query =
        ok (decide (value i = .text query.val))) := by
  obtain ⟨jp⟩ := JoseJwtRfc.jwtParsed_of (jwt_parses bytes limits doc h)
  exists jp.members, jp.value
  exact ⟨jp.object, jp.unique, fun f => ⟨_, jp.member f, jp.found _⟩, jp.string⟩

/-- The example JWT's compact serialization. -/
def wire2 : Bytes := JoseProtoSpec.compact JoseProtoSpec.base64url JoseVerifyExample.header
  JoseVerifyExample.claims JoseVerifyExample.jwtSignature

theorem wire2_length : wire2.length = 130 := by
  simp [wire2, JoseProtoSpec.compact, JoseProtoSpec.signingInput, JoseProtoSpec.base64url_length,
    JoseVerifyExample.jwt_signature_length]
  decide

/-- `wire2` as a slice. -/
def wire2s : Slice U8 := Slice.from wire2 (by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  rw [wire2_length]; omega)

theorem jwt_claims_parse_at (source : Slice U8) :
    jwt.parse_claims jwtJson false source = ok (.Ok noClaims) :=
  JoseFieldsEffect.parse_claims_none jwtJson false source (fun _ => by simp [jwtJson])

theorem jwt_claims_valid (source text : Slice U8) :
    jwt.validate_claims jwtJson false source recipient1 text = ok (.Ok noClaims, text) :=
  JoseClaimsRfc.validate_claims_empty jwtJson false source (fun _ => by simp [jwtJson])
    (jwt_claims_parse_at source) recipient1 text

/-- The translated JWT verifier accepts the example. -/
theorem jwt_accepted : ∃ verified final back,
    jwt.verify_compact_jwt model jwtParser edVerifier wire2s typJwt pk0 recipient1 ws1 =
      ok (.Ok verified, final, back) := by
  have onWire : wire2s.val = wire2 := by simp [wire2s]
  obtain ⟨n, final, back, run⟩ := JoseVerifyRfc.verify_compact_accepts model jwtParser edVerifier
    .cofactored model_decodes ed_verifies JoseVerifyExample.header JoseVerifyExample.claims
    JoseVerifyExample.jwtSignature wire2s typJwt pk0 ws1 onWire
    JoseVerifyExample.jwt_signature_length
    (by
      have : JoseVerifyExample.header.length = 29 := by decide
      simp [ws1, room]; omega)
    (by
      have : JoseVerifyExample.claims.length = 2 := by decide
      simp [ws1, room]; omega)
    (by
      intro bytes hb
      exact ⟨true, by simp [jwtParser, hb],
        example_header_checked jwtJson true bytes
          (fun _ => ⟨_, by simp [jwtJson], hdr_found _⟩) (fun _ _ => by simp [jwtJson])⟩)
    JoseVerifyExample.jwt_signature_valid
  obtain ⟨vf⟩ :=
    JoseVerifyRfc.verify_compact_facts model jwtParser edVerifier .cofactored model_decodes
      model_progress model_decodes_only jwt_header_parses ed_verifies wire2s typJwt pk0 ws1 n final
      back run
  have sameP : vf.p = JoseVerifyExample.claims := by
    have spelled := vf.onWire
    rw [onWire, wire2] at spelled
    unfold JoseProtoSpec.compact JoseProtoSpec.signingInput at spelled
    obtain ⟨_, encodedP, _⟩ := JoseProtoSpec.Satisfiable.compact_split_unique
      (JoseProtoSpec.base64url_no_dot _) (JoseProtoSpec.base64url_no_dot _)
      (JoseProtoSpec.base64url_no_dot _) (JoseProtoSpec.base64url_no_dot _) spelled
    have left := JoseProtoSpec.Satisfiable.decode64_base64url JoseVerifyExample.claims
    rw [encodedP] at left
    exact (JoseProtoSpec.Satisfiable.decode64_functional
      (JoseProtoSpec.Satisfiable.decode64_base64url vf.p) left)
  have payloadMeaning : final.payload.val.take n.val = JoseVerifyExample.claims := by
    rw [vf.payloadMeaning, sameP]
  have nLen : n.val = JoseVerifyExample.claims.length := by
    rw [vf.payloadLen, sameP]
  have fits : n.val ≤ final.payload.val.length := by
    by_contra long
    rw [List.take_of_length_le (by omega)] at payloadMeaning
    have := congrArg List.length payloadMeaning
    omega
  obtain ⟨payload, payloadRun, payloadVal, _⟩ := JoseCodec.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ final.payload fits)
  have payloadIs : payload.val = JoseVerifyExample.claims := by
    rw [payloadVal]
    simp [List.slice, payloadMeaning]
  have notHeader : JoseVerifyExample.claims ≠ JoseVerifyExample.header := by decide
  have parsed : jwtParser.object payload final.json_limits = ok (.Ok false) := by
    simp [jwtParser, payloadIs, notHeader]
  obtain ⟨final', back', hrun⟩ := JoseJwtRfc.verify_compact_jwt_of_parts model jwtParser edVerifier
    wire2s typJwt pk0 recipient1 ws1 n final back payload false noClaims final.text run payloadRun
    parsed (jwt_claims_valid payload final.text)
  exact ⟨jwt.VerifiedJwt.mk n noClaims, final', back', hrun⟩

/-- A JSON object view whose only member is `typ`, with the text value `X`. -/
def typXJson : json.JsonObject Unit where
  member _ _ key := ok (if key.val = JoseProtoSpec.utf8 "typ" then some 0#usize else none)
  kind _ _ := ok .Other
  span _ _ := ok (json.Span.mk 0#usize 0#usize)
  strings _ _ := ok false
  string_eq _ _ _ query := ok (decide (JoseProtoSpec.utf8 "X" = query.val))
  has_string _ _ _ _ := ok false
  copy_text _ _ _ output := ok (.Err .Json, output)
  element _ _ _ := ok none
  number_order _ _ _ _ := ok (.Err .Json)

/-- The example header is accepted with the type `JWT`: a witness that the
hypotheses of `check_header_typ_rfc` can hold. -/
theorem hdrTyp_accepted : jwt.check_header hdrJson () none0 typJwt = ok (.Ok ()) :=
  example_header_checked hdrJson () none0 (fun _ => ⟨_, rfl, hdr_found _⟩) (fun _ _ => rfl)

/-! ## Refutation helpers -/

theorem empty_claims_grammar :
    ∃ claims, JoseProtoSpec.ClaimsGrammar [] claims := by
  exists { iss := none, sub := none, aud := none, exp := none, nbf := none, iat := none, jti := none }
  refine ⟨by simp [JoseProtoSpec.NamesUnique], rfl, rfl, ?_⟩
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact ⟨rfl, rfl⟩

theorem dots_framing_rhs :
    ∃ h p s, dots.val = h ++ [JoseProtoSpec.dot] ++ p ++ [JoseProtoSpec.dot] ++ s ∧
      JoseProtoSpec.dot ∉ h ∧ JoseProtoSpec.dot ∉ p ∧ JoseProtoSpec.dot ∉ s ∧
      (0#usize : Usize).val = h.length ∧ (1#usize : Usize).val = h.length + 1 + p.length :=
  ⟨[], [], [], by simp [dots]⟩

theorem compact_validation_none0_false {D O P A S C V} {p : Bytes}
    (h : JoseProtoSpec.CompactValidation D O P A S C V none0.val p) : False := by
  unfold JoseProtoSpec.CompactValidation at h
  casesm* ∃ _, _
  casesm* _ ∧ _
  rename_i onWire _ _ _ _ _ _ _ _
  have len := congrArg List.length onWire
  simp [none0] at len

theorem compact_validation_wire_nonempty {key p : Bytes}
    (h : JoseProtoSpec.RfcEd25519CompactValidation .reject .reject (fun _ => False)
      .acceptViolations .cofactored key none0.val p) : False :=
  compact_validation_none0_false h

theorem jwt_validation_wire_nonempty {key aud : Bytes} {now : Rat} {claims : JoseProtoSpec.Claims}
    (h : JoseProtoSpec.RfcEd25519SignedJwtValidation .reject .reject .reject (fun _ => False)
      .acceptViolations .cofactored key aud now 0 0 none0.val claims) : False := by
  unfold JoseProtoSpec.RfcEd25519SignedJwtValidation JoseProtoSpec.SignedJwtValidation
    JoseProtoSpec.DirectSignedJwtValidation at h
  casesm* ∃ _, _
  rename_i h
  exact compact_validation_none0_false h.1

theorem uri_none0_false (h : JoseProtoSpec.Uri3986 none0.val) : False := by
  unfold JoseProtoSpec.Uri3986 JoseProtoSpec.Rfc3986.Uri at h
  casesm* ∃ _, _
  casesm* _ ∧ _
  rename_i spelled
  have len := congrArg List.length spelled
  simp [none0] at len

theorem uri_oneColon_false (h : JoseProtoSpec.Uri3986 oneColon.val) : False := by
  unfold JoseProtoSpec.Uri3986 JoseProtoSpec.Rfc3986.Uri at h
  obtain ⟨scheme, h⟩ := h
  casesm* ∃ _, _
  have hsch : JoseProtoSpec.Rfc3986.Scheme scheme := by casesm* _ ∧ _; assumption
  have spelled : ∃ tail, oneColon.val = scheme ++ (58#u8 :: tail) := by
    casesm* _ ∧ _
    rename_i hsp
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hsp
    exact ⟨_, hsp⟩
  unfold JoseProtoSpec.Rfc3986.Scheme at hsch
  obtain ⟨first, rest, hrest⟩ := hsch
  have hs := hrest.1
  have halpha := hrest.2.1
  obtain ⟨tail, hsp⟩ := spelled
  rw [hs] at hsp
  have v : oneColon.val = [49#u8, 58#u8] := by simp [oneColon]
  rw [v] at hsp
  simp only [List.cons_append, List.cons.injEq] at hsp
  rw [← hsp.1] at halpha
  simp [JoseProtoSpec.Rfc3986.alpha] at halpha

theorem expired_claims_false {claims : JoseProtoSpec.Claims}
    (hg : JoseProtoSpec.ClaimsGrammar expiredMembers claims)
    (hv : JoseProtoSpec.ClaimsValid JoseProtoSpec.Uri3986 recipient1.audience.val
      (recipient1.now.val : Rat) claims) : False := by
  have expC : JoseProtoSpec.OptionalClaim JoseProtoSpec.NumberValue
      (JoseProtoSpec.lookup (JoseProtoSpec.utf8 "exp") expiredMembers) claims.exp := by
    unfold JoseProtoSpec.ClaimsGrammar at hg; casesm* _ ∧ _; assumption
  have expOk : ∀ exp, claims.exp = some exp → (recipient1.now.val : Rat) < exp := by
    unfold JoseProtoSpec.ClaimsValid at hv; casesm* _ ∧ _; assumption
  have lookupExp : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "exp") expiredMembers =
      some (.number 0) := by decide
  rw [lookupExp] at expC
  obtain ⟨q, hq, hc⟩ := expC
  simp only [JoseProtoSpec.NumberValue, Option.some.injEq] at hq
  have := expOk q hc
  rw [← hq] at this
  revert this
  norm_num [recipient1]

theorem expired_claims_leeway_false {claims : JoseProtoSpec.Claims}
    (hg : JoseProtoSpec.ClaimsGrammar expiredMembers claims)
    (hv : JoseProtoSpec.ClaimsValidWithLeeway JoseProtoSpec.Uri3986 recipient1.audience.val
      (recipient1.now.val : Rat) 0 0 claims) : False := by
  have expC : JoseProtoSpec.OptionalClaim JoseProtoSpec.NumberValue
      (JoseProtoSpec.lookup (JoseProtoSpec.utf8 "exp") expiredMembers) claims.exp := by
    unfold JoseProtoSpec.ClaimsGrammar at hg; casesm* _ ∧ _; assumption
  have expOk : ∀ exp, claims.exp = some exp → (recipient1.now.val : Rat) < exp + 0 := by
    unfold JoseProtoSpec.ClaimsValidWithLeeway JoseProtoSpec.DateValidWithLeeway at hv
    casesm* _ ∧ _; assumption
  have lookupExp : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "exp") expiredMembers =
      some (.number 0) := by decide
  rw [lookupExp] at expC
  obtain ⟨q, hq, hc⟩ := expC
  simp only [JoseProtoSpec.NumberValue, Option.some.injEq] at hq
  have := expOk q hc
  simp only [add_zero] at this
  rw [← hq] at this
  revert this
  norm_num [recipient1]

end JoseAcceptance
