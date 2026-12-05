import RfcAcceptance
import JoseProofs.Top.CodecRfc
import JoseProofs.Top.FieldsRfc
import JoseProofs.Top.JwkRfc
import JoseProofs.Top.VerifyRfc
import JoseProofs.Top.VerifyExample
import JoseProofs.Top.UriRfc
import JoseProofs.Top.ClaimsRfc
import JoseProofs.Top.JwtRfc
import Jose.Witnesses.ProtoSpec
import JoseProofs.Top.PublicRfc
import JoseProofs.Top.PublicExample

/-! # JOSE compact JWS: the RFC acceptance test

The top theorems of this package, each checked by `#rfc_acceptance`
against `rfc/jose` (`Jose.Spec.ProtoSpec`), and the coverage of the spec's codec
rules. See `core/verification/README.md`, "The RFC acceptance test".

The public functions `verify_jws`, `verify_jwt`, `decode_jwk` and
`decode_public_jwk` are stated in `JosePublicRfc` with the shipped codec and
parser (proved from `protocols/json` in `JoseBase64Instance` and
`JoseIndexedParser`); their witnesses (`JosePublicExample`) are runs of the
shipped decoder on the RFC 8037 A.1 key, a JWS, a JWT and a JWK.

The base64url implementation the encoder and decoder theorems quantify
over is shown to exist by `model`, which encodes with
`JoseProtoSpec.base64url` and decodes with the RFC 4648 decoder of
`rfc/json` (`JsonProtoSpec.Base64.decodeWith .reject`). The witnesses use
an empty header and payload and a 64-octet zero signature.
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
      output'.val = raw ++ output.val.drop n.val :=
  ⟨usz raw.length (le_trans h output.property), putSlice raw output h,
    by simp only [put, h, ↓reduceDIte], usz_val _ _, by simp [putSlice, usz_val]⟩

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

#rfc_acceptance JoseCodecRfc.split_rfc
  (witness := ⟨dots, 0#usize, 1#usize, trivial⟩)
  (mutant compact.Compact.split := fun _ => ok (.Err .Compact))
  (refutes := fun claim => by
    have h := (claim dots 0#usize 1#usize).mpr ⟨[], [], [], by simp [dots], by simp, by simp,
      by simp, by simp, by simp⟩
    simp at h)
  (pin := 11368618360147354964)

#rfc_acceptance JoseCodecRfc.encode_jws_rfc
  (witness := ⟨Unit, model, model_encodes, none0, none0, room, sig0,
    by have := wire0_fits; simp only [wire0] at this; simpa [none0] using this, trivial⟩)
  (mutant compact.encode_jws := fun _ _ _ _ out => ok (.Ok 0#usize, out))
  (refutes := fun claim => by
    obtain ⟨stop, final, run, htake⟩ := claim model model_encodes none0 none0 room sig0
      (by have := wire0_fits; simp only [wire0] at this; simpa [none0] using this)
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    have hc : (JoseProtoSpec.compact JoseProtoSpec.base64url none0.val none0.val
        sig0.val).length = 88 := by
      have := wire0_length
      simp only [wire0] at this
      simpa [none0] using this
    rw [← htake] at hc
    simp at hc)
  (pin := 4927039874395282595)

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

#rfc_acceptance JoseCodecRfc.encode_jws_creation_rfc
  (witness := ⟨Unit, model, model_encodes, fun _ => True, JoseProtoSpec.Satisfiable.privateKey,
    hdrA4, payloadA4, roomA4, sigA4, a4_header, a4_signed, a4_fits, trivial⟩)
  (mutant compact.encode_jws := fun _ _ _ _ out => ok (.Ok 0#usize, out))
  (refutes := fun claim => by
    obtain ⟨stop, final, run, creation⟩ := claim model model_encodes (fun _ => True)
      JoseProtoSpec.Satisfiable.privateKey hdrA4 payloadA4 roomA4 sigA4 a4_header a4_signed a4_fits
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact JoseProtoSpec.Satisfiable.emptyWire_fails _ _ _ _ (by simpa using creation))
  (pin := 2926072692262294114)

#rfc_acceptance JoseCodecRfc.decode_jws_rfc
  (witness := ⟨Unit, model, model_decodes, [], [], sig0.val, wire0s, none0, none0,
    by simp [wire0s, wire0], by simp [sig0], by simp, by simp, trivial⟩)
  (mutant compact.decode_jws := fun _ _ h p => ok (.Err .Compact, h, p))
  (refutes := fun claim => by
    obtain ⟨_, _, _, run, _⟩ := claim model model_decodes [] [] sig0.val wire0s none0 none0
      (by simp [wire0s, wire0]) (by simp [sig0]) (by simp) (by simp)
    simp at run)
  (pin := 8437447412990123524)

/-- A JSON object view with no members. -/
def emptyJson : json.JsonObject Unit where
  member _ _ _ := ok none
  kind _ _ := ok .Other
  span _ _ := ok ⟨0#usize, 0#usize⟩
  strings _ _ := ok false
  string_eq _ _ _ _ := ok false
  has_string _ _ _ _ := ok false
  copy_text _ _ _ output := ok (.Err .Json, output)
  element _ _ _ := ok none
  number_order _ _ _ _ := ok (.Err .Json)

/-- A zero Ed25519 public key. -/
def key0 : jwk.PublicJwk := ⟨Array.make 32#usize (List.replicate 32 0#u8) (by simp)⟩

/-- A zeroed thumbprint input buffer. -/
def thumb0 : Array U8 79#usize := Array.make 79#usize (List.replicate 79 0#u8) (by simp)

#rfc_acceptance JoseFieldsRfc.thumbprint_input_rfc
  (witness := ⟨Unit, model, model_encodes, key0, thumb0, trivial⟩)
  (mutant jwk.thumbprint_input := fun _ _ output => ok (.Ok (), output))
  (refutes := fun claim => by
    obtain ⟨final, run, meaning⟩ := claim model model_encodes key0 thumb0
    simp only [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, rfl⟩ := run
    have opening : (JoseProtoSpec.utf8 "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"").head? =
        some 123#u8 := by decide
    have first := congrArg List.head? meaning
    simp only [JoseProtoSpec.thumbprintInput, List.head?_append, opening, Option.some_or] at first
    simp [thumb0] at first)
  (pin := 17488637619573455556)

#rfc_acceptance JoseFieldsRfc.check_header_rfc
  (witness := ⟨Unit, emptyJson, (), none0, none0, [], fun _ => .other,
    by simp [JoseProtoSpec.NamesUnique],
    fun _ => ⟨none, rfl, by simp [JoseProtoSpec.lookup]⟩,
    fun _ _ => by simp [emptyJson], trivial⟩)
  (mutant jwt.check_header := fun _ _ _ _ => ok (.Ok ()))
  (refutes := fun claim => by
    have h := (claim emptyJson () none0 none0 [] (fun _ => .other)
      (by simp [JoseProtoSpec.NamesUnique])
      (fun _ => ⟨none, rfl, by simp [JoseProtoSpec.lookup]⟩)
      (fun _ _ => by simp [emptyJson])).mp rfl
    simp [JoseProtoSpec.CompactHeader, JoseProtoSpec.lookup] at h)
  (pin := 16364210646821573948)

#rfc_acceptance JoseFieldsRfc.parse_claims_rfc
  (witness := ⟨Unit, emptyJson, (), none0, [], fun _ => .other, fun _ => none,
    fun _ => ⟨0#usize, 0#usize⟩, by simp [JoseProtoSpec.NamesUnique], fun _ => rfl,
    fun _ => by simp [JoseProtoSpec.lookup], fun _ => ⟨.Other, rfl, by simp⟩,
    fun _ h => by simp [emptyJson] at h, fun _ => rfl,
    ⟨none, none, none, none, none, none, none⟩, trivial⟩)
  (mutant jwt.parse_claims := fun _ _ _ => ok (.Err .Json))
  (refutes := fun claim => by
    have h := (claim emptyJson () none0 [] (fun _ => .other) (fun _ => none)
      (fun _ => ⟨0#usize, 0#usize⟩) (by simp [JoseProtoSpec.NamesUnique]) (fun _ => rfl)
      (fun _ => by simp [JoseProtoSpec.lookup]) (fun _ => ⟨.Other, rfl, by simp⟩)
      (fun _ h => by simp [emptyJson] at h) (fun _ => rfl)
      ⟨none, none, none, none, none, none, none⟩).mpr
      ⟨rfl, ⟨none, none, none, none, none, none, none⟩,
        by simp [JoseProtoSpec.NamesUnique], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp at h)
  (pin := 15111135551712121021)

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
      refine ⟨octets.map byte, ?_, ?_, by simpa using fits, ?_⟩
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
  span _ _ := ok ⟨0#usize, 0#usize⟩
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

theorem jwk_unique : JoseProtoSpec.NamesUnique jwkMembers := by
  unfold JoseProtoSpec.NamesUnique jwkMembers; decide

theorem x0_length : x0.length = 43 := JoseProtoSpec.base64url_key_length _ (by simp [key0])

theorem x0_length' : List.length (α := U8) x0 = 43 := x0_length

/-- The translated key decoder reads the zero key from `x`. -/
theorem jwk_decode_x : jwk.decode_key model jwkJson () none0 3#usize = ok (.Ok key0.x) := by
  have v3 : jwkValue 3#usize = .text x0 := by decide
  let text0 := Array.to_slice (Array.repeat 43#usize 0#u8)
  obtain ⟨n, out, copyRun, nv, outv⟩ := put_fits x0 text0 (by
    have := x0_length
    simp [text0, Array.to_slice]
    omega)
  have copy : jwkJson.copy_text () none0 3#usize text0 = ok (.Ok n, out) := by
    simp only [jwkJson, v3]
    exact copyRun
  have outSize : out.val.length = (43#usize : Usize).val := by
    rw [outv, nv, x0_length']
    have := x0_length
    simp [text0, Array.to_slice]
    omega
  have outExact : out.val = x0 := by
    rw [outv, nv, x0_length']
    simp [text0, Array.to_slice]
  have nEq : n = jwk.ENCODED_KEY_BYTES := by
    apply UScalar.eq_of_val_eq
    rw [nv, x0_length']
    simp [jwk.ENCODED_KEY_BYTES]
  let key32 := Array.to_slice (Array.repeat 32#usize 0#u8)
  obtain ⟨m, out2, decodeRun, mv, out2v⟩ := model_decodes
    (Array.to_slice (Array.from_slice (Array.repeat 43#usize 0#u8) out)) key0.x.val key32
    (by simp [Array.to_slice, Array.from_slice_val _ _ outSize, outExact, x0])
    (by simp [key32, key0, Array.to_slice])
  have mEq : m = jwk.PUBLIC_KEY_BYTES := by
    apply UScalar.eq_of_val_eq
    rw [mv]
    simp [key0, jwk.PUBLIC_KEY_BYTES]
  have out2Size : out2.val.length = (32#usize : Usize).val := by
    rw [out2v, mv]
    simp [key0, key32, Array.to_slice]
  have keyBack : Array.from_slice (Array.repeat 32#usize 0#u8) out2 = key0.x := by
    refine Aeneas.Std.Array.ext _ _ ?_
    rw [Array.from_slice_val _ _ out2Size, out2v, mv]
    simp [key0, key32, Array.to_slice]
  unfold jwk.decode_key
  simp [lift, Array.to_slice_mut, text0, key32, copy, nEq, decodeRun, mEq, keyBack,
    core.result.Result.Insts.CoreOpsTry.branch]

/-- The translated JWK reader accepts `jwkMembers`. -/
theorem jwk_accepted : jwk.key_members model jwkJson () none0 =
    ok (.Ok ⟨key0, none⟩) := by
  have none_use : jwkHandle (JoseProtoSpec.utf8 "use") = none := by decide
  have alg : jwkHandle (JoseProtoSpec.utf8 "alg") = some 0#usize := by decide
  have kty : jwkHandle (JoseProtoSpec.utf8 "kty") = some 1#usize := by decide
  have crv : jwkHandle (JoseProtoSpec.utf8 "crv") = some 2#usize := by decide
  have x : jwkHandle (JoseProtoSpec.utf8 "x") = some 3#usize := by decide
  have none_d : jwkHandle (JoseProtoSpec.utf8 "d") = none := by decide
  have v0 : jwkValue 0#usize = .text (JoseProtoSpec.utf8 "Ed25519") := by decide
  have v1 : jwkValue 1#usize = .text (JoseProtoSpec.utf8 "OKP") := by decide
  have v2 : jwkValue 2#usize = .text (JoseProtoSpec.utf8 "Ed25519") := by decide
  have v3 : jwkValue 3#usize = .text x0 := by decide
  have member : ∀ fieldName : Slice U8,
      jwkJson.member () none0 fieldName = ok (jwkHandle fieldName.val) := fun _ => rfl
  have string : ∀ (i : Usize) (query : Slice U8), jwkJson.string_eq () none0 i query =
      ok (decide (jwkValue i = .text query.val)) := fun _ _ => rfl
  unfold jwk.key_members jwk.public_members jwk.key_use json.member_eq
  simp only [member, string, lift, bind_ok, JoseJwkRfc.literal_use, JoseJwkRfc.literal_alg,
    JoseJwkRfc.literal_ed25519, JoseJwkRfc.literal_kty, JoseJwkRfc.literal_okp,
    JoseJwkRfc.literal_crv, JoseJwkRfc.literal_x, JoseJwkRfc.literal_d, none_use, alg, kty, crv,
    x, none_d, v0, v1, v2, core.result.Result.Insts.CoreOpsTry.branch, decide_true,
    ↓reduceIte]
  simp [jwk_decode_x, key0]

/-- The translated public JWK reader accepts `jwkMembers`. -/
theorem jwk_public_accepted : jwk.public_key_members model jwkJson () none0 = ok (.Ok key0) := by
  have none_use : jwkHandle (JoseProtoSpec.utf8 "use") = none := by decide
  have alg : jwkHandle (JoseProtoSpec.utf8 "alg") = some 0#usize := by decide
  have kty : jwkHandle (JoseProtoSpec.utf8 "kty") = some 1#usize := by decide
  have crv : jwkHandle (JoseProtoSpec.utf8 "crv") = some 2#usize := by decide
  have x : jwkHandle (JoseProtoSpec.utf8 "x") = some 3#usize := by decide
  have none_d : jwkHandle (JoseProtoSpec.utf8 "d") = none := by decide
  have v0 : jwkValue 0#usize = .text (JoseProtoSpec.utf8 "Ed25519") := by decide
  have v1 : jwkValue 1#usize = .text (JoseProtoSpec.utf8 "OKP") := by decide
  have v2 : jwkValue 2#usize = .text (JoseProtoSpec.utf8 "Ed25519") := by decide
  have member : ∀ fieldName : Slice U8,
      jwkJson.member () none0 fieldName = ok (jwkHandle fieldName.val) := fun _ => rfl
  have string : ∀ (i : Usize) (query : Slice U8), jwkJson.string_eq () none0 i query =
      ok (decide (jwkValue i = .text query.val)) := fun _ _ => rfl
  unfold jwk.public_key_members jwk.public_members jwk.key_use json.member_eq
  simp only [member, string, lift, bind_ok, JoseJwkRfc.literal_use, JoseJwkRfc.literal_alg,
    JoseJwkRfc.literal_ed25519, JoseJwkRfc.literal_kty, JoseJwkRfc.literal_okp,
    JoseJwkRfc.literal_crv, JoseJwkRfc.literal_x, JoseJwkRfc.literal_d, none_use, alg, kty, crv,
    x, none_d, v0, v1, v2, core.result.Result.Insts.CoreOpsTry.branch, decide_true,
    ↓reduceIte]
  simp [jwk_decode_x, key0]

/-- The empty view's assumptions for a JWK. -/
theorem emptyJson_string (i : Usize) (query : Slice U8) :
    emptyJson.string_eq () none0 i query =
      ok (decide ((fun _ => JoseProtoSpec.Value.other) i = .text query.val)) := by
  simp [emptyJson]

#rfc_acceptance JoseJwkRfc.key_members_rfc
  (witness := ⟨Unit, Unit, model, jwkJson, (), none0, jwkMembers, jwkValue, jwkHandle, jwk_unique,
    fun _ => rfl, jwk_found, fun _ _ => rfl, jwk_copies, model_decodes_only, ⟨key0, none⟩,
    jwk_accepted, trivial⟩)
  (mutant jwk.key_members := fun _ _ _ _ => ok (.Ok ⟨key0, none⟩))
  (refutes := fun claim => by
    have h := claim model emptyJson () none0 [] (fun _ => .other) (fun _ => none)
      (by simp [JoseProtoSpec.NamesUnique]) (fun _ => rfl) (fun _ => by simp [JoseProtoSpec.lookup])
      emptyJson_string emptyJson_copies model_decodes_only ⟨key0, none⟩ rfl
    simp [JoseProtoSpec.RfcJwkValidation, JoseProtoSpec.JwkValidation,
      JoseProtoSpec.resolveMembers, JoseProtoSpec.Ed25519Okp, JoseProtoSpec.lookup] at h)
  (pin := 12114072795341130806)

#rfc_acceptance JoseJwkRfc.public_key_members_rfc
  (witness := ⟨Unit, Unit, model, jwkJson, (), none0, jwkMembers, jwkValue, jwkHandle, jwk_unique,
    fun _ => rfl, jwk_found, fun _ _ => rfl, jwk_copies, model_decodes_only, key0,
    jwk_public_accepted, trivial⟩)
  (mutant jwk.public_key_members := fun _ _ _ _ => ok (.Ok key0))
  (refutes := fun claim => by
    have h := claim model emptyJson () none0 [] (fun _ => .other) (fun _ => none)
      (by simp [JoseProtoSpec.NamesUnique]) (fun _ => rfl) (fun _ => by simp [JoseProtoSpec.lookup])
      emptyJson_string emptyJson_copies model_decodes_only key0 rfl
    simp [JoseProtoSpec.RfcJwkValidation, JoseProtoSpec.JwkValidation,
      JoseProtoSpec.resolveMembers, JoseProtoSpec.Ed25519Okp, JoseProtoSpec.lookup] at h)
  (pin := 15335473535199577957)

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
  span _ _ := ok ⟨0#usize, 0#usize⟩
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
  · refine ⟨JoseVerifyExample.members, hdrValue, ?_, hdr_unique,
      fun fieldName => ⟨_, rfl, hdr_found _⟩, fun _ _ => rfl⟩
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
def ws1 : jwt.Workspace := ⟨room, room, room, ⟨0#usize, 0#usize, 0#usize, 0#usize⟩⟩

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
  refine ⟨(), by simp [hdrParser, hb], ?_⟩
  have alg : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "alg") JoseVerifyExample.members =
      some (.text (JoseProtoSpec.utf8 "Ed25519")) := by decide
  have crit : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "crit") JoseVerifyExample.members = none := by
    decide
  have noCty : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "cty") JoseVerifyExample.members = none := by
    decide
  refine (JoseFieldsRfc.check_header_rfc hdrJson () bytes typJwt JoseVerifyExample.members hdrValue
    hdr_unique (fun fieldName => ⟨_, rfl, hdr_found _⟩) (fun _ _ => rfl)).mpr
    ⟨⟨hdr_unique, ⟨_, alg, rfl⟩, by simp [JoseProtoSpec.CriticalRecipient, crit]⟩, fun critical => ?_,
      Or.inl (by decide), by decide, by decide, crit, by decide,
      by simp [JoseProtoSpec.DirectJwtContent, noCty], noCty⟩
  cases critical <;> simp [JoseProtoSpec.CriticalChoice.Holds, JoseProtoSpec.CriticalProducer, crit]

#rfc_acceptance JoseVerifyRfc.verify_compact_rfc
  (witness := by
    obtain ⟨n, final, back, run⟩ := verify_accepted
    exact ⟨Unit, Unit, Unit, Unit, model, hdrParser, edVerifier, .cofactored, model_decodes,
      model_progress, model_decodes_only, hdr_parses, ed_verifies, wire1s, typJwt, pk0, ws1, n,
      final, back, run, .acceptViolations, trivial⟩)
  (mutant jwt.verify_compact := fun _ _ _ _ _ _ workspace => ok (.Ok 0#usize, workspace, fun w => w))
  (refutes := fun claim => by
    have h := claim model hdrParser edVerifier .cofactored model_decodes model_progress
      model_decodes_only hdr_parses ed_verifies none0 typJwt pk0 ws1 0#usize ws1 (fun w => w) rfl
      .acceptViolations
    obtain ⟨_, _, _, _, _, _, _, _, _, _, onWire, _⟩ := h
    have len := congrArg List.length onWire
    simp [none0] at len)
  (pin := 1941278360299981404)

/-- `s:`, the shortest URI. -/
def sColon : Slice U8 := Slice.from [115#u8, 58#u8] (by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  simp; omega)

/-- `1:`, which has a colon and is no URI. -/
def oneColon : Slice U8 := Slice.from [49#u8, 58#u8] (by
  have : 4294967295 ≤ Usize.max := by scalar_tac
  simp; omega)

theorem add_lit {x y z : Usize} (h : x.val + y.val = z.val) : x + y = ok z := by
  obtain ⟨w, run, wv⟩ := JoseCodec.ok_of_spec (UScalar.add_spec (x := x) (y := y) (by
    have := z.hBounds
    rw [← h] at this
    scalar_tac))
  rw [run]
  congr
  apply UScalar.eq_of_val_eq
  rw [wv, h]

theorem sColon_val : sColon.val = [115#u8, 58#u8] := by simp [sColon]

theorem sColon_len : sColon.len = 2#usize := by
  apply UScalar.eq_of_val_eq
  simp [Slice.len, sColon_val]

theorem sColon_index (i : Usize) (x : U8) (h : sColon.val[i.val]? = some x) :
    sColon.index_usize i = ok x := by
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, h]

theorem sColon_colon : uri.find_loop sColon sColon.len 58#u8 0#usize = ok 1#usize := by
  have r0 := sColon_index 0#usize 115#u8 (by simp [sColon_val])
  have r1 := sColon_index 1#usize 58#u8 (by simp [sColon_val])
  have step : uri.find_loop sColon 2#usize 58#u8 1#usize = ok 1#usize := by
    rw [uri.find_loop]
    simp [r1]
  rw [uri.find_loop, sColon_len]
  simp [r0, add_lit (x := 0#usize) (y := 1#usize) (z := 1#usize) (by simp), step]

theorem sColon_uri : uri.is_uri sColon = ok true := by
  have r0 := sColon_index 0#usize 115#u8 (by simp [sColon_val])
  have scheme : uri.run_loop sColon 1#usize uri.Class.Scheme 1#usize = ok true := by
    rw [uri.run_loop]; simp
  have hash : uri.find_loop sColon 2#usize 35#u8 2#usize = ok 2#usize := by
    rw [uri.find_loop]; simp
  have question : uri.find_loop sColon 2#usize 63#u8 2#usize = ok 2#usize := by
    rw [uri.find_loop]; simp
  unfold uri.is_uri uri.scheme uri.hier_part uri.optional_query
  simp only [uri.find, uri.run]
  rw [sColon_colon]
  have two : (1#usize : Usize) + 1#usize = ok 2#usize := add_lit (by simp)
  simp [sColon_len, r0, uri.is_alpha, scheme, two, hash, question]

#rfc_acceptance JoseUriRfc.is_uri_rfc
  (witness := ⟨sColon, sColon_uri, trivial⟩)
  (mutant uri.is_uri := fun _ => ok true)
  (refutes := fun claim => by
    obtain ⟨scheme, hier, query, fragment, _, _, _, _, spelled⟩ := claim none0 rfl
    have len := congrArg List.length spelled
    simp [none0] at len)
  (pin := 1293598312096123766)

theorem empty_string_or_uri : uri.string_or_uri none0 = ok true := by
  unfold uri.string_or_uri
  simp only [uri.find]
  rw [uri.find_loop]
  simp [none0, Slice.len]

#rfc_acceptance JoseUriRfc.string_or_uri_rfc
  (witness := ⟨none0, empty_string_or_uri, trivial⟩)
  (mutant uri.string_or_uri := fun _ => ok true)
  (refutes := fun claim => by
    have h := claim oneColon rfl (by simp [oneColon])
    obtain ⟨scheme, hier, query, fragment, ⟨first, rest, rfl, alpha, _⟩, _, _, _, spelled⟩ := h
    have v : oneColon.val = [49#u8, 58#u8] := by simp [oneColon]
    rw [v] at spelled
    simp only [List.cons_append, List.cons.injEq] at spelled
    rw [← spelled.1] at alpha
    simp [JoseProtoSpec.Rfc3986.alpha] at alpha)
  (pin := 13801617386503543284)

/-- No registered claim. -/
def noClaims : jwt.RegisteredClaims := ⟨none, none, none, none, none, none, none⟩

theorem empty_claims_parse : jwt.parse_claims emptyJson () none0 = ok (.Ok noClaims) :=
  (JoseFieldsRfc.parse_claims_rfc emptyJson () none0 [] (fun _ => .other) (fun _ => none)
    (fun _ => ⟨0#usize, 0#usize⟩) (by simp [JoseProtoSpec.NamesUnique]) (fun _ => rfl)
    (fun _ => by simp [JoseProtoSpec.lookup]) (fun _ => ⟨.Other, rfl, by simp⟩)
    (fun _ h => by simp [emptyJson] at h) (fun _ => rfl) noClaims).mpr
    ⟨rfl, ⟨none, none, none, none, none, none, none⟩,
      by simp [JoseProtoSpec.NamesUnique], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A recipient at time 1. -/
def recipient1 : jwt.Recipient := ⟨none0, 1#u64⟩

theorem empty_claims_valid :
    jwt.validate_claims emptyJson () none0 recipient1 none0 = ok (.Ok noClaims, none0) := by
  unfold jwt.validate_claims
  rw [empty_claims_parse]
  unfold jwt.claim_uri jwt.audience_uris jwt.check_audience jwt.check_dates
  simp [emptyJson, core.result.Result.Insts.CoreOpsTry.branch, lift]

/-- A claims object whose `exp` is 0. -/
def expiredMembers : JoseProtoSpec.Object := [(JoseProtoSpec.utf8 "exp", .number 0)]

def expiredHandle (n : Bytes) : Option Usize := if n = JoseProtoSpec.utf8 "exp" then some 0#usize else none

def expiredValue (i : Usize) : JoseProtoSpec.Value := if i = 0#usize then .number 0 else .other

/-- A JSON object view of `expiredMembers`. -/
def expiredJson : json.JsonObject Unit where
  member _ _ fieldName := ok (expiredHandle fieldName.val)
  kind _ i := ok (if i = 0#usize then .Number else .Other)
  span _ _ := ok ⟨0#usize, 0#usize⟩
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

#rfc_acceptance JoseClaimsRfc.validate_claims_rfc
  (witness := ⟨Unit, emptyJson, (), none0, [], fun _ => .other, fun _ => none,
    fun _ => ⟨0#usize, 0#usize⟩, by simp [JoseProtoSpec.NamesUnique], fun _ => rfl,
    fun _ => by simp [JoseProtoSpec.lookup], fun _ => ⟨.Other, rfl, by simp⟩,
    fun _ h => by simp [emptyJson] at h, fun _ => rfl, fun _ _ => by simp [emptyJson],
    fun _ _ _ _ h => by simp [emptyJson] at h, fun _ _ _ _ h => by simp [emptyJson] at h,
    fun _ _ wrong => by simp at wrong, fun _ _ _ wrong => by simp at wrong,
    recipient1, none0, noClaims, none0, empty_claims_valid, trivial⟩)
  (mutant jwt.validate_claims := fun _ _ _ _ text => ok (.Ok noClaims, text))
  (refutes := fun claim => by
    obtain ⟨claims, ⟨_, _, _, _, expC, _, _, _⟩, ⟨_, _, _, expOk, _⟩⟩ :=
      claim expiredJson () none0 expiredMembers expiredValue expiredHandle
        (fun _ => ⟨0#usize, 0#usize⟩) (by simp [JoseProtoSpec.NamesUnique, expiredMembers])
        (fun _ => rfl) expired_found expired_kind
        (fun i h => by
          by_cases zero : i = 0#usize <;> simp [expiredJson, zero] at h)
        (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ h => by simp [expiredJson] at h)
        (fun _ _ _ _ h => by simp [expiredJson] at h)
        (fun i ss h => by
          by_cases zero : i = 0#usize <;> simp [expiredValue, zero] at h)
        expired_orders recipient1 none0 noClaims none0 rfl
    have lookupExp : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "exp") expiredMembers =
        some (.number 0) := by decide
    rw [lookupExp] at expC
    obtain ⟨q, hq, hc⟩ := expC
    simp only [JoseProtoSpec.NumberValue, Option.some.injEq] at hq
    have := expOk q hc
    rw [← hq] at this
    revert this
    norm_num [recipient1])
  (pin := 14407069469082640914)

#rfc_acceptance JoseClaimsRfc.validate_claims_leeway_rfc
  (witness := ⟨Unit, emptyJson, (), none0, [], fun _ => .other, fun _ => none,
    fun _ => ⟨0#usize, 0#usize⟩, by simp [JoseProtoSpec.NamesUnique], fun _ => rfl,
    fun _ => by simp [JoseProtoSpec.lookup], fun _ => ⟨.Other, rfl, by simp⟩,
    fun _ h => by simp [emptyJson] at h, fun _ => rfl, fun _ _ => by simp [emptyJson],
    fun _ _ _ _ h => by simp [emptyJson] at h, fun _ _ _ _ h => by simp [emptyJson] at h,
    fun _ _ wrong => by simp at wrong, fun _ _ _ wrong => by simp at wrong,
    recipient1, none0, noClaims, none0, empty_claims_valid, trivial⟩)
  (mutant jwt.validate_claims := fun _ _ _ _ text => ok (.Ok noClaims, text))
  (refutes := fun claim => by
    obtain ⟨claims, ⟨_, _, _, _, expC, _, _, _⟩, ⟨_, _, _, _, _, expOk, _⟩⟩ :=
      claim expiredJson () none0 expiredMembers expiredValue expiredHandle
        (fun _ => ⟨0#usize, 0#usize⟩) (by simp [JoseProtoSpec.NamesUnique, expiredMembers])
        (fun _ => rfl) expired_found expired_kind
        (fun i h => by
          by_cases zero : i = 0#usize <;> simp [expiredJson, zero] at h)
        (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ h => by simp [expiredJson] at h)
        (fun _ _ _ _ h => by simp [expiredJson] at h)
        (fun i ss h => by
          by_cases zero : i = 0#usize <;> simp [expiredValue, zero] at h)
        expired_orders recipient1 none0 noClaims none0 rfl
    have lookupExp : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "exp") expiredMembers =
        some (.number 0) := by decide
    rw [lookupExp] at expC
    obtain ⟨q, hq, hc⟩ := expC
    simp only [JoseProtoSpec.NumberValue, Option.some.injEq] at hq
    have := expOk q hc
    simp only [add_zero] at this
    rw [← hq] at this
    revert this
    norm_num [recipient1])
  (pin := 17205313881671062086)

/-- A JSON view of the example JWT's two objects: `true` is the header and
`false` the empty claims set. -/
def jwtJson : json.JsonObject Bool where
  member doc _ fieldName := ok (if doc then hdrHandle fieldName.val else none)
  kind doc i := ok (if doc = true ∧ (i = 0#usize ∨ i = 1#usize) then .String else .Other)
  span _ _ := ok ⟨0#usize, 0#usize⟩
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
    refine ⟨JoseVerifyExample.members, hdrValue, hdrHandle, fun _ => ⟨0#usize, 0#usize⟩,
      by rw [hb]; exact JoseVerifyExample.header_object, hdr_unique,
      fun _ => by simp [jwtParser, jwtJson], hdr_found, fun i => ?_, fun i k => ?_,
      fun _ => rfl, fun _ _ => by simp [jwtParser, jwtJson],
      fun _ _ _ _ k => by simp [jwtParser, jwtJson] at k,
      fun _ _ _ _ k => by simp [jwtParser, jwtJson] at k, fun i ss k => ?_, fun i q now k => ?_⟩
    · rcases hdr_value_cases i with ⟨z, v⟩ | ⟨o, v⟩ | ⟨z, o, v⟩
      · exact ⟨.String, by simp [jwtParser, jwtJson, z], by rw [v]⟩
      · exact ⟨.String, by simp [jwtParser, jwtJson, o], by rw [v]⟩
      · exact ⟨.Other, by simp [jwtParser, jwtJson, z, o], by rw [v]; simp⟩
    · exfalso
      rcases hdr_value_cases i with ⟨z, _⟩ | ⟨o, _⟩ | ⟨z, o, _⟩
      · simp [jwtParser, jwtJson, z] at k
      · simp [jwtParser, jwtJson, o] at k
      · simp [jwtParser, jwtJson, z, o] at k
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
    refine ⟨[], fun _ => .other, fun _ => none, fun _ => ⟨0#usize, 0#usize⟩,
      by rw [hc]; exact JoseVerifyExample.claims_object, by simp [JoseProtoSpec.NamesUnique],
      fun _ => by simp [jwtParser, jwtJson], fun _ => by simp [JoseProtoSpec.lookup],
      fun _ => ⟨.Other, by simp [jwtParser, jwtJson], by simp⟩,
      fun _ k => by simp [jwtParser, jwtJson] at k, fun _ => rfl,
      fun _ _ => by simp [jwtParser, jwtJson], fun _ _ _ _ k => by simp [jwtParser, jwtJson] at k,
      fun _ _ _ _ k => by simp [jwtParser, jwtJson] at k, fun _ _ k => by simp at k,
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
  obtain ⟨members, value, handle, _, object, unique, member, found, _, _, _, string, _⟩ :=
    jwt_parses bytes limits doc h
  exact ⟨members, value, object, unique, fun f => ⟨_, member f, found _⟩, string⟩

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

theorem jwt_claims_parse :
    jwt.parse_claims jwtJson false none0 = ok (.Ok noClaims) :=
  (JoseFieldsRfc.parse_claims_rfc jwtJson false none0 [] (fun _ => .other) (fun _ => none)
    (fun _ => ⟨0#usize, 0#usize⟩) (by simp [JoseProtoSpec.NamesUnique])
    (fun _ => by simp [jwtJson]) (fun _ => by simp [JoseProtoSpec.lookup])
    (fun _ => ⟨.Other, by simp [jwtJson], by simp⟩) (fun _ k => by simp [jwtJson] at k)
    (fun _ => rfl) noClaims).mpr
    ⟨rfl, ⟨none, none, none, none, none, none, none⟩,
      by simp [JoseProtoSpec.NamesUnique], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem jwt_claims_parse_at (source : Slice U8) :
    jwt.parse_claims jwtJson false source = ok (.Ok noClaims) := by
  have : ∀ s, jwt.parse_claims jwtJson false s = jwt.parse_claims jwtJson false none0 := by
    intro s
    unfold jwt.parse_claims jwt.optional_string jwt.audience jwt.optional_date
    simp [jwtJson]
  rw [this, jwt_claims_parse]

theorem jwt_claims_valid (source text : Slice U8) :
    jwt.validate_claims jwtJson false source recipient1 text = ok (.Ok noClaims, text) := by
  unfold jwt.validate_claims
  rw [jwt_claims_parse_at]
  unfold jwt.claim_uri jwt.audience_uris jwt.check_audience jwt.check_dates
  simp [jwtJson, core.result.Result.Insts.CoreOpsTry.branch, lift]

/-- The translated JWT verifier accepts the example. -/
theorem jwt_accepted : ∃ verified final back,
    jwt.verify_compact_jwt model jwtParser edVerifier wire2s typJwt pk0 recipient1 ws1 =
      ok (.Ok verified, final, back) := by
  have alg : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "alg") JoseVerifyExample.members =
      some (.text (JoseProtoSpec.utf8 "Ed25519")) := by decide
  have crit : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "crit") JoseVerifyExample.members = none := by
    decide
  have noCty : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "cty") JoseVerifyExample.members = none := by
    decide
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
      refine ⟨true, by simp [jwtParser, hb], ?_⟩
      refine (JoseFieldsRfc.check_header_rfc jwtJson true bytes typJwt JoseVerifyExample.members
        hdrValue hdr_unique (fun fieldName => ⟨_, by simp [jwtJson], hdr_found _⟩)
        (fun _ _ => by simp [jwtJson])).mpr
        ⟨⟨hdr_unique, ⟨_, alg, rfl⟩, by simp [JoseProtoSpec.CriticalRecipient, crit]⟩,
          fun critical => ?_, Or.inl (by decide), by decide, by decide, crit, by decide,
          by simp [JoseProtoSpec.DirectJwtContent, noCty], noCty⟩
      cases critical <;> simp [JoseProtoSpec.CriticalChoice.Holds, JoseProtoSpec.CriticalProducer, crit])
    JoseVerifyExample.jwt_signature_valid
  obtain ⟨hd, p, s, _, spelled, _, _, _, _, _, payloadMeaning, nLen, limits, _⟩ :=
    JoseVerifyRfc.verify_compact_facts model jwtParser edVerifier .cofactored model_decodes
      model_progress model_decodes_only jwt_header_parses ed_verifies wire2s typJwt pk0 ws1 n final
      back run
  have sameP : p = JoseVerifyExample.claims := by
    rw [onWire, wire2] at spelled
    unfold JoseProtoSpec.compact JoseProtoSpec.signingInput at spelled
    obtain ⟨_, encodedP, _⟩ := JoseProtoSpec.Satisfiable.compact_split_unique
      (JoseProtoSpec.base64url_no_dot _) (JoseProtoSpec.base64url_no_dot _)
      (JoseProtoSpec.base64url_no_dot _) (JoseProtoSpec.base64url_no_dot _) spelled
    have left := JoseProtoSpec.Satisfiable.decode64_base64url JoseVerifyExample.claims
    rw [encodedP] at left
    exact (JoseProtoSpec.Satisfiable.decode64_functional
      (JoseProtoSpec.Satisfiable.decode64_base64url p) left)
  subst sameP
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
  refine ⟨⟨n, noClaims⟩, ?_⟩
  unfold jwt.verify_compact_jwt
  rw [run]
  have inst : jwtParser.JsonObjectInst = jwtJson := rfl
  have valid := jwt_claims_valid payload final.text
  simp [core.result.Result.Insts.CoreOpsTry.branch, Slice.index_SliceIndexRangeToUsizeSliceInst,
    payloadRun, parsed, inst, valid]

#rfc_acceptance JoseJwtRfc.verify_compact_jwt_rfc
  (witness := by
    obtain ⟨verified, final, back, run⟩ := jwt_accepted
    exact ⟨Unit, Unit, Bool, Unit, model, jwtParser, edVerifier, .cofactored, model_decodes,
      model_progress, model_decodes_only, jwt_parses, ed_verifies, wire2s, typJwt, pk0,
      recipient1, ws1, verified, final, back, run, .acceptViolations, trivial⟩)
  (mutant jwt.verify_compact_jwt :=
    fun _ _ _ _ _ _ _ workspace => ok (.Ok ⟨0#usize, noClaims⟩, workspace, fun w => w))
  (refutes := fun claim => by
    obtain ⟨_, ⟨_, _, _, ⟨_, _, _, _, _, _, _, _, _, _, onWire, _⟩, _⟩, _⟩ :=
      claim model jwtParser edVerifier .cofactored model_decodes model_progress model_decodes_only
        jwt_parses ed_verifies none0 typJwt pk0 recipient1 ws1 ⟨0#usize, noClaims⟩ ws1
        (fun w => w) rfl .acceptViolations
    have len := congrArg List.length onWire
    simp [none0] at len)
  (pin := 11922679841473877404)

#rfc_acceptance JosePublicRfc.verify_jws_rfc
  (witness := by
    obtain ⟨n, final, back, run⟩ := JosePublicExample.jws_accepted
    exact ⟨Unit, JosePublicExample.values, JosePublicExample.exVerifier, .cofactored,
      JosePublicExample.ex_verifies, JosePublicExample.jwsSlice, JosePublicExample.exTyp,
      JosePublicExample.exKey, JosePublicExample.exWorkspace, n, final, back, run, .acceptViolations,
      trivial⟩)
  (mutant jwt.verify_jws := fun _ _ _ _ _ workspace => ok (.Ok 0#usize, workspace, fun w => w))
  (refutes := fun claim => by
    have h := claim JosePublicExample.values JosePublicExample.exVerifier .cofactored
      JosePublicExample.ex_verifies none0 JosePublicExample.exTyp JosePublicExample.exKey
      JosePublicExample.exWorkspace 0#usize JosePublicExample.exWorkspace (fun w => w) rfl
      .acceptViolations
    obtain ⟨_, _, _, _, _, _, _, _, _, _, onWire, _⟩ := h
    have len := congrArg List.length onWire
    simp [none0] at len)
  (pin := 10654621031263443642)

#rfc_acceptance JosePublicRfc.verify_jwt_rfc
  (witness := by
    obtain ⟨verified, final, back, run⟩ := JosePublicExample.jwt_accepted
    exact ⟨Unit, JosePublicExample.values, JosePublicExample.exVerifier, .cofactored,
      JosePublicExample.ex_verifies, JosePublicExample.jwtSlice, JosePublicExample.exTyp,
      JosePublicExample.exKey, JosePublicExample.exRecipient, JosePublicExample.exWorkspace, verified,
      final, back, run, .acceptViolations, trivial⟩)
  (mutant jwt.verify_jwt := fun _ _ _ _ _ _ workspace =>
    ok (.Ok ⟨0#usize, JosePublicExample.noClaims⟩, workspace, fun w => w))
  (refutes := fun claim => by
    obtain ⟨_, ⟨_, _, _, ⟨_, _, _, _, _, _, _, _, _, _, onWire, _⟩, _⟩, _⟩ :=
      claim JosePublicExample.values JosePublicExample.exVerifier .cofactored
        JosePublicExample.ex_verifies none0 JosePublicExample.exTyp JosePublicExample.exKey
        JosePublicExample.exRecipient JosePublicExample.exWorkspace
        ⟨0#usize, JosePublicExample.noClaims⟩ JosePublicExample.exWorkspace (fun w => w) rfl
        .acceptViolations
    have len := congrArg List.length onWire
    simp [none0] at len)
  (pin := 1215306213951627069)

#rfc_acceptance JosePublicRfc.decode_jwk_rfc
  (witness := by
    obtain ⟨key, run⟩ := JosePublicExample.jwk_accepted.1
    exact ⟨JosePublicExample.values, JosePublicExample.jwkSlice, JosePublicExample.limitsJ, key, run,
      trivial⟩)
  (mutant jwk.decode_jwk := fun _ _ _ => ok (.Ok ⟨⟨Array.repeat 32#usize 0#u8⟩, none⟩))
  (refutes := fun claim => by
    obtain ⟨members, object, _⟩ := claim JosePublicExample.values none0 JosePublicExample.limitsJ
      ⟨⟨Array.repeat 32#usize 0#u8⟩, none⟩ rfl
    exact JosePublicExample.no_empty_object members (by simpa [none0] using object))
  (pin := 8622676637626418294)

#rfc_acceptance JosePublicRfc.decode_public_jwk_rfc
  (witness := by
    obtain ⟨key, run⟩ := JosePublicExample.jwk_accepted.2
    exact ⟨JosePublicExample.values, JosePublicExample.jwkSlice, JosePublicExample.limitsJ, key, run,
      trivial⟩)
  (mutant jwk.decode_public_jwk := fun _ _ _ => ok (.Ok ⟨Array.repeat 32#usize 0#u8⟩))
  (refutes := fun claim => by
    obtain ⟨members, object, _⟩ := claim JosePublicExample.values none0 JosePublicExample.limitsJ
      ⟨Array.repeat 32#usize 0#u8⟩ rfl
    exact JosePublicExample.no_empty_object members (by simpa [none0] using object))
  (pin := 16460709506955000059)

/-- A JSON object view whose only member is `typ`, with the text value `X`. -/
def typXJson : json.JsonObject Unit where
  member _ _ key := ok (if key.val = JoseProtoSpec.utf8 "typ" then some 0#usize else none)
  kind _ _ := ok .Other
  span _ _ := ok ⟨0#usize, 0#usize⟩
  strings _ _ := ok false
  string_eq _ _ _ query := ok (decide (JoseProtoSpec.utf8 "X" = query.val))
  has_string _ _ _ _ := ok false
  copy_text _ _ _ output := ok (.Err .Json, output)
  element _ _ _ := ok none
  number_order _ _ _ _ := ok (.Err .Json)

/-- The example header is accepted with the type `JWT`: a witness that the
hypotheses of `check_header_typ_rfc` can hold. -/
theorem hdrTyp_accepted : jwt.check_header hdrJson () none0 typJwt = ok (.Ok ()) := by
  have alg : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "alg") JoseVerifyExample.members =
      some (.text (JoseProtoSpec.utf8 "Ed25519")) := by decide
  have crit : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "crit") JoseVerifyExample.members = none := by
    decide
  have noCty : JoseProtoSpec.lookup (JoseProtoSpec.utf8 "cty") JoseVerifyExample.members = none := by
    decide
  refine (JoseFieldsRfc.check_header_rfc hdrJson () none0 typJwt JoseVerifyExample.members hdrValue
    hdr_unique (fun fieldName => ⟨_, rfl, hdr_found _⟩) (fun _ _ => rfl)).mpr
    ⟨⟨hdr_unique, ⟨_, alg, rfl⟩, by simp [JoseProtoSpec.CriticalRecipient, crit]⟩, fun critical => ?_,
      Or.inl (by decide), by decide, by decide, crit, by decide,
      by simp [JoseProtoSpec.DirectJwtContent, noCty], noCty⟩
  cases critical <;> simp [JoseProtoSpec.CriticalChoice.Holds, JoseProtoSpec.CriticalProducer, crit]

#rfc_acceptance JoseFieldsRfc.check_header_typ_rfc
  (witness := ⟨Unit, hdrJson, (), none0, typJwt, JoseVerifyExample.members, hdrValue, hdr_unique,
    fun _ => ⟨_, rfl, hdr_found _⟩, fun _ _ => rfl, rfl, hdrTyp_accepted, trivial⟩)
  (mutant jwt.check_header := fun _ _ _ _ => ok (.Ok ()))
  (refutes := fun claim => by
    have h := claim typXJson () none0 typJwt
      [(JoseProtoSpec.utf8 "typ", .text (JoseProtoSpec.utf8 "X"))]
      (fun _ => .text (JoseProtoSpec.utf8 "X"))
      (by simp [JoseProtoSpec.NamesUnique])
      (fun fieldName => by
        by_cases h : fieldName.val = JoseProtoSpec.utf8 "typ"
        · exact ⟨some 0#usize, by simp [typXJson, h], by simp [h, JoseProtoSpec.lookup]⟩
        · have h' := Ne.symm h
          exact ⟨none, by simp [typXJson, h], by simp [h', JoseProtoSpec.lookup]⟩)
      (fun _ _ => by simp [typXJson])
      rfl rfl
    unfold JoseProtoSpec.TypRecommendation at h
    revert h
    decide)
  (pin := 1267933605137775784)

#rfc_coverage (spec := Jose.Spec.ProtoSpec, Jose.Spec.Rfc)
  JoseProtoSpec.decode64 => JosePublicRfc.verify_jws_rfc
  JoseProtoSpec.JoseObject => JosePublicRfc.decode_jwk_rfc
  JoseProtoSpec.ed25519FullyValidate => JosePublicRfc.verify_jws_rfc
  JoseProtoSpec.RfcEd25519CompactValidation => JosePublicRfc.verify_jws_rfc
  JoseProtoSpec.RfcEd25519SignedJwtValidation => JosePublicRfc.verify_jwt_rfc
  JoseProtoSpec.RfcJwkValidation => JosePublicRfc.decode_jwk_rfc
  JoseProtoSpec.CompactCreation => JoseCodecRfc.encode_jws_creation_rfc
  JoseProtoSpec.ed25519Validate => not covered
  JoseProtoSpec.RfcCompactValidation => not covered
  JoseProtoSpec.RfcSignedJwtValidation => not covered
  JoseProtoSpec.dot => JoseCodecRfc.split_rfc
  JoseProtoSpec.compact => JoseCodecRfc.encode_jws_rfc
  JoseProtoSpec.signingInput => JoseCodecRfc.decode_jws_rfc
  JoseProtoSpec.CompactValidation => JoseVerifyRfc.verify_compact_rfc
  JoseProtoSpec.CompactHeader => JoseFieldsRfc.check_header_rfc
  JoseProtoSpec.SignedJwtValidation => JoseJwtRfc.verify_compact_jwt_rfc
  JoseProtoSpec.DirectSignedJwtValidation => JoseJwtRfc.verify_compact_jwt_rfc
  JoseProtoSpec.ClaimsGrammar => JoseFieldsRfc.parse_claims_rfc
  JoseProtoSpec.ClaimsValid => JoseClaimsRfc.validate_claims_rfc
  JoseProtoSpec.JwkValidation => JoseJwkRfc.key_members_rfc
  JoseProtoSpec.thumbprintInput => JoseFieldsRfc.thumbprint_input_rfc
  JoseProtoSpec.VerifyContract => not covered
  JoseProtoSpec.CriticalRecipient => JoseFieldsRfc.check_header_rfc
  JoseProtoSpec.CriticalProducer => JoseFieldsRfc.check_header_rfc
  JoseProtoSpec.CriticalChoice.Holds => JoseFieldsRfc.check_header_rfc
  JoseProtoSpec.JwtEncodedPayload => JoseFieldsRfc.check_header_rfc
  JoseProtoSpec.OptionalClaim => JoseFieldsRfc.parse_claims_rfc
  JoseProtoSpec.Ed25519Okp => JoseJwkRfc.key_members_rfc
  JoseProtoSpec.UseKeyOpsConsistent => JoseJwkRfc.key_members_rfc
  JoseProtoSpec.NamesUnique => JosePublicRfc.decode_jwk_rfc
  JoseProtoSpec.KeyUseProducer => not covered
  JoseProtoSpec.TypRecommendation => JoseFieldsRfc.check_header_typ_rfc
  JoseProtoSpec.JwkSetValidation => not covered
  JoseProtoSpec.JwkSetEd25519Key => not covered
  JoseProtoSpec.ClaimsValidWithLeeway => JoseClaimsRfc.validate_claims_leeway_rfc
  JoseProtoSpec.DateValidWithLeeway => JoseClaimsRfc.validate_claims_leeway_rfc
  JoseProtoSpec.DirectJwtContent => JoseFieldsRfc.check_header_rfc
  JoseProtoSpec.jwtMediaType => not covered
  JoseProtoSpec.Uri3986 => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.StringOrURI => JoseUriRfc.string_or_uri_rfc
  JoseProtoSpec.Rfc3986.Uri => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.Scheme => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.HierPart => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.Authority => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.Userinfo => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.Host => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.IPLiteral => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.IPv6address => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.Groups => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.Leading => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.Ls32 => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.H16 => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.IPv4address => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.DecOctet => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.IPvFuture => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.RegName => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.PathAbempty => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.PathAbsolute => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.PathRootless => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.Segment => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.SegmentNz => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.Query => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.pcharPlain => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.unreserved => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.subDelim => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.alpha => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.digit => JoseUriRfc.is_uri_rfc
  JoseProtoSpec.Rfc3986.hexdig => JoseUriRfc.is_uri_rfc

end JoseAcceptance
