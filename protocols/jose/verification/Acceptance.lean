import RfcAcceptance
import JoseCodecRfc
import JoseFieldsRfc
import JoseJwkRfc
import JoseVerifyRfc
import JoseVerifyExample
import JoseSatisfiable

/-! # JOSE compact JWS: the RFC acceptance test

The top theorems of this package, each checked by `#rfc_acceptance`
against `rfc/jose` (`JoseProtoSpec`), and the coverage of the spec's codec
rules. See `core/verification/README.md`, "The RFC acceptance test".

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
  (pin := 4379982764747831739)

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
  (pin := 11635185167103997072)

#rfc_acceptance JoseCodecRfc.decode_jws_rfc
  (witness := ⟨Unit, model, model_decodes, [], [], sig0.val, wire0s, none0, none0,
    by simp [wire0s, wire0], by simp [sig0], by simp, by simp, trivial⟩)
  (mutant compact.decode_jws := fun _ _ h p => ok (.Err .Compact, h, p))
  (refutes := fun claim => by
    obtain ⟨_, _, _, run, _⟩ := claim model model_decodes [] [] sig0.val wire0s none0 none0
      (by simp [wire0s, wire0]) (by simp [sig0]) (by simp) (by simp)
    simp at run)
  (pin := 1923717173667272755)

/-- A JSON object view with no members. -/
def emptyJson : json.JsonObject Unit where
  member _ _ _ := ok none
  kind _ _ := ok .Other
  span _ _ := ok ⟨0#usize, 0#usize⟩
  strings _ _ := ok false
  string_eq _ _ _ _ := ok false
  copy_string _ _ _ output := ok (.Err .Json, output)
  has_string _ _ _ _ := ok false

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
  (pin := 12602463800063141045)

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
  (pin := 1037454601803835301)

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
  (pin := 1566858485768166156)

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
    (h : emptyJson.copy_string () none0 i output = ok (.Ok n, final)) :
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
  copy_string _ _ i output :=
    match jwkValue i with
    | .text t => put t output
    | _ => ok (.Err .Json, output)
  has_string _ _ _ _ := ok false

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
    (h : jwkJson.copy_string () none0 i output = ok (.Ok n, final)) :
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
  have copy : jwkJson.copy_string () none0 3#usize text0 = ok (.Ok n, out) := by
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
    simp [JoseProtoSpec.JwkValidation, JoseProtoSpec.resolveMembers, JoseProtoSpec.Ed25519Okp,
      JoseProtoSpec.lookup] at h)
  (pin := 3088784600258490036)

#rfc_acceptance JoseJwkRfc.public_key_members_rfc
  (witness := ⟨Unit, Unit, model, jwkJson, (), none0, jwkMembers, jwkValue, jwkHandle, jwk_unique,
    fun _ => rfl, jwk_found, fun _ _ => rfl, jwk_copies, model_decodes_only, key0,
    jwk_public_accepted, trivial⟩)
  (mutant jwk.public_key_members := fun _ _ _ _ => ok (.Ok key0))
  (refutes := fun claim => by
    have h := claim model emptyJson () none0 [] (fun _ => .other) (fun _ => none)
      (by simp [JoseProtoSpec.NamesUnique]) (fun _ => rfl) (fun _ => by simp [JoseProtoSpec.lookup])
      emptyJson_string emptyJson_copies model_decodes_only key0 rfl
    simp [JoseProtoSpec.JwkValidation, JoseProtoSpec.resolveMembers, JoseProtoSpec.Ed25519Okp,
      JoseProtoSpec.lookup] at h)
  (pin := 7795553124465619120)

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
  copy_string _ _ _ output := ok (.Err .Json, output)
  has_string _ _ _ _ := ok false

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
def ws1 : jwt.Workspace := ⟨room, room, ⟨0#usize, 0#usize, 0#usize, 0#usize⟩⟩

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
  refine (JoseFieldsRfc.check_header_rfc hdrJson () bytes typJwt JoseVerifyExample.members hdrValue
    hdr_unique (fun fieldName => ⟨_, rfl, hdr_found _⟩) (fun _ _ => rfl)).mpr
    ⟨⟨hdr_unique, ⟨_, alg, rfl⟩, by simp [JoseProtoSpec.CriticalRecipient, crit]⟩, fun critical => ?_,
      Or.inl (by decide), by decide, by decide, crit, by decide⟩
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
  (pin := 18031472511181569951)

#rfc_coverage (spec := JoseProtoSpec)
  JoseProtoSpec.dot => JoseCodecRfc.split_rfc
  JoseProtoSpec.compact => JoseCodecRfc.encode_jws_rfc
  JoseProtoSpec.signingInput => JoseCodecRfc.decode_jws_rfc
  JoseProtoSpec.CompactValidation => JoseVerifyRfc.verify_compact_rfc
  JoseProtoSpec.CompactHeader => JoseFieldsRfc.check_header_rfc
  JoseProtoSpec.SignedJwtValidation => not covered
  JoseProtoSpec.DirectSignedJwtValidation => not covered
  JoseProtoSpec.ClaimsGrammar => JoseFieldsRfc.parse_claims_rfc
  JoseProtoSpec.ClaimsValid => not covered
  JoseProtoSpec.JwkValidation => JoseJwkRfc.key_members_rfc
  JoseProtoSpec.thumbprintInput => JoseFieldsRfc.thumbprint_input_rfc
  JoseProtoSpec.VerifyContract => not covered

end JoseAcceptance
