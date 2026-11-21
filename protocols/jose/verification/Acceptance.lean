import RfcAcceptance
import JoseCodecRfc
import JoseFieldsRfc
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

#rfc_coverage (spec := JoseProtoSpec)
  JoseProtoSpec.dot => JoseCodecRfc.split_rfc
  JoseProtoSpec.compact => JoseCodecRfc.encode_jws_rfc
  JoseProtoSpec.signingInput => JoseCodecRfc.decode_jws_rfc
  JoseProtoSpec.CompactValidation => not covered
  JoseProtoSpec.CompactHeader => JoseFieldsRfc.check_header_rfc
  JoseProtoSpec.SignedJwtValidation => not covered
  JoseProtoSpec.DirectSignedJwtValidation => not covered
  JoseProtoSpec.ClaimsGrammar => JoseFieldsRfc.parse_claims_rfc
  JoseProtoSpec.ClaimsValid => not covered
  JoseProtoSpec.JwkValidation => not covered
  JoseProtoSpec.thumbprintInput => JoseFieldsRfc.thumbprint_input_rfc
  JoseProtoSpec.VerifyContract => not covered

end JoseAcceptance
