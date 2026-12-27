module

public import JsonProofs.Top.Base64Rfc
public import JsonProofs.Lemmas.Base64Refines
public import FictionetProtoJose.Groups.indexed_JsonBase64
public import Jose.Witnesses.Fixtures
import all JsonProtoSpec.Base64
public import FictionetProtoJose.Groups.indexed_JsonBase64_Insts_Fictionet_proto_joseCompactBase64Url_decode
import all FictionetProtoJose.Groups.indexed_JsonBase64
import all FictionetProtoJose.Groups.indexed_JsonBase64_Insts_Fictionet_proto_joseCompactBase64Url_decode

/-!
# The shipped base64url codec is RFC 7515 §2 base64url

`JsonBase64`, the codec `verify_jws`, `verify_jwt`, `decode_jwk` and
`decode_public_jwk` use, calls the JSON crate's `base64::encode` and
`base64::decode`, which `crates/protocols/json` proves against RFC 4648
(`JsonBase64Rfc.encode_rfc`, `JsonBase64Rfc.decode_rfc`). These theorems
give the JOSE theorems' base64url hypotheses for it:

* `encodes`: `encode` writes `JoseProtoSpec.base64url` of its input when
  the output has room, and leaves the rest of the output alone.
* `decodes`: `decode` reads `JoseProtoSpec.base64url raw` back to `raw`
  when the output has room.
* `progress`: `decode` always returns.
* `decodes_only`: an accepted segment is `JoseProtoSpec.base64url` of the
  octets written, which fit the output; the rest of the output is kept.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JsonProtoSpec.Base64

namespace JoseBase64Instance

/-- The shipped codec. -/
abbrev codec : compact.Base64Url indexed.JsonBase64 :=
  indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url

private theorem returned {α : Type} {call : Result α} {p : α → Prop}
    (spec : WP.spec call p) : ∃ value, call = ok value ∧ p value := by
  cases call <;> simp_all

private theorem map_val_inj : ∀ {a b : List U8}, a.map UScalar.val = b.map UScalar.val → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [UScalar.eq_of_val_eq h.1, map_val_inj h.2]

private theorem map_byte_val {l : List Nat} (small : ∀ n ∈ l, n < 256) :
    (l.map byte).map UScalar.val = l := by
  induction l with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨?_, ih (fun n member => small n (List.mem_cons_of_mem _ member))⟩
    rw [byte_val]
    exact Nat.mod_eq_of_lt (small head (by simp))

private theorem map_val_byte (l : List U8) : (l.map UScalar.val).map byte = l := by
  induction l with
  | nil => rfl
  | cons head tail ih => simp only [List.map_cons, byte_val_self, ih]

/-- The shipped `decode` returns what the JSON crate's decoder returns, with
its error mapped to the JOSE error. -/
theorem decode_run {text output result : Slice U8}
    {status : core.result.Result Usize fictionet_proto_json.base64.Error}
    (run : fictionet_proto_json.base64.decode text output = ok (status, result)) :
    codec.decode text output = ok ((match status with
      | .Ok written => .Ok written
      | .Err .OutputTooSmall => .Err .Capacity
      | .Err _ => .Err .Base64), result) := by
  cases status with
  | Ok written => simp [indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url.decode, run]
  | Err e => cases e <;> simp [indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url.decode, run]

/-- RFC 7515 §2, RFC 4648 §5: the shipped `encode` writes the base64url of
its input at the start of an output with room, and keeps the rest. -/
theorem encodes (raw output : Slice U8)
    (room : (JoseProtoSpec.base64url raw.val).length ≤ output.length) :
    ∃ n output', codec.encode raw output = ok (.Ok n, output') ∧
      n.val = (JoseProtoSpec.base64url raw.val).length ∧
      output'.val = JoseProtoSpec.base64url raw.val ++ output.val.drop n.val := by
  obtain ⟨status, result, run, checked⟩ := JsonBase64Rfc.encode_rfc raw output
  have size : (JoseProtoSpec.base64url raw.val).length = (encode (raw.val.map UScalar.val)).length := by
    simp [JoseProtoSpec.base64url]
  cases status with
  | Err _ =>
    have := checked.1
    simp only [Slice.length] at room
    omega
  | Ok written =>
    obtain ⟨count, front, back⟩ := checked
    exists written, result
    refine ⟨?_, by rw [size, count], ?_⟩
    · simp [indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url.encode, run]
    · have small : ∀ n ∈ encode (raw.val.map UScalar.val), n < 256 := by
        intro n member
        rw [← front] at member
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take member)
        exact val_lt b
      apply map_val_inj
      rw [← List.take_append_drop written.val (result.val.map UScalar.val), front, back,
        List.map_append, List.map_drop]
      simp only [JoseProtoSpec.base64url, map_byte_val small]

/-- RFC 7515 §2, RFC 4648 §5: the shipped `decode` reads the base64url of
`raw` back into an output with room for it, and keeps the rest. -/
theorem decodes (text : Slice U8) (raw : Bytes) (output : Slice U8)
    (spelled : text.val = JoseProtoSpec.base64url raw) (room : raw.length ≤ output.val.length) :
    ∃ n final, codec.decode text output = ok (.Ok n, final) ∧
      n.val = raw.length ∧ final.val = raw ++ output.val.drop n.val := by
  obtain ⟨octets, decoded, rawIs⟩ := JoseProtoSpec.Satisfiable.decode64_base64url raw
  rw [← spelled] at decoded
  obtain ⟨status, result, run, checked⟩ := JsonBase64Rfc.decode_rfc text output
  rw [decoded] at checked
  have small := (decode_sound (text := text.val.map UScalar.val) decoded).1
  cases status with
  | Err _ =>
    have := checked.2.1
    rw [rawIs, List.length_map] at room
    omega
  | Ok written =>
    obtain ⟨count, front, back⟩ := checked
    have count' : written.val = raw.length := by rw [count, rawIs, List.length_map]
    exists written, result
    refine ⟨?_, count', ?_⟩
    · rw [decode_run run]
    · apply map_val_inj
      rw [← List.take_append_drop written.val (result.val.map UScalar.val), front, back,
        List.map_append, List.map_drop, rawIs, map_byte_val small]

/-- The shipped `decode` always returns. -/
theorem progress (text output : Slice U8) :
    ∃ outcome final, codec.decode text output = ok (outcome, final) := by
  obtain ⟨status, result, run, _⟩ := JsonBase64Rfc.decode_rfc text output
  exact ⟨_, _, decode_run run⟩

/-- RFC 7515 §2, RFC 4648 §§3.5 and 5: a segment the shipped `decode`
accepts is the base64url of the octets it wrote, which fit the output; the
rest of the output is kept. -/
theorem decodes_only (text output final : Slice U8) (n : Usize)
    (accepted : codec.decode text output = ok (.Ok n, final)) :
    ∃ raw, text.val = JoseProtoSpec.base64url raw ∧ n.val = raw.length ∧
      raw.length ≤ output.val.length ∧ final.val = raw ++ output.val.drop n.val := by
  obtain ⟨status, result, run, checked⟩ := JsonBase64Rfc.decode_rfc text output
  rw [decode_run run] at accepted
  cases status with
  | Err e => cases e <;> simp at accepted
  | Ok written =>
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at accepted
  obtain ⟨hn, rfl⟩ := accepted
  subst hn
  cases hd : decodeWith .reject (text.val.map UScalar.val) with
  | none => rw [hd] at checked; exact checked.elim
  | some octets =>
    rw [hd] at checked
    obtain ⟨count, front, back⟩ := checked
    have sound := decode_sound (text := text.val.map UScalar.val) hd
    have size := decode_length (text := text.val.map UScalar.val) hd
    simp only [List.length_map] at size
    have fits : octets.length ≤ output.val.length := by
      by_contra small
      have framed : text.length % 4 ≠ 1 := by
        intro one
        obtain ⟨_, again, same⟩ := returned (decode_invalid_length text output one)
        rw [run] at again
        cases same
        cases ok_injective again
      obtain ⟨_, again, same⟩ := returned
        (decode_output_too_small text output framed (by
          simp only [Slice.length]; omega))
      rw [run] at again
      cases same
      cases ok_injective again
    exists octets.map byte
    refine ⟨?_, by rw [count, List.length_map], by rw [List.length_map]; exact fits, ?_⟩
    · simp only [JoseProtoSpec.base64url, map_byte_val sound.1, sound.2, map_val_byte]
    · apply map_val_inj
      rw [← List.take_append_drop written.val (result.val.map UScalar.val), front, back,
        List.map_append, List.map_drop, map_byte_val sound.1]

end JoseBase64Instance
