import Http1RfcEncode
import Http1RfcStartWitness

/-! # Witnesses and mutants for the encoder theorems

A fresh encoder (`Encoder::new` with `Known`) writes `HTTP/1.1 200 OK` and
then the field `a: b`; with each of `status_line` and `field` broken to claim
it wrote and write nothing, the theorems of `Http1RfcEncode` are false.
Nothing else imports this module. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec

set_option autoImplicit false

namespace Http1Rfc.Witness

open Http1ChunkLine (specBytes)

abbrev KnownInst : http1.send.Knowledge http1.send.Known :=
  http1.send.Known.Insts.Fictionet_proto_http1Http1SendKnowledge

/-- 64 zero octets of room. -/
def room64 : Slice U8 := slice (List.replicate 64 0#u8) (by simp; scalar_tac)

/-- `OK` -/
def reasonOK : Slice U8 := slice [79#u8, 75#u8] (by simp; scalar_tac)

/-- `b` -/
def valueB : Slice U8 := slice [98#u8] (by simp; scalar_tac)

def v11 : http1.start.Version := ⟨1#u8, 1#u8⟩

/-- The limits of the witnesses' encoders: 64 octets of trailer section and
of field line. -/
def limits64 : http1.head.Limits := ⟨64#usize, 64#usize, 16#usize, 64#usize, 64#usize, 90#usize⟩

theorem fresh_encoder :
    ∃ e : http1.encoder.Encoder http1.send.Known 4#usize,
      http1.encoder.Encoder.new 4#usize KnownInst () limits64 = ok e ∧ e.state = .Idle :=
  let ⟨e, he, _, _, hs, _⟩ := Http1Bridge.Encoder.new_spec (LINES := 4#usize) KnownInst () limits64
  ⟨e, he, hs⟩

/-- A fresh encoder takes `HTTP/1.1 200 OK` in 64 octets of room, and is then
in a head with nothing listed. -/
theorem writes_status :
    ∃ e : http1.encoder.Encoder http1.send.Known 4#usize, e.state = .Idle ∧
    ∃ e' o, http1.encoder.Encoder.status_line KnownInst e room64 v11 200#u16 reasonOK =
        ok (.Ok (), e', o) ∧ e'.state = .Head ∧ e'.count.val = 0 ∧ e'.filled.val = 17 ∧
        o.val.length = 64 ∧ e'.limits = limits64 := by
  obtain ⟨e, -, -, hlim, hst, -⟩ :=
    Http1Bridge.Encoder.new_spec (LINES := 4#usize) KnownInst () limits64
  have hv : (Http1Bridge.Encoder.versionOf v11 == http11 ||
      Http1Bridge.Encoder.versionOf v11 == http10) = true := by decide
  obtain ⟨L, r, e1, o1, hr, hL, -, -, -, hok⟩ :=
    Http1Bridge.Encoder.status_line_spec KnownInst e hst room64 v11 200#u16 reasonOK hv
      (by decide)
  have hLl : L.length = 15 := by
    have := congrArg List.length hL
    rw [Http1ChunkLine.specBytes_length] at this
    rw [this, reasonOK, slice_val]; decide
  have hroom : room64.val.length = 64 := by rw [room64, slice_val]; simp
  have hp : Ref.parseStatusLine (specBytes L) =
      some (StatusLine.mk (Http1Bridge.Encoder.versionOf v11) (200#u16 : U16).val
        (specBytes reasonOK.val)) := by
    rw [hL, Http1Bridge.Encoder.parse_render _ (Http1Bridge.Encoder.sendable_valid v11 hv)
      (by decide)]
    rw [reasonOK, slice_val]
    decide
  obtain ⟨w, hr1, hw, ho, he⟩ := hok (by omega) hp
  refine ⟨e, hst, e1, o1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr, hr1]
  · rw [he]
  · rw [he]; rfl
  · rw [he]; simp only; omega
  · rw [ho, Http1Bridge.Encoder.overwrite_length, hroom]
  · rw [he]; exact hlim

/-- After `HTTP/1.1 200 OK`, the encoder takes the field `a: b`. -/
theorem writes_field :
    ∃ e : http1.encoder.Encoder http1.send.Known 4#usize, e.state = .Head ∧
    ∃ out e' o, http1.encoder.Encoder.field KnownInst e out hostA valueB = ok (.Ok (), e', o) := by
  obtain ⟨-, -, e, o, -, hst, hc, hf, hl, hlim⟩ := writes_status
  obtain ⟨L, r, e1, o1, hr, hLdef, -, -, -, -, -, -, -, hok⟩ :=
    Http1Bridge.Encoder.field_spec KnownInst e false (Or.inl ⟨hst, rfl⟩) o hostA valueB
  have hfo : Http1Bridge.Encoder.fieldOk false ⟨Http1Bridge.sb hostA, Http1Bridge.sb valueB⟩ = true := by
    simp only [Http1Bridge.sb, hostA, valueB, slice_val]; decide
  have hLl : L.length = 4 := by rw [hLdef, hostA, valueB, slice_val, slice_val]; rfl
  obtain ⟨-, -, -, -, -, hr1, -⟩ := hok hfo (by rw [hc]; decide) (by omega) (by omega)
    (fun h => by cases h) (fun _ => by rw [hLl, hlim]; decide)
  exact ⟨e, hst, o, e1, o1, by rw [hr, hr1]⟩

/-- `status_line_encode` with a `status_line` that claims it wrote and wrote
nothing (no octets filled): the empty octets would be a status-line and
CRLF. -/
theorem status_line_encode_refuted
    (claim : ∀ {K : Type} {LINES : Usize} (inst : http1.send.Knowledge K)
      (e : http1.encoder.Encoder K LINES), e.state = .Idle →
      ∀ (out : Slice U8) (v : http1.start.Version) (status : U16) (reason : Slice U8),
      v.major.val = 1 ∧ (v.minor.val = 1 ∨ v.minor.val = 0) →
      100 ≤ status.val ∧ status.val ≤ 599 →
      ∀ (e' : http1.encoder.Encoder K LINES) (o : Slice U8),
      (fun {K : Type} {LINES : Usize} (_ : http1.send.Knowledge K)
          (e : http1.encoder.Encoder K LINES) (out : Slice U8) (_ : http1.start.Version) (_ : U16)
          (_ : Slice U8) =>
        (ok (.Ok (), { e with filled := 0#usize }, out) :
          Result (core.result.Result Unit http1.encoder.Refused × http1.encoder.Encoder K LINES ×
            Slice U8))) inst e out v status reason = ok (.Ok (), e', o) →
      let sl : StatusLine := ⟨⟨v.major.val, v.minor.val⟩, status.val,
        reason.val.map (fun b : U8 => UInt8.ofNat b.val)⟩
      sl.Valid ∧ e'.filled.val ≤ o.val.length ∧
        (o.val.take e'.filled.val).map (fun b : U8 => UInt8.ofNat b.val) = sl.render ++ CRLF) :
    False := by
  obtain ⟨e, -, hst⟩ := fresh_encoder
  obtain ⟨-, -, he⟩ := claim KnownInst e hst room64 v11 200#u16 reasonOK
    ⟨rfl, Or.inl rfl⟩ (by decide) _ _ rfl
  have := congrArg List.length he
  simp [CRLF] at this

/-- `field_encode` with a `field` that claims it wrote and wrote nothing: the
empty octets would be a field line and CRLF. -/
theorem field_encode_refuted
    (claim : ∀ {K : Type} {LINES : Usize} (inst : http1.send.Knowledge K)
      (e : http1.encoder.Encoder K LINES), e.state = .Head ∨ e.state = .Trailers →
      ∀ (out nm vl : Slice U8) (e' : http1.encoder.Encoder K LINES) (o : Slice U8),
      (fun {K : Type} {LINES : Usize} (_ : http1.send.Knowledge K)
          (e : http1.encoder.Encoder K LINES) (out _ _ : Slice U8) =>
        (ok (.Ok (), e, out) :
          Result (core.result.Result Unit http1.encoder.Refused × http1.encoder.Encoder K LINES ×
            Slice U8))) inst e out nm vl = ok (.Ok (), e', o) →
      let f : Field := ⟨nm.val.map (fun b : U8 => UInt8.ofNat b.val),
        vl.val.map (fun b : U8 => UInt8.ofNat b.val)⟩
      e.filled.val ≤ e'.filled.val ∧ e'.filled.val ≤ o.val.length ∧
      o.val.take e.filled.val = out.val.take e.filled.val ∧
      ∃ line, ((o.val.take e'.filled.val).drop e.filled.val).map
          (fun b : U8 => UInt8.ofNat b.val) = line ++ CRLF ∧
        FieldLineSpare line f ∧ FieldLine line f) : False := by
  obtain ⟨e, hst, -⟩ := writes_field
  obtain ⟨-, -, -, line, he, -⟩ := claim KnownInst e (Or.inl hst) room64 hostA valueB _ _ rfl
  have := congrArg List.length he
  simp [CRLF] at this

end Http1Rfc.Witness
