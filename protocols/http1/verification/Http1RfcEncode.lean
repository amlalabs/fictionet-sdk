import Http1BridgeEncoderField
import Http1BridgeEncoderState

/-! # The encoder's start-line and field lines, against RFC 9112

The translated `Encoder::status_line` and `Encoder::field` against the
spec's own rules for what a sender generates:

* `status_line_encode`: a status-line the encoder takes is written as the
  spec's `StatusLine.render` of the version, the status code and the reason,
  then CRLF, and that status-line is valid (RFC 9112 4).
* `field_encode`: a field line the encoder takes, in a head or a trailer
  section, is written after the octets already written as `name: value`, then
  CRLF: a `field-line` (RFC 9112 5), in the form a sender SHOULD generate
  (`FieldLineSpare`: one SP after the colon, nothing after the value, RFC
  9110 5.6.3). The octets written before it are left as they were. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec

set_option autoImplicit false

namespace Http1Rfc

open Http1ChunkLine (specBytes)
open Http1Bridge (overwrite)

variable {K : Type} {LINES : Usize}

theorem take_overwrite (l : List U8) (i : Nat) (a : List U8) (h : i + a.length ≤ l.length) :
    (overwrite l i a).take (i + a.length) = l.take i ++ a := by
  have hlen : (l.take i ++ a).length = i + a.length := by simp; omega
  rw [Http1Bridge.Encoder.overwrite_fit l i a h, ← hlen, List.take_left]

/-- RFC 9112 4: when `Encoder::status_line`, called between messages for
HTTP/1.1 or HTTP/1.0 and a status code from 100 to 599, takes the line, the
octets it has written (the first `filled` of the room) are the spec's
rendering of that status-line, then CRLF, and the status-line is valid. -/
theorem status_line_encode (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (hst : e.state = .Idle) (out : Slice U8) (v : http1.start.Version) (status : U16)
    (reason : Slice U8) (hv : v.major.val = 1 ∧ (v.minor.val = 1 ∨ v.minor.val = 0))
    (hs : 100 ≤ status.val ∧ status.val ≤ 599) (e' : http1.encoder.Encoder K LINES)
    (o : Slice U8)
    (h : http1.encoder.Encoder.status_line inst e out v status reason = ok (.Ok (), e', o)) :
    let sl : StatusLine := ⟨⟨v.major.val, v.minor.val⟩, status.val,
      reason.val.map (fun b : U8 => UInt8.ofNat b.val)⟩
    sl.Valid ∧ e'.filled.val ≤ o.val.length ∧
      (o.val.take e'.filled.val).map (fun b : U8 => UInt8.ofNat b.val) = sl.render ++ CRLF := by
  intro sl
  have hv' : (Http1Bridge.Encoder.versionOf v == http11 ||
      Http1Bridge.Encoder.versionOf v == http10) = true := by
    obtain ⟨h1, h2 | h2⟩ := hv <;>
      simp [Http1Bridge.Encoder.versionOf, http11, http10, h1, h2]
  obtain ⟨L, r, e1, o1, hr, hL, hroom, hinv, hroom2, hok⟩ :=
    Http1Bridge.Encoder.status_line_spec inst e hst out v status reason hv' hs
  rw [h] at hr
  simp only [ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  have hsl : StatusLine.mk (Http1Bridge.Encoder.versionOf v) status.val
      (specBytes reason.val) = sl := rfl
  rw [hsl] at hL hroom2 hok
  by_cases hfit : out.val.length < L.length
  · exact absurd (hroom hfit).1 (by simp)
  have hfit' : L.length ≤ out.val.length := by omega
  have hpr := Http1Bridge.Encoder.parse_render sl
    (Http1Bridge.Encoder.sendable_valid v hv') (by show status.val < 1000; omega)
  cases hp : Ref.parseStatusLine (specBytes L) with
  | none => exact absurd (hinv hfit' hp).1 (by simp)
  | some sl' =>
    have hp' : Ref.parseStatusLine (specBytes L) = some sl := by
      rw [hL, hpr] at hp ⊢
      split at hp <;> simp_all
    by_cases hfit2 : out.val.length < L.length + 2
    · exact absurd (hroom2 hfit' hfit2 hp').1 (by simp)
    obtain ⟨w, -, hw, ho, he⟩ := hok (by omega) hp'
    have hvalid : sl.Valid := ((Ref.parseStatusLine_iff _ _).mp hp').1
    refine ⟨hvalid, ?_, ?_⟩
    · rw [he, ho, Http1Bridge.Encoder.overwrite_length]; simp only; omega
    · rw [he]
      simp only
      rw [hw, ho]
      have ht := take_overwrite out.val 0 (L ++ [13#u8, 10#u8]) (by simp; omega)
      simp only [Nat.zero_add, List.length_append, List.length_cons, List.length_nil,
        List.take_zero, List.nil_append] at ht
      rw [ht, List.map_append]
      show specBytes L ++ _ = _
      rw [hL]
      rfl

/-- RFC 9112 5, RFC 9110 5.6.3: when `Encoder::field`, in a head or in a
trailer section, takes a field, the octets it wrote after the ones already
written are `line` then CRLF, `line` is a `field-line` of that name and value
in the form a sender SHOULD write (`name: value`), and the octets before are
as they were. -/
theorem field_encode (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (hst : e.state = .Head ∨ e.state = .Trailers) (out nm vl : Slice U8)
    (e' : http1.encoder.Encoder K LINES) (o : Slice U8)
    (h : http1.encoder.Encoder.field inst e out nm vl = ok (.Ok (), e', o)) :
    let f : Field := ⟨nm.val.map (fun b : U8 => UInt8.ofNat b.val),
      vl.val.map (fun b : U8 => UInt8.ofNat b.val)⟩
    e.filled.val ≤ e'.filled.val ∧ e'.filled.val ≤ o.val.length ∧
    o.val.take e.filled.val = out.val.take e.filled.val ∧
    ∃ line, ((o.val.take e'.filled.val).drop e.filled.val).map
        (fun b : U8 => UInt8.ofNat b.val) = line ++ CRLF ∧
      FieldLineSpare line f ∧ FieldLine line f := by
  intro f
  -- the same conclusion for either section
  suffices H : ∀ trailer : Bool,
      ((e.state = .Head ∧ trailer = false) ∨ (e.state = .Trailers ∧ trailer = true)) →
      e.filled.val ≤ e'.filled.val ∧ e'.filled.val ≤ o.val.length ∧
      o.val.take e.filled.val = out.val.take e.filled.val ∧
      ∃ line, ((o.val.take e'.filled.val).drop e.filled.val).map
          (fun b : U8 => UInt8.ofNat b.val) = line ++ CRLF ∧
        FieldLineSpare line f ∧ FieldLine line f by
    rcases hst with h1 | h1
    · exact H false (Or.inl ⟨h1, rfl⟩)
    · exact H true (Or.inr ⟨h1, rfl⟩)
  intro trailer htr
  obtain ⟨L, r, e1, o1, hr, hLdef, hL, hinv, hfull, hroom, hbig, hlim, hlh, hok⟩ :=
    Http1Bridge.Encoder.field_spec inst e trailer htr out nm vl
  rw [h] at hr
  simp only [ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  cases hfo : Http1Bridge.Encoder.fieldOk trailer ⟨Http1Bridge.sb nm, Http1Bridge.sb vl⟩ with
  | false => exact absurd (hinv hfo).1 (by simp)
  | true =>
    by_cases hc : LINES.val ≤ e.count.val
    · exact absurd (hfull hfo hc).1 (by simp)
    have hc' : e.count.val < LINES.val := by omega
    by_cases hr2 : out.val.length < e.filled.val + L.length + 2
    · exact absurd (hroom hfo hc' hr2).1 (by simp)
    have hsmall : e.filled.val + L.length + 2 ≤ 4294967295 := by
      by_contra hb
      exact absurd (hbig hfo hc' (by omega) (by omega)).1 (by simp)
    have hwin : trailer = true → Http1Bridge.Encoder.withinOk e L = true := by
      intro ht
      cases hwo : Http1Bridge.Encoder.withinOk e L
      · exact absurd (hlim hfo hc' (by omega) hsmall ht hwo).1 (by simp)
      · rfl
    obtain ⟨we, w, rows, hwe, hw, -, ho, -, he⟩ := hok hfo hc' (by omega) hsmall hwin
      (fun ht => by
        by_contra hb
        exact absurd (hlh hfo hc' (by omega) hsmall ht (by omega)).1 (by simp))
    have hsend : Ref.sendFieldB f = true := by
      unfold Http1Bridge.Encoder.fieldOk at hfo
      simp only [Bool.and_eq_true] at hfo
      exact hfo.1.1
    have hspare : FieldLineSpare (Ref.fieldLineOf f) f := Ref.fieldLineOf_spare hsend
    have hfit : e.filled.val + (L ++ [13#u8, 10#u8]).length ≤ out.val.length := by
      simp; omega
    have hlen := Http1Bridge.Encoder.overwrite_length out.val e.filled.val (L ++ [13#u8, 10#u8])
    rw [he]
    simp only
    rw [hw, hwe, ho]
    refine ⟨by omega, by rw [hlen]; omega, ?_, Ref.fieldLineOf f, ?_, hspare, hspare.fieldLine⟩
    · rw [Http1Bridge.Encoder.overwrite_fit _ _ _ hfit, List.append_assoc,
        List.take_left' (by simp; omega)]
    · have ht := take_overwrite out.val e.filled.val (L ++ [13#u8, 10#u8]) hfit
      have hn : e.filled.val + L.length + 2 = e.filled.val + (L ++ [13#u8, 10#u8]).length := by
        simp; omega
      rw [hn, ht, List.drop_left' (by simp; omega), List.map_append]
      show specBytes L ++ _ = _
      rw [hL]
      rfl

#print axioms status_line_encode
#print axioms field_encode

end Http1Rfc
