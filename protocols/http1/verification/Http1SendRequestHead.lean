import Http1RfcSendHead
import Http1RfcStart
import Http1RfcEncode
import Http1SendHeadBytes

/-! # The request head the encoder sends (RFC 9112 2.1, 3, 5)

A request head written with `request_line`, then field lines with `field`,
then `head`: the octets `head` gives to send are the request-line, CRLF, each
field line as a sender writes it (`fieldLineOf`, then CRLF), and the empty
line. The request-line is the spec's rendering of a request-line the reader
`start::request_line` accepts (RFC 9112 3).

* `request_line_encode`: a request-line `request_line` takes is written as the
  spec's `RequestLine.render`, then CRLF, and that request-line is valid.
* `request_head_bytes`: the whole request head. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec

set_option autoImplicit false

namespace Http1Rfc.SendRequestHead

open Http1Rfc.SendHead (Written request_line_ok_inv)
open Http1Rfc.SendHeadBytes (fieldOf fields_bytes fields_lines head_ok_bytes specBytes_append)
open Http1Rfc.SendBody (bind_ok_iff write_take)
open Http1Bridge.Encoder (versionOf write_spec sendable_spec version_octets_spec to_slice_val
  sendable_valid)

variable {K : Type} {LINES : Usize}

/-- A digit of a version is written as one octet. -/
theorem digit_inj : ∀ x < 10, ∀ y < 10,
    (0x30 + x).toUInt8 = (0x30 + y).toUInt8 → x = y := by
  decide

/-- The rendering of a version is HTTP-name, `/`, a digit, `.` and a digit. -/
theorem version_render_length (w : Http1Spec.Version) : w.render.length = 8 := by
  have h5 : (str "HTTP/").length = 5 := by decide
  simp [Version.render, h5]

/-- Two valid versions that render alike are the same version (RFC 9112 2.3). -/
theorem version_render_inj {a b : Http1Spec.Version} (ha : a.Valid) (hb : b.Valid)
    (h : a.render = b.render) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have ha1' : a1 ≤ 9 := ha1
  have ha2' : a2 ≤ 9 := ha2
  have hb1' : b1 ≤ 9 := hb1
  have hb2' : b2 ≤ 9 := hb2
  simp only [Version.render] at h
  have h2 := List.append_cancel_left h
  simp only [List.cons.injEq, true_and, and_true] at h2
  obtain ⟨hx, hy⟩ := h2
  have e1 := digit_inj a1 (by omega) b1 (by omega) hx
  have e2 := digit_inj a2 (by omega) b2 (by omega) hy
  subst e1
  subst e2
  rfl

/-- RFC 9112 2.1, 3: when `Encoder::request_line` takes a request-line (from
between messages, for HTTP/1.1 or HTTP/1.0), the octets it wrote are the
spec's rendering of a valid request-line, then CRLF. The method is the
method given, and the version is the one given. -/
theorem request_line_encode (inst : http1.send.Knowledge K) (e : http1.encoder.Encoder K LINES)
    (out method target : Slice U8) (v : http1.start.Version)
    (e' : http1.encoder.Encoder K LINES) (o : Slice U8)
    (h : http1.encoder.Encoder.request_line inst e out method target v = ok (.Ok (), e', o)) :
    ∃ rl : Http1Spec.RequestLine, rl.Valid ∧
      rl.method = Http1Bridge.sb method ∧ rl.version = ⟨v.major.val, v.minor.val⟩ ∧
      e'.filled.val ≤ o.val.length ∧
      Http1ChunkLine.specBytes (o.val.take e'.filled.val) = rl.render ++ Http1Spec.CRLF := by
  unfold http1.encoder.Encoder.request_line at h
  cases hs : e.state <;> simp [hs, lift, http1.encoder.Encoder.refuse] at h
  all_goals try (simp [sendable_spec] at h; done)
  simp only [sendable_spec, bind_ok] at h
  by_cases hcond : (versionOf v == http11 || versionOf v == http10) = false
  · simp [hcond] at h
  have hv : (versionOf v == http11 || versionOf v == http10) = true :=
    Bool.eq_true_of_not_eq_false hcond
  simp only [hcond, Bool.true_eq_false, ↓reduceIte] at h
  -- the method
  obtain ⟨⟨o1, out1⟩, hw1, h⟩ := bind_ok_iff.mp h
  rcases o1 with _ | w1
  · simp at h
  have t1 : out1.val.take w1.val = method.val := (write_take hw1).1
  simp at h
  -- the space
  obtain ⟨⟨o2, out2⟩, hw2, h⟩ := bind_ok_iff.mp h
  rcases o2 with _ | w2
  · simp at h
  have t2 : out2.val.take w2.val = out1.val.take w1.val ++ [32#u8] := (write_take hw2).1
  simp at h
  -- the target
  obtain ⟨⟨o3, out3⟩, hw3, h⟩ := bind_ok_iff.mp h
  rcases o3 with _ | w3
  · simp at h
  have t3 : out3.val.take w3.val = out2.val.take w2.val ++ target.val :=
    (write_take hw3).1
  simp at h
  -- the space before the version
  obtain ⟨⟨o4, out4⟩, hw4, h⟩ := bind_ok_iff.mp h
  rcases o4 with _ | w4
  · simp at h
  have t4 : out4.val.take w4.val = out3.val.take w3.val ++ [32#u8] := (write_take hw4).1
  simp at h
  -- the version
  obtain ⟨a, ha, hav⟩ := version_octets_spec v
  simp only [ha, bind_ok] at h
  obtain ⟨⟨o5, out5⟩, hw5, h⟩ := bind_ok_iff.mp h
  rcases o5 with _ | w5
  · simp at h
  have t5 : out5.val.take w5.val = out4.val.take w4.val ++ a.val := by
    rw [(write_take hw5).1, to_slice_val]
  have hw5le : w5.val ≤ out5.val.length := (write_take hw5).2
  -- the line, read back
  simp at h
  obtain ⟨s1, hs1, hs1v⟩ := Http1Bridge.part_spec out5 0#usize w5
  simp only [hs1, bind_ok] at h
  obtain ⟨r, hr, hrv, hrm⟩ := Http1Rfc.request_line_rfc s1 true
  simp only [hr, bind_ok] at h
  split at h
  swap
  · simp at h
  next hc =>
  obtain ⟨hvalid, hmeth, -⟩ := hc
  obtain ⟨rl, hrlv, hrender⟩ := hrv.mp hvalid
  -- the line is the octets written
  have hs1' : s1.val = out5.val.take w5.val := by
    rw [hs1v]
    simp [Http1Bridge.range, hw5le]
  have L5 : s1.val = method.val ++ [32#u8] ++ target.val ++ [32#u8] ++ a.val := by
    rw [hs1', t5, t4, t3, t2, t1]
  have hsp32 : specBytes [32#u8] = [bSP] := by decide
  have hspec : specBytes s1.val =
      (specBytes method.val ++ [bSP] ++ specBytes target.val ++ [bSP]) ++
        (versionOf v).render := by
    rw [L5]
    simp only [specBytes_append, hav, hsp32]
  have hrs : rl.render = specBytes s1.val := hrender
  have hrl2 : rl.method ++ [bSP] ++ rl.target.render ++ [bSP] ++ rl.version.render =
      (specBytes method.val ++ [bSP] ++ specBytes target.val ++ [bSP]) ++
        (versionOf v).render :=
    hrs.trans hspec
  have hlenV : rl.version.render.length = (versionOf v).render.length := by
    rw [version_render_length, version_render_length]
  obtain ⟨hpre, hver⟩ := List.append_inj' hrl2 hlenV
  have hrlver : rl.version.Valid := by
    obtain ⟨-, -, h', -⟩ := hrlv
    exact h'
  have hverV : rl.version = versionOf v :=
    version_render_inj hrlver (sendable_valid v hv) hver
  -- the method is the one given
  have hmethlen : rl.method.length = (specBytes method.val).length := by
    rw [← (hrm rl hrlv hrender).1]
    have hml : (Slice.len method).val = method.val.length := by simp [Slice.len]
    rw [hmeth, hml]
    simp [specBytes]
  simp only [List.append_assoc] at hpre
  obtain ⟨hmeth', -⟩ := List.append_inj hpre hmethlen
  -- the CRLF
  obtain ⟨⟨o6, out6⟩, hw6, h⟩ := bind_ok_iff.mp h
  rcases o6 with _ | w6
  · simp at h
  have ht6 : out6.val.take w6.val = out5.val.take w5.val ++ [13#u8, 10#u8] :=
    (write_take hw6).1
  have hw6le : w6.val ≤ out6.val.length := (write_take hw6).2
  simp at h
  obtain ⟨b2, -, h⟩ := bind_ok_iff.mp h
  simp at h
  obtain ⟨he', ho'⟩ := h
  refine ⟨rl, hrlv, hmeth', hverV, ?_, ?_⟩
  · rw [← he', ← ho']
    exact hw6le
  · rw [← he', ← ho']
    show specBytes (out6.val.take w6.val) = rl.render ++ CRLF
    rw [ht6, ← hs1', specBytes_append, ← hrs]
    rfl

/-- RFC 9112 4, 2.1, 3, 5: a request head the encoder takes (`request_line`,
then field lines, then `head`): the octets `head` gives to send are the
request-line the encoder wrote, CRLF, each field line as a sender writes it with
CRLF, and the empty line; the request-line is valid, and the field lines are
field-lines of the fields as written. -/
theorem request_head_bytes (inst : http1.send.Knowledge K)
    (e0 e1 : http1.encoder.Encoder K LINES) (r0 o1 : Slice U8)
    (method target : Slice U8) (v : http1.start.Version)
    (hstart : http1.encoder.Encoder.request_line inst e0 r0 method target v = ok (.Ok (), e1, o1))
    (fields : List (http1.encoder.Encoder K LINES × Slice U8 × Slice U8 × Slice U8))
    (hfields : ∀ x ∈ ((e1, o1) :: fields.map (fun f => (f.1, f.2.1))).zip fields,
      http1.encoder.Encoder.field inst x.1.1 x.1.2 x.2.2.2.1 x.2.2.2.2 =
        ok (.Ok (), x.2.1, x.2.2.1))
    (ctx : http1.send.SendContext) (kind : http1.head.BodyKind) (w : Usize)
    (eb : http1.encoder.Encoder K LINES) (ob : Slice U8)
    (hhead : http1.encoder.Encoder.head inst
      (((e1, o1) :: fields.map (fun f => (f.1, f.2.1))).getLast (List.cons_ne_nil _ _)).1
      (((e1, o1) :: fields.map (fun f => (f.1, f.2.1))).getLast (List.cons_ne_nil _ _)).2
      ctx kind = ok (.Ok w, eb, ob)) :
    ∃ rl : Http1Spec.RequestLine, rl.Valid ∧
      rl.method = Http1Bridge.sb method ∧ rl.version = ⟨v.major.val, v.minor.val⟩ ∧
      w.val ≤ ob.val.length ∧
      SendFields FieldLine (Ref.fieldLinesOf (fields.map fieldOf)) (fields.map fieldOf) ∧
      specBytes (ob.val.take w.val) =
        rl.render ++ CRLF ++ joinLines (Ref.fieldLinesOf (fields.map fieldOf)) ++ CRLF := by
  obtain ⟨rl, hrlv, hm, hver, hle1, hb1⟩ := request_line_encode inst e0 r0 method target v e1 o1
    hstart
  have hw1 : Written e1 o1 [] := by
    obtain ⟨h1, h2, h3, -⟩ := request_line_ok_inv inst hstart
    exact ⟨h1, h2, by simp, h3, by simp, by simp, by simp, fun k hk => absurd hk (by simp)⟩
  have hfb := fields_bytes inst fields e1 o1 [] _ hw1 hb1 hfields
  obtain ⟨ht, hle⟩ := head_ok_bytes inst hhead
  refine ⟨rl, hrlv, hm, hver, hle, ?_, ?_⟩
  · exact fields_lines inst fields e1 o1 [] hw1 hfields
  · rw [ht, specBytes_append, hfb]
    rfl

#print axioms request_line_encode
#print axioms request_head_bytes

end Http1Rfc.SendRequestHead
