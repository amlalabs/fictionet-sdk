import TlsProofs.Lemmas.Record.Plaintext

open Aeneas Aeneas.Std Result fictionet_proto_tls

namespace TlsRecord

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ## Handshake messages (`take_prefixed`) -/

/-- The 24-bit number in octets 1 to 3. -/
def len24 (s : Slice U8) : Nat := (s.val[1]!.val * 256 + s.val[2]!.val) * 256 + s.val[3]!.val

/-- What `Handshake::read` gives on any slice. -/
def hsOf (s : Slice U8) : core.result.Result (tls.Handshake × Slice U8) tls.Error :=
  if s.length < 4 then .Err tls.CUT
  else if s.length < 4 + len24 s then .Err tls.CUT
  else .Ok ({ kind := s.val[0]!, body := Pz.front (Pz.after s 4) (len24 s) }, Pz.after s (4 + len24 s))

theorem split4 (l : List U8) (h : 4 ≤ l.length) : ∃ a0 a1 a2 a3 tl, l = a0 :: a1 :: a2 :: a3 :: tl := by
  match l, h with
  | a0 :: a1 :: a2 :: a3 :: tl, _ => exact ⟨_, _, _, _, _, rfl⟩

theorem front13 (s : Slice U8) (n : Nat) : Pz.front (Pz.after (Pz.after s 1) 3) n = Pz.front (Pz.after s 4) n := by
  rw [after_after]

theorem after13 (s : Slice U8) (n : Nat) : Pz.after (Pz.after s 1) (3 + n) = Pz.after s (4 + n) := by
  rw [after_after, ← Nat.add_assoc]

theorem after1_length (s : Slice U8) : (Pz.after s 1).length = s.val.length - 1 := by
  simp [Slice.length]

/-- A 24-bit length field after one octet, cut short. -/
theorem prefixed_short (s : Slice U8) (h : s.val.length < 4) :
    fictionet_pz.take_prefixed fictionet_pz.byteorder.U24.Insts.Fictionet_pzLength3 (Pz.after s 1) =
      ok none := by
  rw [Pz.take_prefixed_eq _ _ Pz.u24_counts]
  have : (Pz.after s 1).length < (3#usize).val := by rw [after1_length]; simp; omega
  simp only [this, ↓reduceIte]

/-- A 24-bit length field after one octet, and the octets it counts. -/
theorem prefixed_eq (s : Slice U8) (a0 a1 a2 a3 : U8) (tl : List U8)
    (hs : s.val = a0 :: a1 :: a2 :: a3 :: tl) :
    fictionet_pz.take_prefixed fictionet_pz.byteorder.U24.Insts.Fictionet_pzLength3 (Pz.after s 1) =
      ok (if tl.length < len24 s then none
        else some (Pz.front (Pz.after s 4) (len24 s), Pz.after s (4 + len24 s))) := by
  rw [Pz.take_prefixed_eq _ _ Pz.u24_counts]
  have h3 : (3#usize : Usize).val = 3 := rfl
  have hl : (Pz.after s 1).length = tl.length + 3 := by rw [after1_length, hs]; simp
  have e : ((List.take 3 (Pz.after s 1).val)[0]!.val * 256 + (List.take 3 (Pz.after s 1).val)[1]!.val)
      * 256 + (List.take 3 (Pz.after s 1).val)[2]!.val = len24 s := by
    simp [hs, len24]
  simp only [h3, e, front13, after13, hl]
  have g : ¬ tl.length + 3 < 3 := by omega
  by_cases h : tl.length < len24 s
  · have : tl.length + 3 < 3 + len24 s := by omega
    simp only [g, h, this, ↓reduceIte]
  · have : ¬ tl.length + 3 < 3 + len24 s := by omega
    simp only [g, h, this, ↓reduceIte]

theorem hs_read_eq (s : Slice U8) :
    tls.Handshake.Insts.Fictionet_pzReadAError.read s = ok (hsOf s) := by
  unfold tls.Handshake.Insts.Fictionet_pzReadAError.read
  rw [Pz.split_eq]
  by_cases h1 : s.length < 1
  · have h1' : s.length < (1#usize).val := by simpa using h1
    have h4 : s.length < 4 := by omega
    simp only [h1', ↓reduceDIte]
    simp [hsOf, h4]
  · have h1' : ¬ s.length < (1#usize).val := by simpa using h1
    simp only [h1', ↓reduceDIte, bind_ok]
    by_cases h4 : s.length < 4
    · simp [Pz.drop_after, prefixed_short s h4, hsOf, h4, Pz.arr_index]
    · have hlen : 4 ≤ s.val.length := by simp [Slice.length] at h4; omega
      obtain ⟨a0, a1, a2, a3, tl, hs⟩ := split4 _ hlen
      have hsl : s.length = tl.length + 4 := by simp [Slice.length, hs]
      have hk : s.val[0]! = a0 := by rw [hs]; rfl
      by_cases h5 : tl.length < len24 s
      · have hc : hsOf s = .Err tls.CUT := by
          have : s.length < 4 + len24 s := by omega
          unfold hsOf; simp only [h4, this, ↓reduceIte]
        simp [Pz.drop_after, prefixed_eq s a0 a1 a2 a3 tl hs, Pz.arr_index, hc, h5]
      · have hc : hsOf s = .Ok ({ kind := a0, body := Pz.front (Pz.after s 4) (len24 s) },
            Pz.after s (4 + len24 s)) := by
          have : ¬ s.length < 4 + len24 s := by omega
          unfold hsOf; simp only [h4, this, ↓reduceIte, hk]
        simp [Pz.drop_after, prefixed_eq s a0 a1 a2 a3 tl hs, Pz.arr_index, hc, h5, Pz.headOf_val, hs]

/-- The spec's message for a translated one. -/
def hsSpec (m : tls.Handshake) : Tls.Handshake := { msgType := oct m.kind, body := octs m.body.val }

/-- A message `read` gives is the encoding of the spec's message, and the
rest is what follows it. -/
theorem hs_sound (s : Slice U8) (m : tls.Handshake) (rest : Slice U8)
    (h : tls.Handshake.Insts.Fictionet_pzReadAError.read s = ok (.Ok (m, rest))) :
    ∃ n, Tls.handshakeG.Parses (octs (s.val.take n)) (hsSpec m) ∧ rest.val = s.val.drop n := by
  rw [hs_read_eq, ok.injEq] at h
  unfold hsOf at h
  by_cases h4 : s.length < 4
  · simp only [h4, ↓reduceIte] at h; cases h
  by_cases h5 : s.length < 4 + len24 s
  · simp only [h4, h5, ↓reduceIte] at h; cases h
  simp only [h4, h5, ↓reduceIte, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hlen : 4 ≤ s.val.length := by simp [Slice.length] at h4; omega
  obtain ⟨a0, a1, a2, a3, tl, hs⟩ := split4 _ hlen
  simp only [len24, hs, Slice.length, List.length_cons, List.getElem!_cons_zero,
    List.getElem!_cons_succ] at h5 ⊢
  have hL : (a1.val * 256 + a2.val) * 256 + a3.val ≤ tl.length := by omega
  have hf : (List.take ((a1.val * 256 + a2.val) * 256 + a3.val) tl).length =
      (a1.val * 256 + a2.val) * 256 + a3.val := by simp; omega
  have h1 := a1.hBounds; have h2 := a2.hBounds; have h3 := a3.hBounds
  simp only [UScalarTy.numBits] at h1 h2 h3
  refine ⟨4 + ((a1.val * 256 + a2.val) * 256 + a3.val), ⟨?_, ?_⟩, ?_⟩
  · simp only [Tls.handshakeG, hsSpec, Pz.front_val, Pz.after_val, hs, octs_length,
      List.drop_succ_cons, List.drop_zero, hf]
    omega
  · simp only [Tls.handshakeG, hsSpec, Pz.front_val, Pz.after_val, hs, octs_length,
      List.drop_succ_cons, List.drop_zero, hf, be3, Tls.u8]
    rw [Nat.add_comm 4]
    simp [octs, List.take_succ_cons]
  · simp [hs, Nat.add_comm 4]

/-- Every valid encoding of a message, followed by anything, is read back. -/
theorem hs_complete (m : Tls.Handshake) (hsyn : Tls.handshakeG.syn m) (s : Slice U8) (tail : List U8)
    (hb : octs s.val = Tls.handshakeG.enc m ++ octs tail) :
    ∃ m' rest, tls.Handshake.Insts.Fictionet_pzReadAError.read s = ok (.Ok (m', rest)) ∧
      hsSpec m' = m ∧ rest.val = tail := by
  simp only [Tls.handshakeG] at hsyn hb
  obtain ⟨p, q, r, hpqr, hn⟩ := be3_octets m.body.length hsyn
  simp only [Tls.u8, hpqr] at hb
  have hlen : 4 ≤ s.val.length := by
    have := congrArg List.length hb; simp at this; omega
  obtain ⟨a0, a1, a2, a3, tl, hs⟩ := split4 _ hlen
  rw [hs] at hb
  simp only [octs_cons, List.nil_append, List.append_assoc, List.cons_append, List.singleton_append,
    List.cons.injEq] at hb
  obtain ⟨h0, h1, h2, h3, htl⟩ := hb
  have e1 := oct_inj h1; have e2 := oct_inj h2; have e3 := oct_inj h3
  have hL : len24 s = m.body.length := by
    simp only [len24, hs, List.getElem!_cons_zero, List.getElem!_cons_succ]; rw [e1, e2, e3]; exact hn
  have htl' : tl.length = m.body.length + tail.length := by
    have := congrArg List.length htl; simp at this; omega
  have hc : hsOf s = .Ok ({ kind := s.val[0]!, body := Pz.front (Pz.after s 4) (len24 s) },
      Pz.after s (4 + len24 s)) := by
    unfold hsOf
    have g1 : ¬ s.length < 4 := by simp [Slice.length, hs]
    have g2 : ¬ s.length < 4 + len24 s := by rw [hL]; simp [Slice.length, hs]; omega
    simp only [g1, g2, ↓reduceIte]
  refine ⟨_, _, by rw [hs_read_eq, hc], ?_, ?_⟩
  · cases m with
    | mk t body =>
      simp only [hsSpec, Tls.Handshake.mk.injEq]
      refine ⟨by simpa [hs] using h0, ?_⟩
      simp only [Pz.front_val, Pz.after_val, hs, List.drop_succ_cons, List.drop_zero, hL]
      have := congrArg (List.take body.length) htl
      simpa [octs, List.map_take] using this
  · simp only [Pz.after_val, hs, hL]
    apply octs_inj
    have := congrArg (List.drop m.body.length) htl
    simp [octs, List.map_drop] at this ⊢
    exact this

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`):
when no front of the octets is a valid `handshakeG` encoding, `read`
refuses them. -/
theorem hs_refuses_unparsed (s : Slice U8)
    (h : ∀ n m, ¬ Tls.handshakeG.Parses (octs (s.val.take n)) m) :
    ∃ e, tls.Handshake.Insts.Fictionet_pzReadAError.read s = ok (.Err e) := by
  cases hp : hsOf s with
  | Err e => exact ⟨e, by rw [hs_read_eq, hp]⟩
  | Ok p =>
    have hr : tls.Handshake.Insts.Fictionet_pzReadAError.read s = ok (.Ok (p.1, p.2)) := by
      rw [hs_read_eq, hp]
    obtain ⟨n, hn, -⟩ := hs_sound s p.1 p.2 hr
    exact (h n _ hn).elim

/-- What `U24::new` writes for a number below 2^24: its three octets. -/
theorem u24_new_spec (x : Std.U32) (h : x.val < 2 ^ 24) :
    ∃ p q r : U8, fictionet_pz.byteorder.U24.new x = ok (Std.Array.make 3#usize [p, q, r]) ∧
      (p.val * 256 + q.val) * 256 + r.val = x.val := by
  have hl := (core.num.U32.to_be_bytes x).property
  have hv := Pz.be32_from_to x
  match hb : (core.num.U32.to_be_bytes x).val, hl with
  | [b0, b1, b2, b3], _ =>
    have ha : core.num.U32.to_be_bytes x = Std.Array.make 4#usize [b0, b1, b2, b3] :=
      Std.Array.ext _ _ (by simp [hb])
    rw [ha] at hv
    have hval := Pz.be32_val b0 b1 b2 b3
    rw [hv] at hval
    have h0 := b0.hBounds; have h1 := b1.hBounds; have h2 := b2.hBounds; have h3 := b3.hBounds
    simp only [UScalarTy.numBits] at h0 h1 h2 h3
    refine ⟨b1, b2, b3, ?_, by omega⟩
    simp (disch := simp) only [fictionet_pz.byteorder.U24.new, lift, bind_ok, ha, Pz.arr_index]
    rfl

/-- The header `header` writes for a body below 2^24 octets, then the body,
is the message's encoding. -/
theorem hs_header_spec (m : tls.Handshake) (hb : m.body.val.length < 2 ^ 24) :
    ∃ h, tls.Handshake.header m = ok (.Ok h) ∧
      octs h.val ++ octs m.body.val = Tls.handshakeG.enc (hsSpec m) := by
  have hcast : (UScalar.cast .U32 (Slice.len m.body)).val = m.body.val.length := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> rw [slice_len]
    simp [UScalarTy.numBits]; omega
  obtain ⟨p, q, r, hn, hv⟩ := u24_new_spec (UScalar.cast .U32 (Slice.len m.body)) (by rw [hcast]; exact hb)
  rw [hcast] at hv
  refine ⟨Std.Array.make 4#usize [m.kind, p, q, r], ?_, ?_⟩
  · unfold tls.Handshake.header
    have g : ¬ (Slice.len m.body > 16777215#usize) := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; rw [slice_len] at this; simp at this; omega
    simp (disch := simp) only [g, ↓reduceIte, lift, bind_ok, hn, Pz.arr_index]
    rfl
  · simp only [Tls.handshakeG, hsSpec, Tls.u8, octs_length, ← hv, be3]
    simp [octs]

/-- `header` refuses a body of 2^24 octets or more. -/
theorem hs_header_refuses (m : tls.Handshake) (hb : ¬ m.body.val.length < 2 ^ 24) :
    tls.Handshake.header m = ok (.Err .Length) := by
  unfold tls.Handshake.header
  have g : Slice.len m.body > 16777215#usize := by
    apply (UScalar.lt_equiv _ _).mpr; rw [slice_len]; simp; omega
  simp [g]

/-- Round trip (RFC 8446 section 4): for a message `handshakeG` can encode
(a body below 2^24 octets), `header` writes four octets; those octets, then
the body, then anything, are read back as the same message and the rest. -/
theorem hs_roundtrip (m : tls.Handshake) (hsyn : Tls.handshakeG.syn (hsSpec m)) :
    ∃ h, tls.Handshake.header m = ok (.Ok h) ∧
      ∀ (s : Slice U8) (tail : List U8), s.val = h.val ++ m.body.val ++ tail →
        ∃ m' rest, tls.Handshake.Insts.Fictionet_pzReadAError.read s = ok (.Ok (m', rest)) ∧
          hsSpec m' = hsSpec m ∧ rest.val = tail := by
  have hl : m.body.val.length < 2 ^ 24 := by simpa [Tls.handshakeG, hsSpec] using hsyn
  obtain ⟨h, hh, he⟩ := hs_header_spec m hl
  refine ⟨h, hh, fun s tail hs => ?_⟩
  exact hs_complete (hsSpec m) hsyn s tail (by rw [hs, octs_append, octs_append, he])

/-! ## A certificate entry's status (a `Choice`) -/

/-- What the `ocsp(1)` arm gives: the 24-bit length after the tag and at
least one octet of response. -/
def ocspOf (s : Slice U8) : core.result.Result (tls.EntryStatus × Slice U8) tls.Error :=
  if s.length < 4 then .Err tls.CUT
  else if s.length < 4 + len24 s then .Err tls.CUT
  else if len24 s = 0 then .Err .Length
  else .Ok (.Ocsp { response := Pz.front (Pz.after s 4) (len24 s) }, Pz.after s (4 + len24 s))

/-- What `EntryStatus::read` gives on any slice: the tag, then the arm it
selects; `Error.Value` for a tag other than `ocsp(1)`. -/
def statusOf (s : Slice U8) : core.result.Result (tls.EntryStatus × Slice U8) tls.Error :=
  if s.length < 1 then .Err tls.CUT
  else if s.val[0]!.val = 1 then ocspOf s
  else .Err .Value

theorem status_chooses : Pz.Chooses tls.EntryStatus.Insts.Fictionet_pzChoiceAU8Error1
    (fun a => a.val[0]!) tls.CUT := by
  constructor
  · intro a
    simp [tls.EntryStatus.Insts.Fictionet_pzChoiceAU8Error1, fictionet_pz.U8.Insts.Fictionet_pzFromWire1,
      fictionet_pz.U8.Insts.Fictionet_pzFromWire1.from_wire, Pz.arr_index]
  · rfl

/-- `StapledOcsp::read` on the octets after the tag. -/
theorem stapled_read_eq (s : Slice U8) :
    tls.StapledOcsp.Insts.Fictionet_pzReadAError.read (Pz.after s 1) = ok (
      if s.length < 4 then .Err tls.CUT
      else if s.length < 4 + len24 s then .Err tls.CUT
      else if len24 s = 0 then .Err .Length
      else .Ok ({ response := Pz.front (Pz.after s 4) (len24 s) }, Pz.after s (4 + len24 s))) := by
  unfold tls.StapledOcsp.Insts.Fictionet_pzReadAError.read
  by_cases h4 : s.length < 4
  · rw [prefixed_short s h4]
    simp only [h4, ↓reduceIte, bind_ok]
  · have hlen : 4 ≤ s.val.length := by simp [Slice.length] at h4; omega
    obtain ⟨a0, a1, a2, a3, tl, hs⟩ := split4 _ hlen
    have hsl : s.length = tl.length + 4 := by simp [Slice.length, hs]
    rw [prefixed_eq s a0 a1 a2 a3 tl hs]
    by_cases h5 : tl.length < len24 s
    · have g : s.length < 4 + len24 s := by omega
      simp only [h4, h5, g, ↓reduceIte, bind_ok]
    · have g : ¬ s.length < 4 + len24 s := by omega
      have hfl : (Pz.front (Pz.after s 4) (len24 s)).length = len24 s := by
        simp [Slice.length, hs]; omega
      have hb : core.slice.Slice.is_empty (Pz.front (Pz.after s 4) (len24 s)) =
          ok (decide (len24 s = 0)) := by
        simp only [core.slice.Slice.is_empty, hfl]
      simp only [h4, h5, g, ↓reduceIte, bind_ok]
      show (do
        let b ← core.slice.Slice.is_empty (Pz.front (Pz.after s 4) (len24 s))
        if b = true then ok (core.result.Result.Err tls.Error.Length)
        else ok (core.result.Result.Ok (({ response := Pz.front (Pz.after s 4) (len24 s) } : tls.StapledOcsp),
          Pz.after s (4 + len24 s)))) = _
      rw [hb, bind_tc_ok]
      by_cases h0 : len24 s = 0
      · simp only [h0, decide_true, ↓reduceIte]
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- The arm of `ocsp(1)`: `StapledOcsp::read` on the octets after the tag. -/
theorem ocsp_arm (s : Slice U8) :
    (do
      let r ← tls.StapledOcsp.Insts.Fictionet_pzReadAError.read (Pz.after s 1)
      match r with
      | core.result.Result.Ok p =>
        let (so, after) := p
        ok (core.result.Result.Ok (tls.EntryStatus.Ocsp so, after))
      | core.result.Result.Err e => ok (core.result.Result.Err e)) = ok (ocspOf s) := by
  rw [stapled_read_eq, bind_ok]
  unfold ocspOf
  split_ifs <;> rfl

theorem status_read_eq (s : Slice U8) :
    tls.EntryStatus.Insts.Fictionet_pzReadAError.read s = ok (statusOf s) := by
  unfold tls.EntryStatus.Insts.Fictionet_pzReadAError.read
  rw [Pz.choose_eq _ _ _ status_chooses]
  by_cases h1 : s.length < 1
  · have h1' : s.length < (1#usize).val := by simpa using h1
    simp only [h1', ↓reduceDIte]
    unfold statusOf; simp only [h1, ↓reduceIte]
  · have h1' : ¬ s.length < (1#usize).val := by simpa using h1
    simp only [h1', ↓reduceDIte]
    have ht : (Pz.headOf 1#usize s h1').val[0]! = s.val[0]! := head_get s 1#usize h1' 0 (by simp)
    rw [ht]
    unfold tls.EntryStatus.Insts.Fictionet_pzChoiceAU8Error1.arm
    unfold statusOf
    by_cases ha : s.val[0]!.val = 1
    · have he : s.val[0]! = 1#u8 := UScalar.eq_of_val_eq (by rw [ha]; rfl)
      simp only [h1, ha, ↓reduceIte]
      rw [he]
      exact ocsp_arm s
    · simp only [h1, ha, ↓reduceIte]
      split
      · rename_i heq
        exact (ha (show (s.val[0]!).val = 1 by rw [heq]; rfl)).elim
      · rfl

/-- The spec's status for a translated one: the OCSP response's octets. -/
def statusSpec : tls.EntryStatus → Tls.Bytes
  | .Ocsp o => octs o.response.val

theorem lenWidth24 : Tls.lenWidth (2 ^ 24 - 1) = 3 := by decide

/-- Decode (RFC 8446 section 4.4.2.1, RFC 6066 section 8): a status `read`
gives is, at the front of the octets, the `certificateStatusG` encoding of an
OCSP status whose response has a length in `<1..2^24-1>`, and the rest is
what follows it. The reader leaves the response's octets in place and does
not check that they are one DER OCSPResponse, the rest of
`certificateStatusG.syn` (`X509Spec.Ocsp.OcspResponseDer`). -/
theorem status_sound (s : Slice U8) (e : tls.EntryStatus) (rest : Slice U8)
    (h : tls.EntryStatus.Insts.Fictionet_pzReadAError.read s = ok (.Ok (e, rest))) :
    ∃ n, (Tls.Bound.mk 1 (2 ^ 24 - 1)).Holds (statusSpec e) ∧
      Tls.certificateStatusG.enc (statusSpec e) = octs (s.val.take n) ∧
      rest.val = s.val.drop n := by
  rw [status_read_eq, ok.injEq] at h
  unfold statusOf ocspOf at h
  by_cases g1 : s.length < 1
  · simp only [g1, ↓reduceIte] at h; cases h
  by_cases g2 : s.val[0]!.val = 1
  swap
  · simp only [g1, g2, ↓reduceIte] at h; cases h
  by_cases g3 : s.length < 4
  · simp only [g1, g2, g3, ↓reduceIte] at h; cases h
  by_cases g4 : s.length < 4 + len24 s
  · simp only [g1, g2, g3, g4, ↓reduceIte] at h; cases h
  by_cases g5 : len24 s = 0
  · simp only [g1, g2, g3, g4, g5, ↓reduceIte] at h; cases h
  simp only [g1, g2, g3, g4, g5, ↓reduceIte, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hlen : 4 ≤ s.val.length := by simp [Slice.length] at g3; omega
  obtain ⟨a0, a1, a2, a3, tl, hs⟩ := split4 _ hlen
  simp only [len24, hs, Slice.length, List.length_cons, List.getElem!_cons_zero,
    List.getElem!_cons_succ] at g2 g4 g5 ⊢
  have hL : (a1.val * 256 + a2.val) * 256 + a3.val ≤ tl.length := by omega
  have hf : (List.take ((a1.val * 256 + a2.val) * 256 + a3.val) tl).length =
      (a1.val * 256 + a2.val) * 256 + a3.val := by simp; omega
  have h1 := a1.hBounds; have h2 := a2.hBounds; have h3 := a3.hBounds
  simp only [UScalarTy.numBits] at h1 h2 h3
  have h0 : oct a0 = Tls.statusTypeOcsp := by
    apply UInt8.toNat_inj.mp; simp [Tls.statusTypeOcsp, g2]
  refine ⟨4 + ((a1.val * 256 + a2.val) * 256 + a3.val), ?_, ?_, ?_⟩
  · simp only [Tls.Bound.Holds, statusSpec, Pz.front_val, Pz.after_val, hs,
      octs_length, List.drop_succ_cons, List.drop_zero, hf]
    omega
  · simp only [Tls.certificateStatusG, Tls.vec, lenWidth24, statusSpec, Pz.front_val, Pz.after_val,
      hs, octs_length, List.drop_succ_cons, List.drop_zero, hf, be3, Tls.u8, ← h0]
    rw [Nat.add_comm 4]
    simp [octs, List.take_succ_cons]
  · simp [hs, Nat.add_comm 4]

/-- Decode, the other way: the `certificateStatusG` encoding of every OCSP
status whose response length is in `<1..2^24-1>` (so every valid one),
followed by anything, is read back. -/
theorem status_complete (r : Tls.Bytes) (hsyn : (Tls.Bound.mk 1 (2 ^ 24 - 1)).Holds r)
    (s : Slice U8) (tail : List U8)
    (hb : octs s.val = Tls.certificateStatusG.enc r ++ octs tail) :
    ∃ e rest, tls.EntryStatus.Insts.Fictionet_pzReadAError.read s = ok (.Ok (e, rest)) ∧
      statusSpec e = r ∧ rest.val = tail := by
  simp only [Tls.Bound.Holds] at hsyn
  simp only [Tls.certificateStatusG, Tls.vec, lenWidth24, Tls.u8] at hb
  obtain ⟨p, q, x, hpqx, hn⟩ := be3_octets r.length (by omega)
  rw [hpqx] at hb
  have hlen : 4 ≤ s.val.length := by
    have := congrArg List.length hb; simp at this; omega
  obtain ⟨a0, a1, a2, a3, tl, hs⟩ := split4 _ hlen
  rw [hs] at hb
  simp only [octs_cons, List.nil_append, List.append_assoc, List.cons_append, List.singleton_append,
    List.cons.injEq] at hb
  obtain ⟨h0, h1, h2, h3, htl⟩ := hb
  have e1 := oct_inj h1; have e2 := oct_inj h2; have e3 := oct_inj h3
  have hL : len24 s = r.length := by
    simp only [len24, hs, List.getElem!_cons_zero, List.getElem!_cons_succ]; rw [e1, e2, e3]; exact hn
  have htl' : tl.length = r.length + tail.length := by
    have := congrArg List.length htl; simp at this; omega
  have ha0 : a0.val = 1 := by
    have := congrArg UInt8.toNat h0; simpa [Tls.statusTypeOcsp] using this
  have hc : statusOf s = .Ok (.Ocsp { response := Pz.front (Pz.after s 4) (len24 s) },
      Pz.after s (4 + len24 s)) := by
    unfold statusOf ocspOf
    have g1 : ¬ s.length < 1 := by simp [Slice.length, hs]
    have g2 : s.val[0]!.val = 1 := by simp [hs, ha0]
    have g3 : ¬ s.length < 4 := by simp [Slice.length, hs]
    have g4 : ¬ s.length < 4 + len24 s := by rw [hL]; simp [Slice.length, hs]; omega
    have g5 : ¬ len24 s = 0 := by rw [hL]; omega
    simp only [g1, g2, g3, g4, g5, ↓reduceIte]
  refine ⟨_, _, by rw [status_read_eq, hc], ?_, ?_⟩
  · simp only [statusSpec, Pz.front_val, Pz.after_val, hs, List.drop_succ_cons, List.drop_zero, hL]
    have := congrArg (List.take r.length) htl
    simpa [octs, List.map_take] using this
  · simp only [Pz.after_val, hs, hL]
    apply octs_inj
    have := congrArg (List.drop r.length) htl
    simp [octs, List.map_drop] at this ⊢
    exact this

/-- Rejection (RFC 6066 section 8): a status type other than
`Tls.statusTypeOcsp` is `Error.Value`. -/
theorem status_refuses (s : Slice U8) (h1 : s.val ≠ [])
    (h : oct s.val[0]! ≠ Tls.statusTypeOcsp) :
    tls.EntryStatus.Insts.Fictionet_pzReadAError.read s = ok (.Err .Value) := by
  have g1 : ¬ s.length < 1 := by
    intro hl; apply h1
    cases hv : s.val with
    | nil => rfl
    | cons x xs => simp [Slice.length, hv] at hl
  have g2 : s.val[0]!.val ≠ 1 := by
    intro e; apply h; rw [oct_eq_iff]; exact e
  rw [status_read_eq]; unfold statusOf; simp only [g1, g2, ↓reduceIte]

/-- Rejection of what does not parse: when no front of the octets is the
`certificateStatusG` encoding of a status with a response length in
`<1..2^24-1>`, `read` refuses them. -/
theorem status_refuses_unparsed (s : Slice U8)
    (h : ∀ n r, ¬ ((Tls.Bound.mk 1 (2 ^ 24 - 1)).Holds r ∧
      Tls.certificateStatusG.enc r = octs (s.val.take n))) :
    ∃ e, tls.EntryStatus.Insts.Fictionet_pzReadAError.read s = ok (.Err e) := by
  cases hp : statusOf s with
  | Err e => exact ⟨e, by rw [status_read_eq, hp]⟩
  | Ok p =>
    have hr : tls.EntryStatus.Insts.Fictionet_pzReadAError.read s = ok (.Ok (p.1, p.2)) := by
      rw [status_read_eq, hp]
    obtain ⟨n, hb, he, -⟩ := status_sound s p.1 p.2 hr
    exact (h n _ ⟨hb, he⟩).elim

end TlsRecord

#print axioms TlsRecord.plain_read_eq
#print axioms TlsRecord.plain_sound
#print axioms TlsRecord.plain_complete
#print axioms TlsRecord.plain_refuses
#print axioms TlsRecord.plain_refuses_faulty
#print axioms TlsRecord.plain_refuses_unparsed
#print axioms TlsRecord.plain_header_spec
#print axioms TlsRecord.plain_header_refuses
#print axioms TlsRecord.plain_roundtrip
#print axioms TlsRecord.hs_read_eq
#print axioms TlsRecord.hs_sound
#print axioms TlsRecord.hs_complete
#print axioms TlsRecord.hs_refuses_unparsed
#print axioms TlsRecord.hs_header_spec
#print axioms TlsRecord.hs_header_refuses
#print axioms TlsRecord.hs_roundtrip
#print axioms TlsRecord.status_read_eq
#print axioms TlsRecord.status_sound
#print axioms TlsRecord.status_complete
#print axioms TlsRecord.status_refuses
#print axioms TlsRecord.status_refuses_unparsed
#print axioms Pz.count_eq
#print axioms Pz.next_eq
#print axioms Pz.take_prefixed_eq
#print axioms Pz.cover_eq
#print axioms Pz.choose_eq
