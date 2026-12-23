import DnsEncWalkTailsCore

/-! # The encoder's pass over RDATA written in full: Tails

For the formats with a checked tail after their name: NSEC type bit maps (RFC 4034 4.1), SVCB/HTTPS SvcParams (RFC 9460 2.2), TSIG (RFC 8945 4.2), NXT (RFC 2535 5.2), CAA (RFC 8659 4.1): RDATA the RFC spec reads (`Dns.decodeRData`, sender profile,
no table) whose octets are that RDATA written in full (`Dns.flatRData`)
takes a `WalkPath` under the rule `DataRule::new` gives for its TYPE and
CLASS. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncWalk

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

/-! ## The format of each TYPE and CLASS -/

theorem fmt_nsec (k c : Nat) (h : Dns.rdataFormat k c = .nsec) : k = 47 := by
  unfold Dns.rdataFormat at h
  rw [ite_eq_iff] at h
  repeat' rw [ite_eq_iff] at h
  simp only [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
    Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null,
    Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx,
    Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet, reduceCtorEq, and_true, and_false,
    or_false, false_or] at h
  omega

theorem fmt_nxt (k c : Nat) (h : Dns.rdataFormat k c = .nxt) : k = 30 := by
  unfold Dns.rdataFormat at h
  rw [ite_eq_iff] at h
  repeat' rw [ite_eq_iff] at h
  simp only [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
    Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null,
    Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx,
    Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet, reduceCtorEq, and_true, and_false,
    or_false, false_or] at h
  omega

theorem fmt_tsig (k c : Nat) (h : Dns.rdataFormat k c = .tsig) : k = 250 := by
  unfold Dns.rdataFormat at h
  rw [ite_eq_iff] at h
  repeat' rw [ite_eq_iff] at h
  simp only [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
    Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null,
    Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx,
    Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet, reduceCtorEq, and_true, and_false,
    or_false, false_or] at h
  omega

theorem fmt_caa (k c : Nat) (h : Dns.rdataFormat k c = .caa) : k = 257 := by
  unfold Dns.rdataFormat at h
  rw [ite_eq_iff] at h
  repeat' rw [ite_eq_iff] at h
  simp only [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
    Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null,
    Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx,
    Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet, reduceCtorEq, and_true, and_false,
    or_false, false_or] at h
  omega

theorem fmt_svcb (k c : Nat) (h : Dns.rdataFormat k c = .svcb) :
    (k = 64 ∨ k = 65) ∧ c = 1 := by
  unfold Dns.rdataFormat at h
  rw [ite_eq_iff] at h
  repeat' rw [ite_eq_iff] at h
  simp only [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
    Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null,
    Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx,
    Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet, reduceCtorEq, and_true, and_false,
    or_false, false_or] at h
  omega

/-! ## The layouts (`rdata_layout`) of the formats -/

theorem layout_47 (cls : U16) :
    dns_message.rdata_layout 47#u16 cls = ok (some ⟨0#u8, 1#u8, .Bitmaps, .Refused⟩) := by
  rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]

theorem layout_30 (cls : U16) :
    dns_message.rdata_layout 30#u16 cls = ok (some ⟨0#u8, 1#u8, .Nxt, .Allowed⟩) := by
  rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]

theorem layout_svcb (k : U16) (hk : k = 64#u16 ∨ k = 65#u16) :
    dns_message.rdata_layout k 1#u16 = ok (some ⟨2#u8, 1#u8, .SvcParams, .Refused⟩) := by
  rcases hk with rfl | rfl <;> (rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec])

/-! ## The spec's reading of each format (`Dns.decodeRData`, no table) -/

/-- The one name field of a `decodeRDataNames` call with no table. -/
theorem names_one (M : Dns.Bytes) (c : Bool) (e p : Nat) (ns : List Dns.Name) (p' : Nat)
    (tbl' : Dns.Table) (h : Dns.decodeRDataNames M c e 1 p [] = .ok (ns, p', tbl')) :
    ∃ n t1, Dns.decodeName M [] e p = .ok (n, p', t1) ∧ ns = [n] := by
  simp only [Dns.decodeRDataNames, ite_self, Bind.bind, Except.bind, pure, Except.pure] at h
  cases hq : Dns.decodeName M [] e p with
  | error err => rw [hq] at h; cases h
  | ok v =>
    obtain ⟨v0, v1, v2⟩ := v
    rw [hq] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    exact ⟨v0, v2, rfl, rfl⟩

/-- A decoded name ends inside its limit. -/
theorem name_le (M : Dns.Bytes) (tbl : Dns.Table) (limit pos : Nat) (n : Dns.Name) (e : Nat)
    (tbl' : Dns.Table) (h : Dns.decodeName M tbl limit pos = .ok (n, e, tbl')) :
    e ≤ limit := by
  rw [DnsName.decodeName_eq] at h
  revert h
  cases hr : Dns.readLabels M tbl limit pos with
  | error _ => intro h; cases h
  | ok r =>
    obtain ⟨ls, tpos, tail, e'⟩ := r
    obtain ⟨-, h2, -⟩ := DnsRData.readLabels_bounds M tbl limit _ pos rfl ls tpos tail e' hr
    intro h
    dsimp only at h
    by_cases hlong : Dns.Name.wireLength (ls.map Prod.snd ++ tail) > 255
    · rw [ite_eq_left hlong] at h; cases h
    · rw [ite_eq_right hlong] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact h2

theorem spec_nsec (M : Dns.Bytes) (s e : Nat) (rd : Dns.RData) (t : Dns.Table)
    (h : Dns.decodeRData M false [] .nsec s e = .ok (rd, t)) :
    ∃ n p1 t1, Dns.decodeName M [] e s = .ok (n, p1, t1) ∧ p1 ≠ e ∧
      Dns.typeBitmaps M e p1 = true := by
  simp only [Dns.decodeRData, Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy,
    Bool.false_and, Bind.bind, Except.bind, pure, Except.pure, Nat.add_zero] at h
  by_cases hse : s > e
  · simp [hse, throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_right hse] at h
  cases hdn : Dns.decodeRDataNames M false e 1 s [] with
  | error err => simp [hdn] at h
  | ok v =>
    obtain ⟨ns, p, tbl'⟩ := v
    obtain ⟨n, t1, hn, -⟩ := names_one M false e s ns p tbl' hdn
    rw [hdn] at h
    have hpe : p ≠ e := by
      intro hpe
      simp [hpe, throw, throwThe, MonadExceptOf.throw] at h
    refine ⟨n, p, t1, hn, hpe, ?_⟩
    by_contra hb
    have hb2 := Bool.eq_false_iff.mpr hb
    simp [hpe, hb2, throw, throwThe, MonadExceptOf.throw] at h

theorem spec_nxt (M : Dns.Bytes) (s e : Nat) (rd : Dns.RData) (t : Dns.Table)
    (h : Dns.decodeRData M false [] .nxt s e = .ok (rd, t)) :
    ∃ n p1 t1, Dns.decodeName M [] e s = .ok (n, p1, t1) ∧ p1 ≠ e ∧
      (Dns.octet M p1 < 128 → 4 ≤ e - p1 ∧ e - p1 ≤ 16 ∧ Dns.octet M (e - 1) ≠ 0 ∧
        Dns.octet M (p1 + 3) / 2 % 2 = 1) := by
  simp only [Dns.decodeRData, Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy,
    Bool.false_and, Bind.bind, Except.bind, pure, Except.pure, Nat.add_zero] at h
  by_cases hse : s > e
  · simp [hse, throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_right hse] at h
  cases hdn : Dns.decodeRDataNames M false e 1 s [] with
  | error err => simp [hdn] at h
  | ok v =>
    obtain ⟨ns, p, tbl'⟩ := v
    obtain ⟨n, t1, hn, -⟩ := names_one M false e s ns p tbl' hdn
    rw [hdn] at h
    have hpe : p ≠ e := by
      intro hpe
      simp [hpe, throw, throwThe, MonadExceptOf.throw] at h
    refine ⟨n, p, t1, hn, hpe, ?_⟩
    intro h128
    by_contra hn'
    have hbad : e - p < 4 ∨ 16 < e - p ∨ Dns.octet M (e - 1) = 0 ∨
        Dns.octet M (p + 3) / 2 % 2 = 0 := by omega
    rcases hbad with hb | hb | hb | hb <;>
      simp [hpe, h128, hb, throw, throwThe, MonadExceptOf.throw] at h

theorem spec_tsig (M : Dns.Bytes) (s e : Nat) (rd : Dns.RData) (t : Dns.Table)
    (h : Dns.decodeRData M false [] .tsig s e = .ok (rd, t)) :
    ∃ n p1 t1, Dns.decodeName M [] e s = .ok (n, p1, t1) ∧ p1 + 10 ≤ e ∧
      p1 + 10 + Dns.be16 M (p1 + 8) + 6 ≤ e ∧
      p1 + 10 + Dns.be16 M (p1 + 8) + 6 + Dns.be16 M (p1 + 10 + Dns.be16 M (p1 + 8) + 4) = e := by
  simp only [Dns.decodeRData, Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy,
    Bool.false_and, Bind.bind, Except.bind, pure, Except.pure, Nat.add_zero] at h
  by_cases hse : s > e
  · simp [hse, throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_right hse] at h
  cases hdn : Dns.decodeRDataNames M false e 1 s [] with
  | error err => simp [hdn] at h
  | ok v =>
    obtain ⟨ns, p, tbl'⟩ := v
    obtain ⟨n, t1, hn, -⟩ := names_one M false e s ns p tbl' hdn
    rw [hdn] at h
    refine ⟨n, p, t1, hn, ?_⟩
    by_cases h1 : p + 10 > e
    · simp [h1, throw, throwThe, MonadExceptOf.throw] at h
    by_cases h2 : p + 10 + Dns.be16 M (p + 8) + 6 > e
    · simp [h1, h2, throw, throwThe, MonadExceptOf.throw] at h
    simp only [h1, h2, ↓reduceIte, Dns.expectEnd] at h
    refine ⟨by omega, by omega, ?_⟩
    by_contra hne
    simp [hne, throw, throwThe, MonadExceptOf.throw] at h

theorem spec_svcb (M : Dns.Bytes) (s e : Nat) (rd : Dns.RData) (t : Dns.Table)
    (h : Dns.decodeRData M false [] .svcb s e = .ok (rd, t)) :
    s + 2 ≤ e ∧ ∃ n p1 t1, Dns.decodeName M [] e (s + 2) = .ok (n, p1, t1) ∧
      Dns.svcParams M e p1 = true := by
  simp only [Dns.decodeRData, Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy,
    Bool.false_and, Bind.bind, Except.bind, pure, Except.pure] at h
  by_cases hse : s + 2 > e
  · simp [hse, throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_right hse] at h
  cases hdn : Dns.decodeRDataNames M false e 1 (s + 2) [] with
  | error err => simp [hdn] at h
  | ok v =>
    obtain ⟨ns, p, tbl'⟩ := v
    obtain ⟨n, t1, hn, -⟩ := names_one M false e (s + 2) ns p tbl' hdn
    rw [hdn] at h
    refine ⟨by omega, n, p, t1, hn, ?_⟩
    by_contra hne
    have hne2 := Bool.eq_false_iff.mpr hne
    simp [hne2, throw, throwThe, MonadExceptOf.throw] at h

theorem spec_caa (M : Dns.Bytes) (s e : Nat) (rd : Dns.RData) (t : Dns.Table)
    (h : Dns.decodeRData M false [] .caa s e = .ok (rd, t)) :
    s + 2 ≤ e ∧ Dns.octet M (s + 1) ≠ 0 ∧ s + (2 + Dns.octet M (s + 1)) ≤ e ∧
      (Dns.slice M (s + 2) (Dns.octet M (s + 1))).all (fun b =>
        (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
        (97 ≤ b.toNat && b.toNat ≤ 122)) = true := by
  simp only [Dns.decodeRData, Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy,
    Bool.false_and, Bind.bind, Except.bind, pure, Except.pure] at h
  by_cases hA : s + 2 > e ∨ Dns.octet M (s + 1) = 0
  · simp [hA, throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_right hA] at h
  dsimp only at h
  by_cases hB : s + (2 + Dns.octet M (s + 1)) > e
  · simp [hB, throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_right hB] at h
  simp only [Dns.decodeRDataNames, pure, Except.pure] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · rename_i hC
    refine ⟨by omega, by omega, by omega, ?_⟩
    by_contra hne
    apply hC
    have hX := Bool.eq_false_iff.mpr hne
    simp [hX]
/-! ## The tails: the checkers accept the octets after the names exactly when the spec does -/

/-- The octets after a name, `[p, e)` of the spec's bytes, as a `Wire.At`. -/
theorem at_octs (bytes : Slice U8) (p e : Nat) (hp : p ≤ e) :
    Dns.Wire.At (spec bytes) p wire(octs bytes p (e - p)) :=
  ⟨_, DnsRData.wire_drop_take_append bytes.val p e hp⟩

/-- NSEC's type bit maps: the fold accepts them where `typeBitmaps` holds. -/
theorem fold_bitmaps (bytes : Slice U8) (p e : Nat) (T : dns_message.TailRule)
    (htr : dns_message.TailRule.new .Bitmaps = ok T) (hp : p ≤ e) (hE : e ≤ bytes.val.length)
    (hpe : p ≠ e) (hbm : Dns.typeBitmaps (spec bytes) e p = true) :
    ∃ tr', List.foldlM DnsTail.tstep (.Ok T) (octs bytes p (e - p)) = ok (.Ok tr') ∧
      dns_message.TailRule.finish tr' = ok (.Ok ()) := by
  have hm : (spec bytes).drop p = wire(octs bytes p (e - p)) ++ wire(bytes.val.drop e) :=
    DnsRData.wire_drop_take_append bytes.val p e hp
  obtain ⟨t0, ht0, fin, hfin, hiff⟩ :=
    DnsTail.bitmaps_rfc (octs bytes p (e - p)) (spec bytes) p _ hm
  have hT : t0 = T := Result.ok_injective (ht0.symm.trans htr)
  subst hT
  have hfin' : List.foldlM DnsTail.tstep (.Ok t0) (octs bytes p (e - p)) = ok fin := by
    rw [DnsTail.tstep_eq]; exact hfin
  rw [octs_length_tails bytes p (e - p) (by omega), show p + (e - p) = e by omega] at hiff
  obtain ⟨tr', rfl, hfin2⟩ := hiff.mpr ⟨hpe, hbm⟩
  exact ⟨tr', hfin', hfin2⟩

/-- SVCB's SvcParams: the fold accepts them where `svcParams` holds. -/
theorem fold_svcb (bytes : Slice U8) (p e : Nat) (T : dns_message.TailRule)
    (htr : dns_message.TailRule.new .SvcParams = ok T) (hp : p ≤ e) (hE : e ≤ bytes.val.length)
    (hacc : Dns.svcParams (spec bytes) e p = true) :
    ∃ tr', List.foldlM DnsTail.tstep (.Ok T) (octs bytes p (e - p)) = ok (.Ok tr') ∧
      dns_message.TailRule.finish tr' = ok (.Ok ()) := by
  have hm : (spec bytes).drop p = wire(octs bytes p (e - p)) ++ wire(bytes.val.drop e) :=
    DnsRData.wire_drop_take_append bytes.val p e hp
  obtain ⟨t0, ht0, fin, hfin, hiff⟩ :=
    DnsTail.svc_params_rfc (octs bytes p (e - p)) (spec bytes) p _ hm
  have hT : t0 = T := Result.ok_injective (ht0.symm.trans htr)
  subst hT
  have hfin' : List.foldlM DnsTail.tstep (.Ok t0) (octs bytes p (e - p)) = ok fin := by
    rw [DnsTail.tstep_eq]; exact hfin
  rw [octs_length_tails bytes p (e - p) (by omega), show p + (e - p) = e by omega] at hiff
  obtain ⟨tr', rfl, hfin2⟩ := hiff.mpr hacc
  exact ⟨tr', hfin', hfin2⟩

/-- TSIG's fields after the algorithm name: the fold accepts them where the
spec's MAC and other-data lengths add up to the end of RDATA. -/
theorem fold_tsig (bytes : Slice U8) (p e : Nat) (hp : p ≤ e) (hE : e ≤ bytes.val.length)
    (hacc : p + 10 ≤ e ∧ p + 10 + Dns.be16 (spec bytes) (p + 8) + 6 ≤ e ∧
      p + 10 + Dns.be16 (spec bytes) (p + 8) + 6 +
        Dns.be16 (spec bytes) (p + 10 + Dns.be16 (spec bytes) (p + 8) + 4) = e) :
    ∃ tr', List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨.Head, 0#u8, 0#u16⟩))
        (octs bytes p (e - p)) = ok (.Ok tr') ∧
      dns_message.TailRule.finish tr' = ok (.Ok ()) := by
  have hlen : (octs bytes p (e - p)).length = e - p := octs_length_tails bytes p (e - p) (by omega)
  have hat := at_octs bytes p e hp
  obtain ⟨fin, hfin, hiff⟩ := DnsRData.tsig_fold_spec (octs bytes p (e - p))
  have hacc2 : DnsTail.Accepts fin := by
    rw [hiff, hlen]
    obtain ⟨h10, h16, heq⟩ := hacc
    have hb8 := Dns.Wire.at_be16_in hat (i := 8) (by simp only [List.length_map, hlen]; omega)
    rw [hb8] at h16 heq
    have hb4 := Dns.Wire.at_be16_in hat (i := 10 + Dns.be16 wire(octs bytes p (e - p)) 8 + 4)
      (by simp only [List.length_map, hlen]; omega)
    rw [show p + (10 + Dns.be16 wire(octs bytes p (e - p)) 8 + 4) =
        p + 10 + Dns.be16 wire(octs bytes p (e - p)) 8 + 4 by omega] at hb4
    rw [hb4] at heq
    exact ⟨by omega, by omega, by omega⟩
  obtain ⟨tr', rfl, hf⟩ := hacc2
  exact ⟨tr', hfin, hf⟩

/-- NXT's bitmap: the fold accepts it where the spec's first-bit rule holds. -/
theorem nxt_iff (msg : Dns.Bytes) (p e : Nat) (y : List U8)
    (hat : Dns.Wire.At msg p wire(y)) (hy : y.length = e - p) (hlt : p < e) :
    (y ≠ [] ∧ (Dns.octet wire(y) 0 < 128 → 4 ≤ y.length ∧ y.length ≤ 16 ∧
      Dns.octet wire(y) (y.length - 1) ≠ 0 ∧ Dns.octet wire(y) 3 / 2 % 2 = 1)) ↔
    (Dns.octet msg p < 128 → 4 ≤ e - p ∧ e - p ≤ 16 ∧ Dns.octet msg (e - 1) ≠ 0 ∧
      Dns.octet msg (p + 3) / 2 % 2 = 1) := by
  have ho0 : Dns.octet msg p = Dns.octet wire(y) 0 := by
    have := Dns.Wire.at_octet_in hat (i := 0) (by simp only [List.length_map]; omega)
    simpa using this
  have hol : Dns.octet msg (e - 1) = Dns.octet wire(y) (y.length - 1) := by
    have := Dns.Wire.at_octet_in hat (i := y.length - 1) (by simp only [List.length_map]; omega)
    rw [show p + (y.length - 1) = e - 1 by omega] at this
    exact this
  have hne : y ≠ [] := by
    intro h0
    have : y.length = 0 := by rw [h0]; rfl
    omega
  constructor
  · rintro ⟨-, h⟩ h128
    rw [ho0] at h128
    obtain ⟨h4, h16, hl, h3⟩ := h h128
    have o3 := Dns.Wire.at_octet_in hat (i := 3) (by simp only [List.length_map]; omega)
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [hol]; exact hl
    · rw [o3]; exact h3
  · intro h
    refine ⟨hne, fun h128 => ?_⟩
    rw [← ho0] at h128
    obtain ⟨h4, h16, hl, h3⟩ := h h128
    have o3 := Dns.Wire.at_octet_in hat (i := 3) (by simp only [List.length_map]; omega)
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [← hol]; exact hl
    · rw [← o3]; exact h3

/-- NXT's bit-30 check: the fold accepts the bitmap where the spec does. -/
theorem fold_nxt (bytes : Slice U8) (p e : Nat) (hlt : p < e) (hE : e ≤ bytes.val.length)
    (hacc : Dns.octet (spec bytes) p < 128 → 4 ≤ e - p ∧ e - p ≤ 16 ∧
      Dns.octet (spec bytes) (e - 1) ≠ 0 ∧ Dns.octet (spec bytes) (p + 3) / 2 % 2 = 1) :
    ∃ tr', List.foldlM DnsTail.tstep (.Ok (.Nxt ⟨0#u16, 0#u8, 0#u8, 0#u8⟩))
        (octs bytes p (e - p)) = ok (.Ok tr') ∧
      dns_message.TailRule.finish tr' = ok (.Ok ()) := by
  have hlen : (octs bytes p (e - p)).length = e - p := octs_length_tails bytes p (e - p) (by omega)
  have hat := at_octs bytes p e (by omega)
  obtain ⟨fin, hfin, hiff⟩ := DnsRData.nxt_fold_spec (octs bytes p (e - p))
  have key := (nxt_iff (spec bytes) p e _ hat hlen hlt).mpr hacc
  obtain ⟨tr', rfl, hf⟩ := hiff.mpr key
  exact ⟨tr', hfin, hf⟩

/-- CAA's tag: the fold accepts the whole RDATA where the spec's flags, tag
length and tag checks hold. -/
theorem fold_caa (bytes : Slice U8) (p e : Nat) (hp : p ≤ e) (hE : e ≤ bytes.val.length)
    (hacc : p + 2 ≤ e ∧ Dns.octet (spec bytes) (p + 1) ≠ 0 ∧
      p + (2 + Dns.octet (spec bytes) (p + 1)) ≤ e ∧
      (Dns.slice (spec bytes) (p + 2) (Dns.octet (spec bytes) (p + 1))).all (fun b =>
        (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
        (97 ≤ b.toNat && b.toNat ≤ 122)) = true) :
    ∃ tr', List.foldlM DnsTail.tstep (.Ok (.Caa ⟨0#u8, 0#u8⟩)) (octs bytes p (e - p)) =
        ok (.Ok tr') ∧
      dns_message.TailRule.finish tr' = ok (.Ok ()) := by
  have hlen : (octs bytes p (e - p)).length = e - p := octs_length_tails bytes p (e - p) (by omega)
  have hat := at_octs bytes p e hp
  obtain ⟨h2, hnz, hfit, hall⟩ := hacc
  obtain ⟨fin, hfin, hiff⟩ := DnsRData.caa_fold_spec (octs bytes p (e - p))
  have o1 := Dns.Wire.at_octet_in hat (i := 1) (by simp only [List.length_map, hlen]; omega)
  rw [o1] at hnz hfit hall
  have sl := Dns.Wire.at_slice_in hat (i := 2)
    (k := Dns.octet wire(octs bytes p (e - p)) 1) (by simp only [List.length_map, hlen]; omega)
  rw [sl] at hall
  obtain ⟨tr', rfl, hf⟩ := hiff.mpr ⟨by omega, hnz, by omega, hall⟩
  exact ⟨tr', hfin, hf⟩

/-! ## The layouts as `DataRule::new` rules -/

theorem tsig_htr : dns_message.TailRule.new .Tsig = ok (.Tsig ⟨.Head, 0#u8, 0#u16⟩) := by rw [DnsTail.tailRule_new_eq]

theorem nxt_htr : dns_message.TailRule.new .Nxt = ok (.Nxt ⟨0#u16, 0#u8, 0#u8, 0#u8⟩) := by rw [DnsTail.tailRule_new_eq]

theorem caa_htr : dns_message.TailRule.new .Caa = ok (.Caa ⟨0#u8, 0#u8⟩) := by rw [DnsTail.tailRule_new_eq]

theorem new_svcb (kind : U16) (len off : Usize) (T : dns_message.TailRule)
    (hk : kind = 64#u16 ∨ kind = 65#u16) (htr : dns_message.TailRule.new .SvcParams = ok T)
    (hoff : off.val + 2 ≤ Usize.max) :
    ∃ ns : dns_message.NameScan, dns_message.DataRule.new kind 1#u16 len off =
      ok (core.result.Result.Ok (.Names 2#u8 1#u8 T ns)) :=
  new_layout kind 1#u16 len off ⟨2#u8, 1#u8, .SvcParams, .Refused⟩ T
    (by rcases hk with rfl | rfl <;> decide) (by rcases hk with rfl | rfl <;> decide)
    (by rcases hk with rfl | rfl <;> decide) (by rcases hk with rfl | rfl <;> decide)
    (by rcases hk with rfl | rfl <;> decide) (by rcases hk with rfl | rfl <;> decide)
    (by rcases hk with rfl | rfl <;> decide) (by rcases hk with rfl | rfl <;> decide)
    (layout_svcb kind hk) htr hoff

/-! ## The whole pass -/

theorem walkPath_tails (kind cls : U16) (bytes : Slice U8) (s e : Nat) {rd : Dns.RData}
    {t : Dns.Table}
    (hfmt : [.nsec, .svcb, .tsig, .nxt, .caa].contains (Dns.rdataFormat kind.val cls.val))
    (hd : Dns.decodeRData (spec bytes) false [] (Dns.rdataFormat kind.val cls.val) s e = .ok (rd, t))
    (hflat : Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd)
    (hse : s ≤ e) (he : e ≤ bytes.length) (hmax : bytes.length + 65600 ≤ Usize.max)
    (hk : kind.val ≠ 41) :
    ∃ r0, dns_message.DataRule.new kind cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ =
      ok (.Ok r0) ∧ WalkPath bytes s e r0 := by
  have _ := hflat
  have _ := hk
  have hE : e ≤ bytes.val.length := he
  have hmax' : bytes.val.length + 65600 ≤ Usize.max := hmax
  have hEu : e ≤ Usize.max := by omega
  have hsu : s ≤ Usize.max := by omega
  have hoff0 : (⟨BitVec.ofNat _ s⟩ : Usize).val + 0 ≤ Usize.max := by
    rw [usize_val s hsu]; omega
  have hfmt' : Dns.rdataFormat kind.val cls.val = .nsec ∨
      Dns.rdataFormat kind.val cls.val = .svcb ∨ Dns.rdataFormat kind.val cls.val = .tsig ∨
      Dns.rdataFormat kind.val cls.val = .nxt ∨ Dns.rdataFormat kind.val cls.val = .caa := by
    simpa using hfmt
  rcases hfmt' with h | h | h | h | h
  · -- NSEC: one name, then type bit maps.
    obtain rfl : kind = 47#u16 := UScalar.eq_of_val_eq (by rw [fmt_nsec _ _ h]; rfl)
    rw [h] at hd
    obtain ⟨n, p1, t1, hdn, hpe, hbm⟩ := spec_nsec _ s e rd t hd
    have hp1 : p1 ≤ e := name_le _ _ _ _ _ _ _ hdn
    obtain ⟨T, htr⟩ : ∃ T, dns_message.TailRule.new .Bitmaps = ok T := ⟨_, DnsTail.tailRule_new_eq _⟩
    obtain ⟨tr', hfold, hfin⟩ := fold_bitmaps bytes p1 e T htr hp1 hE hpe hbm
    obtain ⟨ns, hnew⟩ := new_layout 47#u16 cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩
      ⟨0#u8, 1#u8, .Bitmaps, .Refused⟩ T (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (layout_47 cls) htr hoff0
    refine ⟨_, hnew, ?_⟩
    exact walk_name0 bytes s e p1 n t1 T tr' ns _ rfl hp1 hE hEu hdn hfold hfin
  · -- SVCB: two octets, then one name, then SvcParams.
    obtain ⟨hk, hc⟩ := fmt_svcb _ _ h
    obtain rfl : cls = 1#u16 := UScalar.eq_of_val_eq hc
    have hk' : kind = 64#u16 ∨ kind = 65#u16 := by
      rcases hk with h64 | h65
      · exact Or.inl (UScalar.eq_of_val_eq h64)
      · exact Or.inr (UScalar.eq_of_val_eq h65)
    rw [h] at hd
    obtain ⟨hs2, n, p1, t1, hdn, hsp⟩ := spec_svcb _ s e rd t hd
    have hp1 : p1 ≤ e := name_le _ _ _ _ _ _ _ hdn
    obtain ⟨T, htr⟩ : ∃ T, dns_message.TailRule.new .SvcParams = ok T := ⟨_, DnsTail.tailRule_new_eq _⟩
    obtain ⟨tr', hfold, hfin⟩ := fold_svcb bytes p1 e T htr hp1 hE hsp
    obtain ⟨ns, hnew⟩ := new_svcb kind ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ T hk' htr
      (by rw [usize_val s hsu]; omega)
    refine ⟨_, hnew, ?_⟩
    exact walk_name2 bytes s e p1 n t1 T tr' ns _ rfl hs2 hp1 hE hEu hdn hfold hfin
  · -- TSIG: one name, then the fixed fields and the two lengths.
    obtain rfl : kind = 250#u16 := UScalar.eq_of_val_eq (by rw [fmt_tsig _ _ h]; rfl)
    rw [h] at hd
    obtain ⟨n, p1, t1, hdn, hacc1, hacc2, hacc3⟩ := spec_tsig _ s e rd t hd
    have hp1 : p1 ≤ e := name_le _ _ _ _ _ _ _ hdn
    obtain ⟨tr', hfold, hfin⟩ := fold_tsig bytes p1 e hp1 hE ⟨hacc1, hacc2, hacc3⟩
    obtain ⟨ns, hnew⟩ := new_layout 250#u16 cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩
      ⟨0#u8, 1#u8, .Tsig, .Refused⟩ (.Tsig ⟨.Head, 0#u8, 0#u16⟩) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (DnsRData.rdata_layout_250 cls) tsig_htr hoff0
    refine ⟨_, hnew, ?_⟩
    exact walk_name0 bytes s e p1 n t1 _ tr' ns _ rfl hp1 hE hEu hdn hfold hfin
  · -- NXT: one name, then the bitmap.
    obtain rfl : kind = 30#u16 := UScalar.eq_of_val_eq (by rw [fmt_nxt _ _ h]; rfl)
    rw [h] at hd
    obtain ⟨n, p1, t1, hdn, hpe, hacc⟩ := spec_nxt _ s e rd t hd
    have hp1 : p1 ≤ e := name_le _ _ _ _ _ _ _ hdn
    obtain ⟨tr', hfold, hfin⟩ := fold_nxt bytes p1 e (by omega) hE hacc
    obtain ⟨ns, hnew⟩ := new_layout 30#u16 cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩
      ⟨0#u8, 1#u8, .Nxt, .Allowed⟩ (.Nxt ⟨0#u16, 0#u8, 0#u8, 0#u8⟩) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (layout_30 cls) nxt_htr hoff0
    refine ⟨_, hnew, ?_⟩
    exact walk_name0 bytes s e p1 n t1 _ tr' ns _ rfl hp1 hE hEu hdn hfold hfin
  · -- CAA: no name; the whole RDATA is the tag and the value.
    obtain rfl : kind = 257#u16 := UScalar.eq_of_val_eq (by rw [fmt_caa _ _ h]; rfl)
    rw [h] at hd
    have hacc := spec_caa _ s e rd t hd
    obtain ⟨tr', hfold, hfin⟩ := fold_caa bytes s e hse hE hacc
    obtain ⟨ns, hnew⟩ := new_layout 257#u16 cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩
      ⟨0#u8, 0#u8, .Caa, .Refused⟩ (.Caa ⟨0#u8, 0#u8⟩) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (DnsRData.rdata_layout_257 cls) caa_htr hoff0
    refine ⟨_, hnew, ?_⟩
    exact walk_whole bytes s e _ tr' ns _ rfl hse hE hEu hfold hfin

end DnsEncWalk
