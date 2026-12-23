import DnsRData.Dispatch

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsRData

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

open DnsData (full rbyte runLoop)

/-! ## Pure spec-level classification of `rdata_layout` vs `Dns.decodeRData`

Factored out of `data_stage_rfc` into small top-level lemmas so every kind arm
elaborates in a tiny local context with zero `subst` over `ReadMessage` hypotheses
and zero kernel unfolding of the full `rdata_layout` / `decodeRData` match trees. -/

/-- Classification of `(kind, cls)` layouts handled through `rdata_layout`. -/
inductive RDataKindSpec (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat) (kind cls : U16) : Prop
  | opaque
      (hlay : dns_message.rdata_layout kind cls = ok none)
      (hfmt : Dns.rdataFormat kind.val cls.val = .null ∨ Dns.rdataFormat kind.val cls.val = .unknown)
  | fixed (sk lf fk : U8) (c : dns_message.Compressed)
      (hlay : dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, .Fixed fk, c⟩))
      (hsk18 : sk.val ≤ 18)
      (hequiv : ∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData M true tbl (Dns.rdataFormat kind.val cls.val) s rend →
        match d with
        | .ok (_, tbl') => s + sk.val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames M (compBool c) rend lf.val (s + sk.val) tbl = .ok (ns, p, tbl') ∧
              p + fk.val = rend
        | .error _ => ¬ (s + sk.val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames M (compBool c) rend lf.val (s + sk.val) tbl = .ok (ns, p, tbl') ∧
              p + fk.val = rend))
  | rest (sk lf : U8) (c : dns_message.Compressed)
      (hlay : dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, .Rest, c⟩))
      (hsk18 : sk.val ≤ 18)
      (hequiv : ∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData M true tbl (Dns.rdataFormat kind.val cls.val) s rend →
        match d with
        | .ok (_, tbl') => s + sk.val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames M (compBool c) rend lf.val (s + sk.val) tbl = .ok (ns, p, tbl')
        | .error _ => ¬ (s + sk.val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames M (compBool c) rend lf.val (s + sk.val) tbl = .ok (ns, p, tbl')))
  | nxt
      (hlay : dns_message.rdata_layout kind cls = ok (some ⟨0#u8, 1#u8, .Nxt, .Allowed⟩))
      (hequiv : ∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData M true tbl (Dns.rdataFormat kind.val cls.val) s rend →
        match d with
        | .ok (_, tbl') => s + (0#u8 : U8).val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames M (compBool .Allowed) rend (1#u8 : U8).val (s + (0#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              (p ≠ rend ∧ (Dns.octet M p < 128 →
                4 ≤ rend - p ∧ rend - p ≤ 16 ∧ Dns.octet M (rend - 1) ≠ 0 ∧ Dns.octet M (p + 3) / 2 % 2 = 1))
        | .error _ => ¬ (s + (0#u8 : U8).val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames M (compBool .Allowed) rend (1#u8 : U8).val (s + (0#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              (p ≠ rend ∧ (Dns.octet M p < 128 →
                4 ≤ rend - p ∧ rend - p ≤ 16 ∧ Dns.octet M (rend - 1) ≠ 0 ∧ Dns.octet M (p + 3) / 2 % 2 = 1))))
  | nsec
      (hlay : dns_message.rdata_layout kind cls = ok (some ⟨0#u8, 1#u8, .Bitmaps, .Refused⟩))
      (hequiv : ∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData M true tbl (Dns.rdataFormat kind.val cls.val) s rend →
        match d with
        | .ok (_, tbl') => s + (0#u8 : U8).val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames M (compBool .Refused) rend (1#u8 : U8).val (s + (0#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              (p ≠ rend ∧ Dns.typeBitmaps M rend p = true)
        | .error _ => ¬ (s + (0#u8 : U8).val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames M (compBool .Refused) rend (1#u8 : U8).val (s + (0#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              (p ≠ rend ∧ Dns.typeBitmaps M rend p = true)))
  | svcb
      (hlay : dns_message.rdata_layout kind cls = ok (some ⟨2#u8, 1#u8, .SvcParams, .Refused⟩))
      (hequiv : ∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData M true tbl (Dns.rdataFormat kind.val cls.val) s rend →
        match d with
        | .ok (_, tbl') => s + (2#u8 : U8).val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames M (compBool .Refused) rend (1#u8 : U8).val (s + (2#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              Dns.svcParams M rend p = true
        | .error _ => ¬ (s + (2#u8 : U8).val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames M (compBool .Refused) rend (1#u8 : U8).val (s + (2#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              Dns.svcParams M rend p = true))
  | tsig
      (hlay : dns_message.rdata_layout kind cls = ok (some ⟨0#u8, 1#u8, .Tsig, .Refused⟩))
      (hequiv : ∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData M true tbl (Dns.rdataFormat kind.val cls.val) s rend →
        match d with
        | .ok (_, tbl') => s + (0#u8 : U8).val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames M (compBool .Refused) rend (1#u8 : U8).val (s + (0#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              (p + 10 ≤ rend ∧
                p + 10 + Dns.be16 M (p + 8) + 6 ≤ rend ∧
                p + 10 + Dns.be16 M (p + 8) + 6 + Dns.be16 M (p + 10 + Dns.be16 M (p + 8) + 4) = rend)
        | .error _ => ¬ (s + (0#u8 : U8).val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames M (compBool .Refused) rend (1#u8 : U8).val (s + (0#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              (p + 10 ≤ rend ∧
                p + 10 + Dns.be16 M (p + 8) + 6 ≤ rend ∧
                p + 10 + Dns.be16 M (p + 8) + 6 + Dns.be16 M (p + 10 + Dns.be16 M (p + 8) + 4) = rend)))
  | caa
      (hlay : dns_message.rdata_layout kind cls = ok (some ⟨0#u8, 0#u8, .Caa, .Refused⟩))
      (hequiv : ∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData M true tbl (Dns.rdataFormat kind.val cls.val) s rend →
        match d with
        | .ok (_, tbl') => s + (0#u8 : U8).val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames M (compBool .Refused) rend (0#u8 : U8).val (s + (0#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              (p + 2 ≤ rend ∧ Dns.octet M (p + 1) ≠ 0 ∧ p + (2 + Dns.octet M (p + 1)) ≤ rend ∧
                (Dns.slice M (p + 2) (Dns.octet M (p + 1))).all (fun b =>
                  (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
                  (97 ≤ b.toNat && b.toNat ≤ 122)) = true)
        | .error _ => ¬ (s + (0#u8 : U8).val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames M (compBool .Refused) rend (0#u8 : U8).val (s + (0#u8 : U8).val) tbl = .ok (ns, p, tbl') ∧
              (p + 2 ≤ rend ∧ Dns.octet M (p + 1) ≠ 0 ∧ p + (2 + Dns.octet M (p + 1)) ≤ rend ∧
                (Dns.slice M (p + 2) (Dns.octet M (p + 1))).all (fun b =>
                  (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
                  (97 ≤ b.toNat && b.toNat ≤ 122)) = true)))

theorem rdata_spec_oneName (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat)
    (kind cls : U16) (fmt : Dns.RDataFormat) (mk : Dns.Name → Dns.RData)
    (hsle : s ≤ rend)
    (hfmt : Dns.rdataFormat kind.val cls.val = fmt)
    (hlay : dns_message.rdata_layout kind cls = ok (some ⟨0#u8, 1#u8, .Fixed 0#u8, .Allowed⟩))
    (hdec : Dns.decodeRData M true tbl fmt s rend =
      (do let (n, p, tbl') ← Dns.decodeName M tbl rend s; Dns.expectEnd p rend; pure (mk n, tbl'))) :
    RDataKindSpec M tbl s rend kind cls := by
  refine .fixed 0#u8 1#u8 0#u8 .Allowed hlay (by decide) (fun d hd => ?_)
  rw [hd, hfmt, hdec, decodeRData_oneName_eq]
  cases hdn : Dns.decodeRDataNames M true rend 1 s tbl with
  | error _ => simp [hdn, compBool]
  | ok r =>
    obtain ⟨ns, p, tbl'⟩ := r
    have hlen1 : ns.length = 1 := by
      simp only [Dns.decodeRDataNames, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hdn
      cases hq : Dns.decodeName M tbl rend s with
      | error _ => rw [hq] at hdn; cases hdn
      | ok v =>
        obtain ⟨v0, v1, v2⟩ := v
        rw [hq] at hdn; simp only [Except.ok.injEq, Prod.mk.injEq] at hdn
        rw [← hdn.1]; rfl
    rcases ns with _ | ⟨n0, _ | _⟩ <;> simp at hlen1
    by_cases hpe : p = rend <;> simp [hpe, hdn, compBool, hsle]

theorem rdata_spec_ext_fixed0 (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat)
    (kind cls : U16) (fmt : Dns.RDataFormat) (sk lf : U8) (c : dns_message.Compressed)
    (hfmt : Dns.rdataFormat kind.val cls.val = fmt)
    (hlay : dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, .Fixed 0#u8, c⟩)) (hsk18 : sk.val ≤ 18)
    (hdec : Dns.decodeRData M true tbl fmt s rend = Dns.decodeExtension M true tbl fmt s rend)
    (hexp : Dns.decodeExtension M true tbl fmt s rend =
      (if s + sk.val > rend then .error .rdataLengthMismatch else
       match Dns.decodeRDataNames M (compBool c) rend lf.val (s + sk.val) tbl with
       | .error err => .error err
       | .ok (ns, q, tbl') => if q = rend then
           .ok (.fields (Dns.slice M s sk.val) ns (Dns.slice M q (rend - q)), tbl')
         else .error .rdataLengthMismatch)) :
    RDataKindSpec M tbl s rend kind cls := by
  refine .fixed sk lf 0#u8 c hlay hsk18 (fun d hd => ?_)
  rw [hd, hfmt, hdec, hexp]
  by_cases hfit : s + sk.val ≤ rend
  · simp only [show ¬ s + sk.val > rend by omega, hfit, ↓reduceIte, true_and]
    cases hdn : Dns.decodeRDataNames M (compBool c) rend lf.val (s + sk.val) tbl with
    | error _ => simp [hdn]
    | ok r =>
      obtain ⟨ns, q, tbl'⟩ := r
      by_cases hqe : q = rend <;> simp [hqe, hdn]
  · simp [show s + sk.val > rend by omega, hfit]

theorem rdata_spec_ext_rest (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat)
    (kind cls : U16) (fmt : Dns.RDataFormat) (sk lf : U8) (c : dns_message.Compressed)
    (hfmt : Dns.rdataFormat kind.val cls.val = fmt)
    (hlay : dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, .Rest, c⟩)) (hsk18 : sk.val ≤ 18)
    (hdec : Dns.decodeRData M true tbl fmt s rend = Dns.decodeExtension M true tbl fmt s rend)
    (hexp : Dns.decodeExtension M true tbl fmt s rend =
      (if s + sk.val > rend then .error .rdataLengthMismatch else
       match Dns.decodeRDataNames M (compBool c) rend lf.val (s + sk.val) tbl with
       | .error err => .error err
       | .ok (ns, q, tbl') =>
           .ok (.fields (Dns.slice M s sk.val) ns (Dns.slice M q (rend - q)), tbl'))) :
    RDataKindSpec M tbl s rend kind cls := by
  refine .rest sk lf c hlay hsk18 (fun d hd => ?_)
  rw [hd, hfmt, hdec, hexp]
  by_cases hfit : s + sk.val ≤ rend
  · simp only [show ¬ s + sk.val > rend by omega, hfit, ↓reduceIte, true_and]
    cases hdn : Dns.decodeRDataNames M (compBool c) rend lf.val (s + sk.val) tbl with
    | error _ => simp [hdn]
    | ok r => obtain ⟨ns, q, tbl'⟩ := r; simp [hdn]
  · simp [show s + sk.val > rend by omega, hfit]

theorem rdata_layout_250 (cls : U16) :
    dns_message.rdata_layout 250#u16 cls = ok (some ⟨0#u8, 1#u8, .Tsig, .Refused⟩) := by
  rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]

theorem rdata_layout_257 (cls : U16) :
    dns_message.rdata_layout 257#u16 cls = ok (some ⟨0#u8, 0#u8, .Caa, .Refused⟩) := by
  rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]

theorem rdataFormat_opaque_of_other (kind cls : U16)
    (hnot13 : kind ≠ 13#u16) (hnot16 : kind ≠ 16#u16)
    (hA : ¬ (cls = 1#u16 ∧ kind = 1#u16))
    (hAAAA : ¬ (cls = 1#u16 ∧ kind = 28#u16))
    (hWKS : ¬ (cls = 1#u16 ∧ kind = 11#u16))
    (hA6 : ¬ (cls = 1#u16 ∧ kind = 38#u16))
    (hNAPTR : kind ≠ 35#u16)
    (h2 : kind ≠ 2#u16) (h3 : kind ≠ 3#u16) (h4 : kind ≠ 4#u16) (h5 : kind ≠ 5#u16)
    (h6 : kind ≠ 6#u16) (h7 : kind ≠ 7#u16) (h8 : kind ≠ 8#u16) (h9 : kind ≠ 9#u16)
    (h12 : kind ≠ 12#u16) (h14 : kind ≠ 14#u16) (h15 : kind ≠ 15#u16) (h17 : kind ≠ 17#u16)
    (h18 : kind ≠ 18#u16) (h21 : kind ≠ 21#u16) (h24 : kind ≠ 24#u16)
    (h25 : kind ≠ 25#u16) (h48 : kind ≠ 48#u16) (h60 : kind ≠ 60#u16)
    (h43 : kind ≠ 43#u16) (h59 : kind ≠ 59#u16)
    (h30 : kind ≠ 30#u16) (h39 : kind ≠ 39#u16) (h46 : kind ≠ 46#u16) (h47 : kind ≠ 47#u16)
    (h250 : kind ≠ 250#u16) (h257 : kind ≠ 257#u16)
    (h26 : ¬ (kind = 26#u16 ∧ cls = 1#u16))
    (h33 : ¬ (kind = 33#u16 ∧ cls = 1#u16))
    (h36 : ¬ (kind = 36#u16 ∧ cls = 1#u16))
    (h64 : ¬ (kind = 64#u16 ∧ cls = 1#u16))
    (h65 : ¬ (kind = 65#u16 ∧ cls = 1#u16)) :
    Dns.rdataFormat kind.val cls.val = .null ∨ Dns.rdataFormat kind.val cls.val = .unknown := by
  have hv : ∀ (n : Nat) (u : U16), u.val = n → kind ≠ u → kind.val ≠ n :=
    fun n u hu hne h => hne (UScalar.eq_of_val_eq (h.trans hu.symm))
  have hcv : cls.val = 1 → cls = 1#u16 := fun h => UScalar.eq_of_val_eq h
  have h2' : kind.val ≠ 2 := hv 2 2#u16 rfl h2
  have h3' : kind.val ≠ 3 := hv 3 3#u16 rfl h3
  have h4' : kind.val ≠ 4 := hv 4 4#u16 rfl h4
  have h5' : kind.val ≠ 5 := hv 5 5#u16 rfl h5
  have h6' : kind.val ≠ 6 := hv 6 6#u16 rfl h6
  have h7' : kind.val ≠ 7 := hv 7 7#u16 rfl h7
  have h8' : kind.val ≠ 8 := hv 8 8#u16 rfl h8
  have h9' : kind.val ≠ 9 := hv 9 9#u16 rfl h9
  have h12' : kind.val ≠ 12 := hv 12 12#u16 rfl h12
  have h13' : kind.val ≠ 13 := hv 13 13#u16 rfl hnot13
  have h14' : kind.val ≠ 14 := hv 14 14#u16 rfl h14
  have h15' : kind.val ≠ 15 := hv 15 15#u16 rfl h15
  have h16' : kind.val ≠ 16 := hv 16 16#u16 rfl hnot16
  have h17' : kind.val ≠ 17 := hv 17 17#u16 rfl h17
  have h18' : kind.val ≠ 18 := hv 18 18#u16 rfl h18
  have h21' : kind.val ≠ 21 := hv 21 21#u16 rfl h21
  have h24' : kind.val ≠ 24 := hv 24 24#u16 rfl h24
  have h25' : kind.val ≠ 25 := hv 25 25#u16 rfl h25
  have h48' : kind.val ≠ 48 := hv 48 48#u16 rfl h48
  have h60' : kind.val ≠ 60 := hv 60 60#u16 rfl h60
  have h30' : kind.val ≠ 30 := hv 30 30#u16 rfl h30
  have h35' : kind.val ≠ 35 := hv 35 35#u16 rfl hNAPTR
  have h39' : kind.val ≠ 39 := hv 39 39#u16 rfl h39
  have h43' : kind.val ≠ 43 := hv 43 43#u16 rfl h43
  have h59' : kind.val ≠ 59 := hv 59 59#u16 rfl h59
  have h46' : kind.val ≠ 46 := hv 46 46#u16 rfl h46
  have h47' : kind.val ≠ 47 := hv 47 47#u16 rfl h47
  have h250' : kind.val ≠ 250 := hv 250 250#u16 rfl h250
  have h257' : kind.val ≠ 257 := hv 257 257#u16 rfl h257
  unfold Dns.rdataFormat
  simp only [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
    Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
    Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt,
    Dns.RRType.aaaa, Dns.RRClass.inet,
    h2', h3', h4', h5', h6', h7', h8', h9', h12', h13', h14', h15', h16', h17', h18', h21',
    h24', h25', h48', h60', h30', h35', h39', h43', h59', h46', h47', h250', h257',
    or_self, ↓reduceIte]
  by_cases hc1 : cls = 1#u16
  · have h1' : kind.val ≠ 1 := hv 1 1#u16 rfl (fun h => hA ⟨hc1, h⟩)
    have h11' : kind.val ≠ 11 := hv 11 11#u16 rfl (fun h => hWKS ⟨hc1, h⟩)
    have h26' : kind.val ≠ 26 := hv 26 26#u16 rfl (fun h => h26 ⟨h, hc1⟩)
    have h28' : kind.val ≠ 28 := hv 28 28#u16 rfl (fun h => hAAAA ⟨hc1, h⟩)
    have h33' : kind.val ≠ 33 := hv 33 33#u16 rfl (fun h => h33 ⟨h, hc1⟩)
    have h36' : kind.val ≠ 36 := hv 36 36#u16 rfl (fun h => h36 ⟨h, hc1⟩)
    have h38' : kind.val ≠ 38 := hv 38 38#u16 rfl (fun h => hA6 ⟨hc1, h⟩)
    have h64' : kind.val ≠ 64 := hv 64 64#u16 rfl (fun h => h64 ⟨h, hc1⟩)
    have h65' : kind.val ≠ 65 := hv 65 65#u16 rfl (fun h => h65 ⟨h, hc1⟩)
    simp only [h1', h11', h26', h28', h33', h36', h38', h64', h65', or_self, ↓reduceIte]
    by_cases h10 : kind.val = 10 <;> simp [h10]
  · have hcv' : cls.val ≠ 1 := fun h => hc1 (hcv h)
    simp only [hcv', ↓reduceIte]
    by_cases h1 : kind.val = 1
    · simp [h1]
    simp only [h1, ↓reduceIte]
    by_cases h10 : kind.val = 10
    · simp [h10]
    simp only [h10, ↓reduceIte]
    by_cases h11 : kind.val = 11
    · simp [h11]
    simp only [h11, ↓reduceIte]
    by_cases h26' : kind.val = 26
    · simp [h26']
    simp only [h26', ↓reduceIte]
    by_cases h28' : kind.val = 28
    · simp [h28']
    simp only [h28', ↓reduceIte]
    by_cases h33' : kind.val = 33
    · simp [h33']
    simp only [h33', ↓reduceIte]
    by_cases h36' : kind.val = 36
    · simp [h36']
    simp only [h36', ↓reduceIte]
    by_cases h38' : kind.val = 38
    · simp [h38']
    simp only [h38', ↓reduceIte]
    by_cases h645 : kind.val = 64 ∨ kind.val = 65 <;> simp [h645]

theorem rdata_layout_none (kind cls : U16)
    (h2 : kind ≠ 2#u16) (h3 : kind ≠ 3#u16) (h4 : kind ≠ 4#u16) (h5 : kind ≠ 5#u16)
    (h6 : kind ≠ 6#u16) (h7 : kind ≠ 7#u16) (h8 : kind ≠ 8#u16) (h9 : kind ≠ 9#u16)
    (h12 : kind ≠ 12#u16) (h14 : kind ≠ 14#u16) (h15 : kind ≠ 15#u16) (h17 : kind ≠ 17#u16)
    (h18 : kind ≠ 18#u16) (h21 : kind ≠ 21#u16) (h24 : kind ≠ 24#u16)
    (h25 : kind ≠ 25#u16) (h48 : kind ≠ 48#u16) (h60 : kind ≠ 60#u16)
    (h43 : kind ≠ 43#u16) (h59 : kind ≠ 59#u16)
    (h30 : kind ≠ 30#u16) (h39 : kind ≠ 39#u16) (h46 : kind ≠ 46#u16) (h47 : kind ≠ 47#u16)
    (h250 : kind ≠ 250#u16) (h257 : kind ≠ 257#u16)
    (h26 : ¬ (kind = 26#u16 ∧ cls = 1#u16))
    (h33 : ¬ (kind = 33#u16 ∧ cls = 1#u16))
    (h36 : ¬ (kind = 36#u16 ∧ cls = 1#u16))
    (h64 : ¬ (kind = 64#u16 ∧ cls = 1#u16))
    (h65 : ¬ (kind = 65#u16 ∧ cls = 1#u16)) :
    dns_message.rdata_layout kind cls = ok none := by
  rw [DnsChars.rdata_layout_eq]
  simp only [DnsChars.rdataLayoutSpec, h2, h3, h4, h5, h6, h7, h8, h9, h12, h14, h15, h17, h18,
    h21, h24, h25, h48, h60, h43, h59, h30, h39, h46, h47, h250, h257, h26, h33, h36,
    or_self, ↓reduceIte]
  have h645 : ¬ ((kind = 64#u16 ∨ kind = 65#u16) ∧ cls = 1#u16) := by
    rintro ⟨h | h, hc⟩
    · exact h64 ⟨h, hc⟩
    · exact h65 ⟨h, hc⟩
  simp [h645]

theorem rdata_spec_soa (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat) (cls : U16) (hsle : s ≤ rend) :
    RDataKindSpec M tbl s rend 6#u16 cls := by
  have hfmt : Dns.rdataFormat (6#u16).val cls.val = .soa := by
    simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa]
  refine .fixed 0#u8 2#u8 20#u8 .Allowed (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) (by decide) (fun d hd => ?_)
  rw [hd, hfmt]
  have hdec : Dns.decodeRData M true tbl .soa s rend =
      (do let (mn, p, tbl') ← Dns.decodeName M tbl rend s
          let (rn, p, tbl') ← Dns.decodeName M tbl' rend p
          Dns.expectEnd (p + 20) rend
          pure (.soa mn rn (Dns.bits 32 (Dns.be32 M p)) (Dns.bits 32 (Dns.be32 M (p + 4)))
            (Dns.bits 32 (Dns.be32 M (p + 8))) (Dns.bits 32 (Dns.be32 M (p + 12)))
            (Dns.bits 32 (Dns.be32 M (p + 16))), tbl')) := rfl
  have heq := decodeRData_twoNames_eq M tbl s rend 20
    (fun mn rn p => .soa mn rn (Dns.bits 32 (Dns.be32 M p)) (Dns.bits 32 (Dns.be32 M (p + 4)))
      (Dns.bits 32 (Dns.be32 M (p + 8))) (Dns.bits 32 (Dns.be32 M (p + 12)))
      (Dns.bits 32 (Dns.be32 M (p + 16))))
  rw [hdec, heq]
  cases hdn : Dns.decodeRDataNames M true rend 2 s tbl with
  | error _ => simp [hdn, compBool]
  | ok r =>
    obtain ⟨ns, p, tbl'⟩ := r
    have hlen2 : ns.length = 2 := by
      simp only [Dns.decodeRDataNames, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hdn
      cases h1 : Dns.decodeName M tbl rend s with
      | error _ => rw [h1] at hdn; cases hdn
      | ok v1 =>
        obtain ⟨n1, p1, t1⟩ := v1
        rw [h1] at hdn; dsimp only at hdn
        cases h2 : Dns.decodeName M t1 rend p1 with
        | error _ => rw [h2] at hdn; cases hdn
        | ok v2 =>
          obtain ⟨n2, p2, t2⟩ := v2
          rw [h2] at hdn; simp only [Except.ok.injEq, Prod.mk.injEq] at hdn
          rw [← hdn.1]; rfl
    rcases ns with _ | ⟨n0, _ | ⟨n1, _ | _⟩⟩ <;> simp at hlen2
    by_cases hpe : p + 20 = rend <;> simp [hpe, hdn, compBool, hsle]

theorem rdata_spec_minfo (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat) (cls : U16) (hsle : s ≤ rend) :
    RDataKindSpec M tbl s rend 14#u16 cls := by
  have hfmt : Dns.rdataFormat (14#u16).val cls.val = .minfo := by
    simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
      Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
      Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo]
  refine .fixed 0#u8 2#u8 0#u8 .Allowed (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) (by decide) (fun d hd => ?_)
  rw [hd, hfmt]
  have hdec : Dns.decodeRData M true tbl .minfo s rend =
      (do let (a, p, tbl') ← Dns.decodeName M tbl rend s
          let (b, p, tbl') ← Dns.decodeName M tbl' rend p
          Dns.expectEnd p rend
          pure (.minfo a b, tbl')) := rfl
  have heq := decodeRData_twoNames_eq M tbl s rend 0 (fun a b _ => .minfo a b)
  simp only [Nat.add_zero] at heq
  rw [hdec, heq]
  cases hdn : Dns.decodeRDataNames M true rend 2 s tbl with
  | error _ => simp [hdn, compBool]
  | ok r =>
    obtain ⟨ns, p, tbl'⟩ := r
    have hlen2 : ns.length = 2 := by
      simp only [Dns.decodeRDataNames, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hdn
      cases h1 : Dns.decodeName M tbl rend s with
      | error _ => rw [h1] at hdn; cases hdn
      | ok v1 =>
        obtain ⟨n1, p1, t1⟩ := v1
        rw [h1] at hdn; dsimp only at hdn
        cases h2 : Dns.decodeName M t1 rend p1 with
        | error _ => rw [h2] at hdn; cases hdn
        | ok v2 =>
          obtain ⟨n2, p2, t2⟩ := v2
          rw [h2] at hdn; simp only [Except.ok.injEq, Prod.mk.injEq] at hdn
          rw [← hdn.1]; rfl
    rcases ns with _ | ⟨n0, _ | ⟨n1, _ | _⟩⟩ <;> simp at hlen2
    by_cases hpe : p = rend <;> simp [hpe, hdn, compBool, hsle]

theorem rdata_spec_mx (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat) (cls : U16) :
    RDataKindSpec M tbl s rend 15#u16 cls := by
  have hfmt : Dns.rdataFormat (15#u16).val cls.val = .mx := by
    simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
      Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
      Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx]
  refine .fixed 2#u8 1#u8 0#u8 .Allowed (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) (by decide) (fun d hd => ?_)
  rw [hd, hfmt]; simp only [Dns.decodeRData, Bind.bind, Except.bind, pure, Except.pure]
  by_cases hfit : s + 2 ≤ rend
  · simp only [show ¬ s + 2 > rend by omega, hfit, ↓reduceIte, true_and]
    have heq := decodeRData_oneName_eq M tbl (s + 2) rend (fun x => .mx (Dns.bits 16 (Dns.be16 M s)) x)
    simp only [Bind.bind, Except.bind, pure, Except.pure] at heq; rw [heq]
    cases hdn : Dns.decodeRDataNames M true rend 1 (s + 2) tbl with
    | error _ => simp [hdn, compBool]
    | ok r =>
      obtain ⟨ns, p, tbl'⟩ := r
      have hlen1 : ns.length = 1 := by
        simp only [Dns.decodeRDataNames, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hdn
        cases h1 : Dns.decodeName M tbl rend (s + 2) with
        | error _ => rw [h1] at hdn; cases hdn
        | ok v1 =>
          obtain ⟨n1, p1, t1⟩ := v1
          rw [h1] at hdn; simp only [Except.ok.injEq, Prod.mk.injEq] at hdn
          rw [← hdn.1]; rfl
      rcases ns with _ | ⟨n0, _ | _⟩ <;> simp at hlen1
      by_cases hpe : p = rend <;> simp [hpe, hdn, compBool, hfit]
  · simp [show s + 2 > rend by omega, hfit, throw, throwThe, MonadExceptOf.throw]

theorem rdata_spec_nxt (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat) (cls : U16) (hsle : s ≤ rend) :
    RDataKindSpec M tbl s rend 30#u16 cls := by
  have hfmt : Dns.rdataFormat (30#u16).val cls.val = .nxt := by
    simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
      Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
      Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]
  refine .nxt (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) (fun d hd => ?_)
  rw [hd, hfmt]
  simp only [Dns.decodeRData, Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy,
    Bool.and_true, Bind.bind, Except.bind, pure, Except.pure, show (0#u8 : U8).val = 0 from rfl,
    show (1#u8 : U8).val = 1 from rfl, show ¬ s + 0 > rend by omega,
    show s + 0 ≤ rend by omega, ↓reduceIte, true_and, compBool]
  cases hdn : Dns.decodeRDataNames M true rend 1 (s + 0) tbl with
  | error _ => simp [hdn]
  | ok r =>
    obtain ⟨ns, p, tbl'⟩ := r
    by_cases hpe : p = rend
    · simp [hpe, hdn, throw, throwThe, MonadExceptOf.throw]
    · simp only [hpe, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      by_cases h128 : Dns.octet M p < 128
      · simp only [h128, ↓reduceIte, forall_const]
        by_cases hbad : rend - p < 4 ∨ rend - p > 16 ∨ Dns.octet M (rend - 1) = 0 ∨ Dns.octet M (p + 3) / 2 % 2 ≠ 1
        · simp only [hbad, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
          rintro ⟨ns', p', tbl'', hdn', hcond⟩
          obtain ⟨-, rfl, -⟩ := hdn'; omega
        · simp only [hbad, ↓reduceIte]
          exact ⟨ns, p, rfl, by omega⟩
      · simp [h128, hpe]

theorem rdata_spec_nsec (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat) (cls : U16) (hsle : s ≤ rend) :
    RDataKindSpec M tbl s rend 47#u16 cls := by
  have hfmt : Dns.rdataFormat (47#u16).val cls.val = .nsec := by
    simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
      Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
      Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]
  refine .nsec (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) (fun d hd => ?_)
  rw [hd, hfmt]
  simp only [Dns.decodeRData, Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy,
    Bool.and_false, Bind.bind, Except.bind, pure, Except.pure, show (0#u8 : U8).val = 0 from rfl,
    show (1#u8 : U8).val = 1 from rfl, show ¬ s + 0 > rend by omega,
    show s + 0 ≤ rend by omega, ↓reduceIte, true_and, compBool]
  cases hdn : Dns.decodeRDataNames M false rend 1 (s + 0) tbl with
  | error _ => simp [hdn]
  | ok r =>
    obtain ⟨ns, p, tbl'⟩ := r
    by_cases hbad : p = rend ∨ (!Dns.typeBitmaps M rend p) = true
    · simp only [hbad, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
      rintro ⟨ns', p', tbl'', hdn', hne, hbm⟩
      obtain ⟨-, rfl, -⟩ := hdn'
      rcases hbad with rfl | hbm'
      · exact hne rfl
      · rw [hbm] at hbm'; cases hbm'
    · simp only [hbad, ↓reduceIte]
      have hne : p ≠ rend := fun h => hbad (Or.inl h)
      have hbm : Dns.typeBitmaps M rend p = true := by
        cases hb : Dns.typeBitmaps M rend p
        · exact absurd (Or.inr (by simp [hb])) hbad
        · rfl
      exact ⟨ns, p, rfl, hne, hbm⟩

theorem rdata_spec_svcb (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat)
    (kind : U16) (hk : kind = 64#u16 ∨ kind = 65#u16) :
    RDataKindSpec M tbl s rend kind 1#u16 := by
  have hfmt : Dns.rdataFormat kind.val (1#u16).val = .svcb := by
    rcases hk with rfl | rfl <;>
      simp [Dns.rdataFormat, Dns.RRClass.inet, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf,
        Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null,
        Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt,
        Dns.RRType.aaaa]
  have hlay : dns_message.rdata_layout kind 1#u16 = ok (some ⟨2#u8, 1#u8, .SvcParams, .Refused⟩) := by
    rcases hk with rfl | rfl <;> (rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec])
  refine .svcb hlay (fun d hd => ?_)
  rw [hd, hfmt]
  simp only [Dns.decodeRData, Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy,
    Bool.and_false, Bind.bind, Except.bind, pure, Except.pure, show (2#u8 : U8).val = 2 from rfl,
    show (1#u8 : U8).val = 1 from rfl, compBool]
  by_cases hfit : s + 2 ≤ rend
  · simp only [show ¬ s + 2 > rend by omega, hfit, ↓reduceIte, true_and]
    cases hdn : Dns.decodeRDataNames M false rend 1 (s + 2) tbl with
    | error _ => simp [hdn]
    | ok r =>
      obtain ⟨ns, p, tbl'⟩ := r
      cases hsp : Dns.svcParams M rend p with
      | false => simp [hsp, hdn, throw, throwThe, MonadExceptOf.throw]
      | true => simp [hsp, hdn]
  · simp [show s + 2 > rend by omega, hfit, throw, throwThe, MonadExceptOf.throw]

theorem rdata_spec_tsig (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat) (cls : U16) (hsle : s ≤ rend) :
    RDataKindSpec M tbl s rend 250#u16 cls := by
  have hfmt : Dns.rdataFormat (250#u16).val cls.val = .tsig := by
    simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
      Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
      Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]
  refine .tsig (rdata_layout_250 cls) (fun d hd => ?_)
  rw [hd, hfmt]
  simp only [Dns.decodeRData, Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy,
    Bool.and_false, Bind.bind, Except.bind, pure, Except.pure, show (0#u8 : U8).val = 0 from rfl,
    show (1#u8 : U8).val = 1 from rfl, show ¬ s + 0 > rend by omega,
    show s + 0 ≤ rend by omega, ↓reduceIte, true_and, compBool]
  cases hdn : Dns.decodeRDataNames M false rend 1 (s + 0) tbl with
  | error _ => simp [hdn]
  | ok r =>
    obtain ⟨ns, p, tbl'⟩ := r
    by_cases h10 : p + 10 ≤ rend
    · simp only [show ¬ p + 10 > rend by omega, h10, ↓reduceIte, true_and]
      by_cases h16 : p + 10 + Dns.be16 M (p + 8) + 6 ≤ rend
      · simp only [show ¬ p + 10 + Dns.be16 M (p + 8) + 6 > rend by omega, h16, ↓reduceIte, true_and]
        by_cases heq : p + 10 + Dns.be16 M (p + 8) + 6 +
            Dns.be16 M (p + 10 + Dns.be16 M (p + 8) + 4) = rend
        · simp [Dns.expectEnd, heq, h10, h16, pure, Except.pure]
        · simp only [Dns.expectEnd, heq, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
          rintro ⟨ns', p', tbl'', hdn', -, -, heq'⟩
          obtain ⟨-, rfl, -⟩ := hdn'; exact heq heq'
      · simp only [show p + 10 + Dns.be16 M (p + 8) + 6 > rend by omega, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
        rintro ⟨ns', p', tbl'', hdn', -, h16', -⟩
        obtain ⟨-, rfl, -⟩ := hdn'; exact h16 h16'
    · simp only [show p + 10 > rend by omega, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
      rintro ⟨ns', p', tbl'', hdn', h10', -⟩
      obtain ⟨-, rfl, -⟩ := hdn'; exact h10 h10'

theorem rdata_spec_caa (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat) (cls : U16) (hsle : s ≤ rend) :
    RDataKindSpec M tbl s rend 257#u16 cls := by
  have hfmt : Dns.rdataFormat (257#u16).val cls.val = .caa := by
    simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
      Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
      Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]
  refine .caa (rdata_layout_257 cls) (fun d hd => ?_)
  rw [hd, hfmt]
  simp only [Dns.decodeRData, Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy,
    Bool.and_false, Bind.bind, Except.bind, pure, Except.pure, show (0#u8 : U8).val = 0 from rfl,
    Nat.add_zero, Dns.decodeRDataNames, hsle, true_and, compBool]
  by_cases h2 : s + 2 ≤ rend ∧ Dns.octet M (s + 1) ≠ 0
  · have hnotbad : ¬ (s + 2 > rend ∨ Dns.octet M (s + 1) = 0) := by omega
    simp only [hnotbad, ↓reduceIte]
    simp only [h2.1, h2.2, ne_eq, not_false_eq_true, true_and]
    by_cases hfit : s + (2 + Dns.octet M (s + 1)) ≤ rend
    · simp only [show ¬ s + (2 + Dns.octet M (s + 1)) > rend by omega,
        hfit, ↓reduceIte, Nat.add_sub_cancel_left]
      cases hall : (Dns.slice M (s + 2) (Dns.octet M (s + 1))).all
          (fun b => (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
            (97 ≤ b.toNat && b.toNat ≤ 122)) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
        rintro ⟨ns, p, tbl', heq, -, -, -, hall'⟩
        obtain ⟨-, rfl, -⟩ := heq; rw [hall] at hall'; cases hall'
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨[], s, rfl, h2.1, h2.2, hfit, hall⟩
    · simp only [show s + (2 + Dns.octet M (s + 1)) > rend by omega,
        ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
      rintro ⟨ns, p, tbl', heq, -, -, hfit', -⟩
      obtain ⟨-, rfl, -⟩ := heq; exact hfit hfit'
  · have hbad : s + 2 > rend ∨ Dns.octet M (s + 1) = 0 := by omega
    simp only [hbad, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
    rintro ⟨ns, p, tbl', heq, h2', hnz', -⟩
    obtain ⟨-, rfl, -⟩ := heq; exact h2 ⟨h2', hnz'⟩

theorem rdata_kind_classify (M : Dns.Bytes) (tbl : Dns.Table) (s rend : Nat)
    (kind cls : U16) (hsle : s ≤ rend)
    (hnot13 : kind ≠ 13#u16) (hnot16 : kind ≠ 16#u16)
    (hA : ¬ (cls = 1#u16 ∧ kind = 1#u16))
    (hAAAA : ¬ (cls = 1#u16 ∧ kind = 28#u16))
    (hWKS : ¬ (cls = 1#u16 ∧ kind = 11#u16))
    (hA6 : ¬ (cls = 1#u16 ∧ kind = 38#u16))
    (hNAPTR : kind ≠ 35#u16) :
    RDataKindSpec M tbl s rend kind cls := by
  -- Standard 1-name types: NS(2), MD(3), MF(4), CNAME(5), MB(7), MG(8), MR(9), PTR(12)
  by_cases h2 : kind = 2#u16
  · subst h2; exact rdata_spec_oneName M tbl s rend 2#u16 cls .ns .ns hsle
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns]) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) rfl
  by_cases h3 : kind = 3#u16
  · subst h3; exact rdata_spec_oneName M tbl s rend 3#u16 cls .md .md hsle
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md]) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) rfl
  by_cases h4 : kind = 4#u16
  · subst h4; exact rdata_spec_oneName M tbl s rend 4#u16 cls .mf .mf hsle
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf]) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) rfl
  by_cases h5 : kind = 5#u16
  · subst h5; exact rdata_spec_oneName M tbl s rend 5#u16 cls .cname .cname hsle
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname]) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) rfl
  by_cases h7 : kind = 7#u16
  · subst h7; exact rdata_spec_oneName M tbl s rend 7#u16 cls .mb .mb hsle
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb]) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) rfl
  by_cases h8 : kind = 8#u16
  · subst h8; exact rdata_spec_oneName M tbl s rend 8#u16 cls .mg .mg hsle
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg]) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) rfl
  by_cases h9 : kind = 9#u16
  · subst h9; exact rdata_spec_oneName M tbl s rend 9#u16 cls .mr .mr hsle
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr]) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) rfl
  by_cases h12k : kind = 12#u16
  · subst h12k; exact rdata_spec_oneName M tbl s rend 12#u16 cls .ptr .ptr hsle
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr]) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) rfl
  -- SOA(6), MINFO(14), MX(15)
  by_cases h6 : kind = 6#u16
  · subst h6; exact rdata_spec_soa M tbl s rend cls hsle
  by_cases h14 : kind = 14#u16
  · subst h14; exact rdata_spec_minfo M tbl s rend cls hsle
  by_cases h15 : kind = 15#u16
  · subst h15; exact rdata_spec_mx M tbl s rend cls
  -- Extension fixed-0-tail formats: RP(17), AFSDB(18), RT(21), PX(26,IN), SRV(33,IN), KX(36,IN), DNAME(39)
  by_cases h17 : kind = 17#u16
  · subst h17
    exact rdata_spec_ext_fixed0 M tbl s rend 17#u16 cls .rp 0#u8 2#u8 .Allowed
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt])
      (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) (by decide) rfl (by
        simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_true,
          Bind.bind, Except.bind, pure, Except.pure, Dns.expectEnd, show (0#u8 : U8).val = 0 from rfl,
          show (2#u8 : U8).val = 2 from rfl, compBool, show ¬ s + 0 > rend by omega, ↓reduceIte]
        cases Dns.decodeRDataNames M true rend 2 (s + 0) tbl with
        | error _ => rfl
        | ok r => obtain ⟨ns, q, tbl'⟩ := r; by_cases hq : q = rend <;> simp [hq, throw, throwThe, MonadExceptOf.throw])
  by_cases h18 : kind = 18#u16
  · subst h18
    exact rdata_spec_ext_fixed0 M tbl s rend 18#u16 cls .afsdb 2#u8 1#u8 .Allowed
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt])
      (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) (by decide) rfl (by
        simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_true,
          Bind.bind, Except.bind, pure, Except.pure, Dns.expectEnd, show (2#u8 : U8).val = 2 from rfl,
          show (1#u8 : U8).val = 1 from rfl, compBool]
        by_cases h : s + 2 > rend
        · simp [h, throw, throwThe, MonadExceptOf.throw]
        · simp only [h, ↓reduceIte]
          cases Dns.decodeRDataNames M true rend 1 (s + 2) tbl with
          | error _ => rfl
          | ok r => obtain ⟨ns, q, tbl'⟩ := r; by_cases hq : q = rend <;> simp [hq, throw, throwThe, MonadExceptOf.throw])
  by_cases h21 : kind = 21#u16
  · subst h21
    exact rdata_spec_ext_fixed0 M tbl s rend 21#u16 cls .rt 2#u8 1#u8 .Allowed
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt])
      (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) (by decide) rfl (by
        simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_true,
          Bind.bind, Except.bind, pure, Except.pure, Dns.expectEnd, show (2#u8 : U8).val = 2 from rfl,
          show (1#u8 : U8).val = 1 from rfl, compBool]
        by_cases h : s + 2 > rend
        · simp [h, throw, throwThe, MonadExceptOf.throw]
        · simp only [h, ↓reduceIte]
          cases Dns.decodeRDataNames M true rend 1 (s + 2) tbl with
          | error _ => rfl
          | ok r => obtain ⟨ns, q, tbl'⟩ := r; by_cases hq : q = rend <;> simp [hq, throw, throwThe, MonadExceptOf.throw])
  by_cases h26 : kind = 26#u16 ∧ cls = 1#u16
  · obtain ⟨rfl, rfl⟩ := h26
    exact rdata_spec_ext_fixed0 M tbl s rend 26#u16 1#u16 .px 2#u8 2#u8 .Allowed
      (by simp [Dns.rdataFormat, Dns.RRClass.inet, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt])
      (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) (by decide) rfl (by
        simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_true,
          Bind.bind, Except.bind, pure, Except.pure, Dns.expectEnd, show (2#u8 : U8).val = 2 from rfl, compBool]
        by_cases h : s + 2 > rend
        · simp [h, throw, throwThe, MonadExceptOf.throw]
        · simp only [h, ↓reduceIte]
          cases Dns.decodeRDataNames M true rend 2 (s + 2) tbl with
          | error _ => rfl
          | ok r => obtain ⟨ns, q, tbl'⟩ := r; by_cases hq : q = rend <;> simp [hq, throw, throwThe, MonadExceptOf.throw])
  by_cases h33 : kind = 33#u16 ∧ cls = 1#u16
  · obtain ⟨rfl, rfl⟩ := h33
    exact rdata_spec_ext_fixed0 M tbl s rend 33#u16 1#u16 .srv 6#u8 1#u8 .Allowed
      (by simp [Dns.rdataFormat, Dns.RRClass.inet, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa])
      (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) (by decide) rfl (by
        simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_true,
          Bind.bind, Except.bind, pure, Except.pure, Dns.expectEnd, show (6#u8 : U8).val = 6 from rfl,
          show (1#u8 : U8).val = 1 from rfl, compBool]
        by_cases h : s + 6 > rend
        · simp [h, throw, throwThe, MonadExceptOf.throw]
        · simp only [h, ↓reduceIte]
          cases Dns.decodeRDataNames M true rend 1 (s + 6) tbl with
          | error _ => rfl
          | ok r => obtain ⟨ns, q, tbl'⟩ := r; by_cases hq : q = rend <;> simp [hq, throw, throwThe, MonadExceptOf.throw])
  by_cases h36 : kind = 36#u16 ∧ cls = 1#u16
  · obtain ⟨rfl, rfl⟩ := h36
    exact rdata_spec_ext_fixed0 M tbl s rend 36#u16 1#u16 .kx 2#u8 1#u8 .Refused
      (by simp [Dns.rdataFormat, Dns.RRClass.inet, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa])
      (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) (by decide) rfl (by
        simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_false,
          Bind.bind, Except.bind, pure, Except.pure, Dns.expectEnd, show (2#u8 : U8).val = 2 from rfl,
          show (1#u8 : U8).val = 1 from rfl, compBool]
        by_cases h : s + 2 > rend
        · simp [h, throw, throwThe, MonadExceptOf.throw]
        · simp only [h, ↓reduceIte]
          cases Dns.decodeRDataNames M false rend 1 (s + 2) tbl with
          | error _ => rfl
          | ok r => obtain ⟨ns, q, tbl'⟩ := r; by_cases hq : q = rend <;> simp [hq, throw, throwThe, MonadExceptOf.throw])
  by_cases h39 : kind = 39#u16
  · subst h39
    exact rdata_spec_ext_fixed0 M tbl s rend 39#u16 cls .dname 0#u8 1#u8 .Refused
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa])
      (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) (by decide) rfl (by
        simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_false,
          Bind.bind, Except.bind, pure, Except.pure, Dns.expectEnd, show (0#u8 : U8).val = 0 from rfl,
          show (1#u8 : U8).val = 1 from rfl, compBool, show ¬ s + 0 > rend by omega, ↓reduceIte]
        cases Dns.decodeRDataNames M false rend 1 (s + 0) tbl with
        | error _ => rfl
        | ok r => obtain ⟨ns, q, tbl'⟩ := r; by_cases hq : q = rend <;> simp [hq, throw, throwThe, MonadExceptOf.throw])
  -- Extension Rest-tail formats: SIG(24), KEY(25,48,60), DS(43,59), RRSIG(46)
  by_cases h24 : kind = 24#u16
  · subst h24
    exact rdata_spec_ext_rest M tbl s rend 24#u16 cls .sig 18#u8 1#u8 .Allowed
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt])
      (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) (by decide) rfl (by
        simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_true,
          Bind.bind, Except.bind, pure, Except.pure, show (18#u8 : U8).val = 18 from rfl, show (1#u8 : U8).val = 1 from rfl, compBool]
        by_cases h : s + 18 > rend
        · simp [h, throw, throwThe, MonadExceptOf.throw]
        · simp only [h, ↓reduceIte]
          cases Dns.decodeRDataNames M true rend 1 (s + 18) tbl <;> rfl)
  by_cases h46 : kind = 46#u16
  · subst h46
    exact rdata_spec_ext_rest M tbl s rend 46#u16 cls .rrsig 18#u8 1#u8 .Refused
      (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa])
      (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) (by decide) rfl (by
        simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_false,
          Bind.bind, Except.bind, pure, Except.pure, show (18#u8 : U8).val = 18 from rfl, show (1#u8 : U8).val = 1 from rfl, compBool]
        by_cases h : s + 18 > rend
        · simp [h, throw, throwThe, MonadExceptOf.throw]
        · simp only [h, ↓reduceIte]
          cases Dns.decodeRDataNames M false rend 1 (s + 18) tbl <;> rfl)
  by_cases hkey : kind = 25#u16 ∨ kind = 48#u16 ∨ kind = 60#u16
  · have hfmt : Dns.rdataFormat kind.val cls.val = .key := by
      rcases hkey with rfl | rfl | rfl <;>
        simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]
    have hlay : dns_message.rdata_layout kind cls = ok (some ⟨4#u8, 0#u8, .Rest, .Refused⟩) := by
      rcases hkey with rfl | rfl | rfl <;> (rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec])
    exact rdata_spec_ext_rest M tbl s rend kind cls .key 4#u8 0#u8 .Refused hfmt hlay (by decide) rfl (by
      simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_false,
        Bind.bind, Except.bind, pure, Except.pure, show (4#u8 : U8).val = 4 from rfl, show (0#u8 : U8).val = 0 from rfl, compBool]
      by_cases h : s + 4 > rend
      · simp [h, throw, throwThe, MonadExceptOf.throw]
      · simp [h, Dns.decodeRDataNames, pure, Except.pure])
  by_cases hds : kind = 43#u16 ∨ kind = 59#u16
  · have hfmt : Dns.rdataFormat kind.val cls.val = .ds := by
      rcases hds with rfl | rfl <;>
        simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]
    have hlay : dns_message.rdata_layout kind cls = ok (some ⟨4#u8, 0#u8, .Rest, .Refused⟩) := by
      rcases hds with rfl | rfl <;> (rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec])
    exact rdata_spec_ext_rest M tbl s rend kind cls .ds 4#u8 0#u8 .Refused hfmt hlay (by decide) rfl (by
      simp only [Dns.decodeExtension, Dns.extensionLayout, Dns.RDataFormat.legacy, Bool.and_false,
        Bind.bind, Except.bind, pure, Except.pure, show (4#u8 : U8).val = 4 from rfl, show (0#u8 : U8).val = 0 from rfl, compBool]
      by_cases h : s + 4 > rend
      · simp [h, throw, throwThe, MonadExceptOf.throw]
      · simp [h, Dns.decodeRDataNames, pure, Except.pure])
  -- Specialized tail extension formats: NXT(30), NSEC(47), SVCB(64/65, IN), TSIG(250), CAA(257)
  by_cases h30 : kind = 30#u16
  · subst h30; exact rdata_spec_nxt M tbl s rend cls hsle
  by_cases h47 : kind = 47#u16
  · subst h47; exact rdata_spec_nsec M tbl s rend cls hsle
  by_cases hsvcb : (kind = 64#u16 ∨ kind = 65#u16) ∧ cls = 1#u16
  · obtain ⟨hksv, rfl⟩ := hsvcb; exact rdata_spec_svcb M tbl s rend kind hksv
  by_cases h250 : kind = 250#u16
  · subst h250; exact rdata_spec_tsig M tbl s rend cls hsle
  by_cases h257 : kind = 257#u16
  · subst h257; exact rdata_spec_caa M tbl s rend cls hsle
  -- Catch-all: every remaining `(kind, cls)` is NULL or Unknown (Opaque)!
  have hlay_none : dns_message.rdata_layout kind cls = ok none :=
    rdata_layout_none kind cls h2 h3 h4 h5 h6 h7 h8 h9 h12k h14 h15 h17 h18 h21 h24
      (fun h => hkey (Or.inl h)) (fun h => hkey (Or.inr (Or.inl h))) (fun h => hkey (Or.inr (Or.inr h)))
      (fun h => hds (Or.inl h)) (fun h => hds (Or.inr h)) h30 h39 h46 h47 h250 h257
      h26 h33 h36 (fun h => hsvcb ⟨Or.inl h.1, h.2⟩) (fun h => hsvcb ⟨Or.inr h.1, h.2⟩)
  have hfmt_opq : Dns.rdataFormat kind.val cls.val = .null ∨ Dns.rdataFormat kind.val cls.val = .unknown :=
    rdataFormat_opaque_of_other kind cls hnot13 hnot16 hA hAAAA hWKS hA6 hNAPTR
      h2 h3 h4 h5 h6 h7 h8 h9 h12k h14 h15 h17 h18 h21 h24
      (fun h => hkey (Or.inl h)) (fun h => hkey (Or.inr (Or.inl h))) (fun h => hkey (Or.inr (Or.inr h)))
      (fun h => hds (Or.inl h)) (fun h => hds (Or.inr h)) h30 h39 h46 h47 h250 h257
      h26 h33 h36 (fun h => hsvcb ⟨Or.inl h.1, h.2⟩) (fun h => hsvcb ⟨Or.inr h.1, h.2⟩)
  exact .opaque hlay_none hfmt_opq

end DnsRData
