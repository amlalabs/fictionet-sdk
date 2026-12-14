import DnsRData.Classify

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsRData

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

open DnsData (full rbyte runLoop)


/-- **Complete RDATA / OPT stage theorem for `ReadMessage`.**
From `fixed_done` having just read a record's 10 fixed bytes (`kind`, `cls`, `rdlen`),
running `DataRule::new` and then either `record_done` (when `rdlen = 0`) or `ReadMessage::run`
over the RDATA `[start, rend)` (when `rdlen > 0` and `rend ≤ msg.length`):
- for TYPE 41 (OPT): succeeds iff `Dns.decodeOptions wire(msg) rend start = .ok opts`,
  preserving `lengths` (`tbl`) and advancing `offset` to `rend`.
- for every other TYPE/CLASS: succeeds iff
  `Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) start rend = .ok (rd, tbl')`,
  updating `lengths` to represent `tbl'` and advancing `offset` to `rend`. -/
theorem data_stage_rfc (msg : List U8) (bytes : Slice U8) (rest : List U8)
    (kind cls rdlen : U16) (m : RM) (taken : Usize) (tbl : Dns.Table)
    (rend : Nat) (hrend : rend = m.offset.val + rdlen.val)
    (hrep : TableRep m.lengths tbl) (hprior : Prior tbl m.offset.val) (h12 : 12 ≤ m.offset.val)
    (hE : m.record.data.end.val = rend) (hlim : rend ≤ msg.length) (hmax : rend + 32 ≤ Usize.max)
    (hdrop : bytes.val.drop taken.val = (msg.drop m.offset.val).take rdlen.val ++ rest)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16) (ho : m.out = none) :
    ∃ rNew, dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok rNew ∧
    match rNew with
    | .Err _ =>
      kind ≠ 41#u16 ∧
      ∀ rd tbl', Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend ≠ .ok (rd, tbl')
    | .Ok rule =>
      let mData := { m with stage := .Data, data := rule }
      (rdlen = 0#u16 →
        ∃ res m', dns_message.ReadMessage.record_done mData = ok (res, m') ∧
          if kind = 41#u16 then
            res = .Ok () ∧ (∃ opts, Dns.decodeOptions wire(msg) rend m.offset.val = .ok opts) ∧
            Completed { m with offset := m.record.data.end, lengths := m.lengths } m'
              (.Record (secOf m.section.val) m.record)
          else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') =>
              res = .Ok () ∧ TableRep m.lengths tbl' ∧
              Completed { m with offset := m.record.data.end, lengths := m.lengths } m'
                (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, res = .Err err ∧ m' = mData) ∧
      (rdlen ≠ 0#u16 →
        ∃ t m', runLoop mData bytes taken true = ok (t, m') ∧
          if kind = 41#u16 then
            match Dns.decodeOptions wire(msg) rend m.offset.val with
            | .ok _ =>
              t.val = taken.val + rdlen.val ∧
              Completed { m with offset := m.record.data.end, lengths := m.lengths } m'
                (.Record (secOf m.section.val) m.record)
            | .error _ =>
              ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
                m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed
          else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') =>
              t.val = taken.val + rdlen.val ∧
              ∃ L', TableRep L' tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := L' } m'
                  (.Record (secOf m.section.val) m.record)
            | .error _ =>
              ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
                m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed) := by
  have hlen_val : (core.convert.num.FromUsizeU16.from rdlen).val = rdlen.val :=
    core.convert.num.FromUsizeU16.from_val_eq rdlen
  have hrd_sub : rend - m.offset.val = rdlen.val := by omega
  have hdrop' : bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest := by
    rw [hrd_sub]; exact hdrop
  let y := (msg.drop m.offset.val).take rdlen.val
  have hylen : y.length = rdlen.val := by simp [y]; omega
  have hpost_y : wire(msg).drop m.offset.val = wire(y) ++ wire(msg.drop rend) := by
    simpa [y, hrd_sub] using wire_drop_take_append msg m.offset.val rend (by omega)
  -- Case 1: OPT (kind = 41)
  by_cases hk41 : kind = 41#u16
  · subst hk41
    refine ⟨.Ok (.Options 0#u8 0#u16 0#u16), by simp [dns_message.DataRule.new], ?_, ?_⟩
    · intro h0; subst h0
      have hoff_eq : m.offset = m.record.data.end := UScalar.eq_of_val_eq (by rw [hE, hrend]; rfl)
      obtain ⟨res, m', hrd, hok, -⟩ := record_done_spec { m with stage := .Data, data := .Options 0#u8 0#u16 0#u16 }
        hs1 hs3 hcnt (.Ok ()) rfl
      obtain ⟨rfl, hcomp⟩ := hok rfl
      refine ⟨.Ok (), m', hrd, ?_⟩
      simp only [↓reduceIte]
      exact ⟨trivial, ⟨[], by rw [Dns.decodeOptions]; simp [hrend]⟩, Completed.of_stage_data (by simpa [hoff_eq] using hcomp)⟩
    · intro hnz
      have hpos : 0 < rdlen.val := by
        rcases Nat.eq_zero_or_pos rdlen.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hnz
        · exact h
      obtain ⟨t, m', hrun, hok, herr⟩ := loop_options_from bytes rest y.length
        { m with stage := .Data, data := .Options 0#u8 0#u16 0#u16 } taken y 0#u16 0#u16 rfl
        (by omega) hdrop rfl ho rfl (by simp only; rw [hE, hrend, hylen]) (by simp only; rw [hylen]; omega) hs1 hs3 hcnt
      have hsh := DnsFraming.decodeOptions_shift (wire(msg.take m.offset.val)) wire(y) (wire(msg.drop rend)) 0
      have hjoin : wire(msg.take m.offset.val) ++ wire(y) ++ wire(msg.drop rend) = wire(msg) := by
        rw [List.append_assoc, ← hpost_y, List.map_take, List.take_append_drop]
      simp only [hjoin, List.length_map, List.length_take, Nat.min_eq_left (by omega : m.offset.val ≤ msg.length),
        hylen, Nat.add_zero, ← hrend] at hsh
      refine ⟨t, m', hrun, ?_⟩
      simp only [↓reduceIte, hsh]
      cases hdo : Dns.decodeOptions wire(y) rdlen.val 0 with
      | ok opts =>
        obtain ⟨ht, hcomp⟩ := hok ⟨opts, by simpa [hylen] using hdo⟩
        exact ⟨by rw [ht, hylen], hcomp⟩
      | error _ =>
        exact herr (by rintro ⟨opts, h⟩; rw [hylen, hdo] at h; cases h)
  -- Case 2: TXT (16) and HINFO (13)
  by_cases hkchars : kind = 16#u16 ∨ kind = 13#u16
  · have hnew := DnsChars.new_chars kind cls (core.convert.num.FromUsizeU16.from rdlen) m.offset hkchars
    refine ⟨.Ok (.Characters 0#u8 0#usize (decide (kind = 13#u16))), hnew, ?_, ?_⟩
    · intro h0; subst h0
      have hfin : dns_message.DataRule.finish (.Characters 0#u8 0#usize (decide (kind = 13#u16))) = ok (.Err .Rdata) := by
        rcases hkchars with rfl | rfl <;> simp [dns_message.DataRule.finish]
      obtain ⟨res, m', hrd, -, herr⟩ := record_done_spec
        { m with stage := .Data, data := .Characters 0#u8 0#usize (decide (kind = 13#u16)) }
        hs1 hs3 hcnt (.Err .Rdata) hfin
      refine ⟨res, m', hrd, ?_⟩
      simp only [hk41, ↓reduceIte]
      have hspec_err : ∃ err, Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend = .error err := by
        rcases hkchars with rfl | rfl
        · rw [show (16#u16 : U16).val = 16 from rfl, DnsChars.fmt_txt, hrend]
          exact ⟨.txtWithoutStrings, by simp [Dns.decodeRData, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]⟩
        · rw [show (13#u16 : U16).val = 13 from rfl, DnsChars.fmt_hinfo, hrend]
          exact ⟨.characterStringPastEnd, by simp [Dns.decodeRData, Dns.decodeCharString, Bind.bind, Except.bind]⟩
      obtain ⟨err, herr'⟩ := hspec_err; rw [herr']; exact ⟨.Rdata, herr .Rdata rfl⟩
    · intro hnz
      have hpos : 0 < rdlen.val := by
        rcases Nat.eq_zero_or_pos rdlen.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hnz
        · exact h
      have hchars_rfc : ∃ st, List.foldlM DnsChars.step (.Characters 0#u8 0#usize (decide (kind = 13#u16)), m.lengths, m.labels, m.offset) y = ok st ∧
          (dns_message.DataRule.finish st.1 = ok (.Ok ()) ↔
            ∃ v, Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend = .ok v) := by
        rcases hkchars with rfl | rfl
        · obtain ⟨rule, hrule, st, hf, hiff⟩ := DnsChars.txt_rfc y wire(msg) m.offset.val (wire(msg.drop rend))
            hpost_y cls (core.convert.num.FromUsizeU16.from rdlen) m.offset m.lengths m.labels true tbl
            (by rw [hylen]; omega) (by rw [hylen]; omega)
          rw [hnew, ok.injEq, core.result.Result.Ok.injEq] at hrule; subst hrule
          exact ⟨st, by rw [← DnsChars.step_eq_fun] at hf; exact hf, by rw [hrend, ← hylen]; exact hiff⟩
        · obtain ⟨rule, hrule, st, hf, hiff⟩ := DnsChars.hinfo_rfc y wire(msg) m.offset.val (wire(msg.drop rend))
            hpost_y cls (core.convert.num.FromUsizeU16.from rdlen) m.offset m.lengths m.labels true tbl
            (by rw [hylen]; omega) (by rw [hylen]; omega)
          rw [hnew, ok.injEq, core.result.Result.Ok.injEq] at hrule; subst hrule
          exact ⟨st, by rw [← DnsChars.step_eq_fun] at hf; exact hf, by rw [hrend, ← hylen]; exact hiff⟩
      obtain ⟨st, hfold, hiff⟩ := hchars_rfc
      obtain ⟨t, m', hrun, hok, herr⟩ := loop_chars_exact bytes rest y.length
        { m with stage := .Data, data := .Characters 0#u8 0#usize (decide (kind = 13#u16)) }
        taken y 0#u8 0#usize (decide (kind = 13#u16)) st rfl (by omega) hdrop rfl ho rfl
        (by simp only; rw [hE, hrend, hylen]) (by simp only; rw [hylen]; omega) (by simp; rw [hylen]; omega) hs1 hs3 hcnt hfold
      refine ⟨t, m', hrun, ?_⟩
      simp only [hk41, ↓reduceIte]
      have htbl_keep : ∀ rd tbl', Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend = .ok (rd, tbl') → tbl' = tbl := by
        intro rd tbl' h
        rcases hkchars with rfl | rfl
        · rw [show (16#u16 : U16).val = 16 from rfl, DnsChars.fmt_txt] at h
          simp only [Dns.decodeRData, Bind.bind, Except.bind, pure, Except.pure] at h
          split at h
          · cases h
          · cases hcs : Dns.decodeCharStrings wire(msg) rend m.offset.val with
            | error _ => rw [hcs] at h; cases h
            | ok v => rw [hcs] at h; simp at h; exact h.2.symm
        · rw [show (13#u16 : U16).val = 13 from rfl, DnsChars.fmt_hinfo] at h
          simp only [Dns.decodeRData, Bind.bind, Except.bind, pure, Except.pure] at h
          cases h1 : Dns.decodeCharString wire(msg) rend m.offset.val with
          | error _ => rw [h1] at h; cases h
          | ok v1 =>
            rw [h1] at h; dsimp only at h
            cases h2 : Dns.decodeCharString wire(msg) rend v1.2 with
            | error _ => rw [h2] at h; cases h
            | ok v2 =>
              rw [h2] at h; dsimp only at h
              cases h3 : Dns.expectEnd v2.2 rend with
              | error _ => rw [h3] at h; cases h
              | ok v3 => rw [h3] at h; simp at h; exact h.2.symm
      cases hdr : Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
      | ok r =>
        obtain ⟨rd, tbl'⟩ := r
        have hte := htbl_keep rd tbl' hdr; subst tbl'
        obtain ⟨ht, hcomp⟩ := hok (hiff.mpr ⟨(rd, tbl), hdr⟩)
        exact ⟨by rw [ht, hylen], m.lengths, hrep, hcomp⟩
      | error _ =>
        exact herr (fun h => by obtain ⟨v, hv⟩ := hiff.mp h; rw [hdr] at hv; cases hv)
  -- Helper: `DataRule.new` step when `kind ≠ 41, 13, 16`
  have hnot13 : kind ≠ 13#u16 := fun h => hkchars (Or.inr h)
  have hnot16 : kind ≠ 16#u16 := fun h => hkchars (Or.inl h)
  -- Case 3: Class IN special fixed-length / A6 types (`kind ∈ {1, 28, 11, 38}` and `cls = 1`)
  by_cases hA : cls = 1#u16 ∧ kind = 1#u16
  · obtain ⟨rfl, rfl⟩ := hA
    have hfmt : Dns.rdataFormat (1#u16).val (1#u16).val = .a := by
      simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRClass.inet]
    by_cases h4 : rdlen = 4#u16
    · subst h4
      have hnew : dns_message.DataRule.new 1#u16 1#u16 (core.convert.num.FromUsizeU16.from 4#u16) m.offset = ok (.Ok .Opaque) := by
        rw [dataRule_new_a, ite_eq_left (UScalar.eq_of_val_eq (by rw [hlen_val]; rfl))]
      refine ⟨.Ok .Opaque, hnew, (fun h => by cases h), fun _ => ?_⟩
      obtain ⟨t, m', hrun, hok, -⟩ := loop_opaque { m with stage := .Data, data := .Opaque } bytes taken y rest
        rfl ho rfl hdrop (by rw [hylen]; decide) (by simp only; rw [hE, hrend, hylen]) (by simp only; rw [hylen]; omega) hs1 hs3 hcnt
      obtain ⟨ht, hcomp⟩ := hok trivial
      refine ⟨t, m', hrun, ?_⟩
      simp only [show ¬ (1#u16 : U16) = 41#u16 by decide, ↓reduceIte, hfmt, Dns.decodeRData,
        Dns.expectEnd, hrend, show (4#u16 : U16).val = 4 from rfl, Bind.bind, Except.bind, pure, Except.pure]
      exact ⟨by rw [ht, hylen]; rfl, m.lengths, hrep, hcomp⟩
    · have hne4 : core.convert.num.FromUsizeU16.from rdlen ≠ 4#usize := fun h => h4 (UScalar.eq_of_val_eq (by
        have := congrArg UScalar.val h; rw [hlen_val] at this; exact this))
      have hnew : dns_message.DataRule.new 1#u16 1#u16 (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok (.Err .Rdata) := by
        rw [dataRule_new_a, ite_eq_right hne4]
      refine ⟨.Err .Rdata, hnew, by decide, fun rd tbl' h => ?_⟩
      rw [hfmt] at h
      have hne : m.offset.val + 4 ≠ rend := fun he => h4 (UScalar.eq_of_val_eq (show rdlen.val = 4 by omega))
      simp [Dns.decodeRData, Dns.expectEnd, hne, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  by_cases hAAAA : cls = 1#u16 ∧ kind = 28#u16
  · obtain ⟨rfl, rfl⟩ := hAAAA
    have hfmt : Dns.rdataFormat (28#u16).val (1#u16).val = .aaaa := by
      simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
        Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
        Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    by_cases h16 : rdlen = 16#u16
    · subst h16
      have hnew : dns_message.DataRule.new 28#u16 1#u16 (core.convert.num.FromUsizeU16.from 16#u16) m.offset = ok (.Ok .Opaque) := by
        rw [dataRule_new_aaaa, ite_eq_left (UScalar.eq_of_val_eq (by rw [hlen_val]; rfl))]
      refine ⟨.Ok .Opaque, hnew, (fun h => by cases h), fun _ => ?_⟩
      obtain ⟨t, m', hrun, hok, -⟩ := loop_opaque { m with stage := .Data, data := .Opaque } bytes taken y rest
        rfl ho rfl hdrop (by rw [hylen]; decide) (by simp only; rw [hE, hrend, hylen]) (by simp only; rw [hylen]; omega) hs1 hs3 hcnt
      obtain ⟨ht, hcomp⟩ := hok trivial
      refine ⟨t, m', hrun, ?_⟩
      simp only [show ¬ (28#u16 : U16) = 41#u16 by decide, ↓reduceIte, hfmt, Dns.decodeRData,
        Dns.expectEnd, hrend, show (16#u16 : U16).val = 16 from rfl, Bind.bind, Except.bind, pure, Except.pure]
      exact ⟨by rw [ht, hylen]; rfl, m.lengths, hrep, hcomp⟩
    · have hne16 : core.convert.num.FromUsizeU16.from rdlen ≠ 16#usize := fun h => h16 (UScalar.eq_of_val_eq (by
        have := congrArg UScalar.val h; rw [hlen_val] at this; exact this))
      have hnew : dns_message.DataRule.new 28#u16 1#u16 (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok (.Err .Rdata) := by
        rw [dataRule_new_aaaa, ite_eq_right hne16]
      refine ⟨.Err .Rdata, hnew, by decide, fun rd tbl' h => ?_⟩
      rw [hfmt] at h
      have hne : m.offset.val + 16 ≠ rend := fun he => h16 (UScalar.eq_of_val_eq (show rdlen.val = 16 by omega))
      simp [Dns.decodeRData, Dns.expectEnd, hne, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  by_cases hWKS : cls = 1#u16 ∧ kind = 11#u16
  · obtain ⟨rfl, rfl⟩ := hWKS
    have hfmt : Dns.rdataFormat (11#u16).val (1#u16).val = .wks := by
      simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
        Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRClass.inet]
    by_cases h5 : 5 ≤ rdlen.val
    · have hnlt5 : ¬ (core.convert.num.FromUsizeU16.from rdlen < 5#usize) := by
        simp [UScalar.lt_equiv, hlen_val]; omega
      have hnew : dns_message.DataRule.new 11#u16 1#u16 (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok (.Ok .Opaque) := by
        rw [dataRule_new_wks, ite_eq_right hnlt5]
      refine ⟨.Ok .Opaque, hnew, (fun h => by subst h; simp at h5), fun _ => ?_⟩
      obtain ⟨t, m', hrun, hok, -⟩ := loop_opaque { m with stage := .Data, data := .Opaque } bytes taken y rest
        rfl ho rfl hdrop (by omega) (by simp only; rw [hE, hrend, hylen]) (by simp only; rw [hylen]; omega) hs1 hs3 hcnt
      obtain ⟨ht, hcomp⟩ := hok trivial
      refine ⟨t, m', hrun, ?_⟩
      simp only [show ¬ (11#u16 : U16) = 41#u16 by decide, ↓reduceIte, hfmt, Dns.decodeRData,
        show ¬ m.offset.val + 5 > rend by omega, pure, Except.pure]
      exact ⟨by rw [ht, hylen], m.lengths, hrep, hcomp⟩
    · have hlt5 : core.convert.num.FromUsizeU16.from rdlen < 5#usize := by
        simp [UScalar.lt_equiv, hlen_val]; omega
      have hnew : dns_message.DataRule.new 11#u16 1#u16 (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok (.Err .Rdata) := by
        rw [dataRule_new_wks, ite_eq_left hlt5]
      refine ⟨.Err .Rdata, hnew, by decide, fun rd tbl' h => ?_⟩
      rw [hfmt] at h
      simp [Dns.decodeRData, show m.offset.val + 5 > rend by omega, throw, throwThe, MonadExceptOf.throw] at h
  by_cases hA6 : cls = 1#u16 ∧ kind = 38#u16
  · obtain ⟨rfl, rfl⟩ := hA6
    have hfmt : Dns.rdataFormat (38#u16).val (1#u16).val = .a6 := by
      simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
        Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
        Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    have hnew : dns_message.DataRule.new 38#u16 1#u16 (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok (.Ok .A6) :=
      dataRule_new_a6 _ _
    refine ⟨.Ok .A6, hnew, ?_, ?_⟩
    · intro h0; subst h0
      obtain ⟨res, m', hrd, -, herr⟩ := record_done_spec { m with stage := .Data, data := .A6 }
        hs1 hs3 hcnt (.Err .Rdata) rfl
      refine ⟨res, m', hrd, ?_⟩
      simp only [show ¬ (38#u16 : U16) = 41#u16 by decide, ↓reduceIte, hfmt, Dns.decodeRData,
        Dns.decodeExtension, Dns.extensionLayout, hrend, show (0#u16 : U16).val = 0 from rfl,
        Nat.add_zero, true_or, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
      exact ⟨.Rdata, herr .Rdata rfl⟩
    · intro hnz
      have hpos : 0 < rdlen.val := by
        rcases Nat.eq_zero_or_pos rdlen.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hnz
        · exact h
      obtain ⟨t, m', hrun, hout⟩ := loop_a6 msg bytes rest rend { m with stage := .Data, data := .A6 }
        taken tbl rfl ho rfl hrep hprior h12 hE (by simp only; omega) hlim hmax hdrop' hs1 hs3 hcnt
      refine ⟨t, m', hrun, ?_⟩
      simp only [show ¬ (38#u16 : U16) = 41#u16 by decide, ↓reduceIte, hfmt, Dns.decodeRData]
      rw [hrd_sub] at hout; exact hout
  -- Case 4: NAPTR (35, any class)
  by_cases hNAPTR : kind = 35#u16
  · subst hNAPTR
    have hfmt : Dns.rdataFormat (35#u16).val cls.val = .naptr := by
      simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
        Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
        Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]
    have hnew : dns_message.DataRule.new 35#u16 cls (core.convert.num.FromUsizeU16.from rdlen) m.offset =
        ok (.Ok (.Naptr 4#u8 0#u8 0#u8)) :=
      dataRule_new_naptr cls _ _
    refine ⟨.Ok (.Naptr 4#u8 0#u8 0#u8), hnew, ?_, ?_⟩
    · intro h0; subst h0
      obtain ⟨res, m', hrd, -, herr⟩ := record_done_spec { m with stage := .Data, data := .Naptr 4#u8 0#u8 0#u8 }
        hs1 hs3 hcnt (.Err .Rdata) rfl
      refine ⟨res, m', hrd, ?_⟩
      simp only [show ¬ (35#u16 : U16) = 41#u16 by decide, ↓reduceIte, hfmt, Dns.decodeRData,
        Dns.decodeExtension, Dns.extensionLayout, hrend, show (0#u16 : U16).val = 0 from rfl,
        Nat.add_zero, show m.offset.val + 4 > m.offset.val by omega, ↓reduceIte, throw, throwThe,
        MonadExceptOf.throw, Bind.bind, Except.bind]
      exact ⟨.Rdata, herr .Rdata rfl⟩
    · intro hnz
      have hpos : 0 < rdlen.val := by
        rcases Nat.eq_zero_or_pos rdlen.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hnz
        · exact h
      obtain ⟨t, m', hrun, hout⟩ := loop_naptr msg bytes rest rend
        { m with stage := .Data, data := .Naptr 4#u8 0#u8 0#u8 } taken tbl rfl ho rfl hrep hprior
        h12 hE (by simp only; omega) hlim hmax hdrop' hs1 hs3 hcnt
      refine ⟨t, m', hrun, ?_⟩
      simp only [show ¬ (35#u16 : U16) = 41#u16 by decide, ↓reduceIte, hfmt, Dns.decodeRData]
      rw [hrd_sub] at hout; exact hout
  -- Case 5: Everything else goes through `rdata_layout kind cls`!
  have hnew_layout : dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from rdlen) m.offset = (do
      let o ← dns_message.rdata_layout kind cls
      match o with
      | none => ok (.Ok .Opaque)
      | some layout => do
        let tr ← dns_message.TailRule.new layout.tail
        let i ← lift (core.convert.num.FromUsizeU8.from layout.skip)
        let o1 ← lift (Usize.checked_add m.offset i)
        let r ← core.option.Option.ok_or o1 dns_message.Error.Length
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val =>
          let ns ← dns_message.NameScan.new val layout.compressed
          ok (.Ok (.Names layout.skip layout.names tr ns))
        | .Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            dns_message.DataRule (core.convert.FromSame dns_message.Error) residual) := by
    rw [dataRule_new_nonchars kind cls _ m.offset hk41 hnot13 hnot16]
    have h1 : ¬ (cls = 1#u16 ∧ ((kind = 1#u16 ∧ core.convert.num.FromUsizeU16.from rdlen ≠ 4#usize) ∨
        (kind = 28#u16 ∧ core.convert.num.FromUsizeU16.from rdlen ≠ 16#usize) ∨
        (kind = 11#u16 ∧ core.convert.num.FromUsizeU16.from rdlen < 5#usize))) := by
      rintro ⟨hc, ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩⟩
      · exact hA ⟨hc, hk⟩
      · exact hAAAA ⟨hc, hk⟩
      · exact hWKS ⟨hc, hk⟩
    rw [ite_eq_right h1, ite_eq_right hA6, ite_eq_right hNAPTR]
    congr 1
  -- Helper for any layout row `(sk, lf, tl, c)` with `sk ≤ 18`!
  have hrow_ok : ∀ (sk lf : U8) (tl : dns_message.Tail) (c : dns_message.Compressed),
      dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, tl, c⟩) → sk.val ≤ 18 →
      ∃ tr s0, dns_message.TailRule.new tl = ok tr ∧ s0.val = m.offset.val + sk.val ∧
        dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from rdlen) m.offset =
          ok (.Ok (.Names sk lf tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩)) := by
    intro sk lf tl c hlay hsk18
    obtain ⟨s0, hs0, hs0v⟩ := DnsName.usize_add_some m.offset (core.convert.num.FromUsizeU8.from sk)
      (by rw [core.convert.num.FromUsizeU8.from_val_eq]; omega)
    obtain ⟨tr, htr⟩ : ∃ tr, dns_message.TailRule.new tl = ok tr := by cases tl <;> exact ⟨_, rfl⟩
    refine ⟨tr, s0, htr, by rw [hs0v, core.convert.num.FromUsizeU8.from_val_eq], ?_⟩
    rw [hnew_layout, hlay, bind_ok]
    simp [htr, lift, hs0, core.option.Option.ok_or, Library.result_branch_ok, dns_message.NameScan.new]
  -- Helper for opaque (`rdata_layout = ok none`) when `rdataFormat = .null` or `.unknown`.
  have hopaque_done : dns_message.rdata_layout kind cls = ok none →
      (Dns.rdataFormat kind.val cls.val = .null ∨ Dns.rdataFormat kind.val cls.val = .unknown) →
      ∃ rNew, dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok rNew ∧
      match rNew with
      | .Err _ => False
      | .Ok rule =>
        let mData := { m with stage := .Data, data := rule }
        (rdlen = 0#u16 → ∃ res m', dns_message.ReadMessage.record_done mData = ok (res, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => res = .Ok () ∧ TableRep m.lengths tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := m.lengths } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, res = .Err err ∧ m' = mData) ∧
        (rdlen ≠ 0#u16 → ∃ t m', runLoop mData bytes taken true = ok (t, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => t.val = taken.val + rdlen.val ∧ ∃ L', TableRep L' tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := L' } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
                m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed) := by
    intro hnone hfmt
    refine ⟨.Ok .Opaque, by rw [hnew_layout, hnone, bind_ok], ?_, ?_⟩
    · intro h0; subst h0
      have hoff_eq : m.offset = m.record.data.end := UScalar.eq_of_val_eq (by rw [hE, hrend]; rfl)
      obtain ⟨res, m', hrd, hok, -⟩ := record_done_spec { m with stage := .Data, data := .Opaque } hs1 hs3 hcnt (.Ok ()) rfl
      obtain ⟨rfl, hcomp⟩ := hok rfl
      refine ⟨.Ok (), m', hrd, ?_⟩
      simp only [hk41, ↓reduceIte]
      rcases hfmt with hfmt | hfmt <;>
        (rw [hfmt]; simp only [Dns.decodeRData, pure, Except.pure]; exact ⟨trivial, hrep, Completed.of_stage_data (by simpa [hoff_eq] using hcomp)⟩)
    · intro hnz
      have hpos : 0 < rdlen.val := by
        rcases Nat.eq_zero_or_pos rdlen.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hnz
        · exact h
      obtain ⟨t, m', hrun, hok, -⟩ := loop_opaque { m with stage := .Data, data := .Opaque } bytes taken y rest
        rfl ho rfl hdrop (by omega) (by simp only; rw [hE, hrend, hylen]) (by simp only; rw [hylen]; omega) hs1 hs3 hcnt
      obtain ⟨ht, hcomp⟩ := hok trivial
      refine ⟨t, m', hrun, ?_⟩
      simp only [hk41, ↓reduceIte]
      rcases hfmt with hfmt | hfmt <;>
        (rw [hfmt]; simp only [Dns.decodeRData, pure, Except.pure]; exact ⟨by rw [ht, hylen], m.lengths, hrep, hcomp⟩)
  -- Helper for standard `Names` row with Fixed(k) tail (`k ∈ {0, 20}`)!
  have hfixed_names : ∀ (sk lf fk : U8) (c : dns_message.Compressed),
      dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, .Fixed fk, c⟩) → sk.val ≤ 18 →
      (∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend →
        match d with
        | .ok (_, tbl') => m.offset.val + sk.val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames wire(msg) (compBool c)
              rend lf.val (m.offset.val + sk.val) tbl = .ok (ns, p, tbl') ∧ p + fk.val = rend
        | .error _ => ¬ (m.offset.val + sk.val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames wire(msg) (compBool c)
              rend lf.val (m.offset.val + sk.val) tbl = .ok (ns, p, tbl') ∧ p + fk.val = rend)) →
      ∃ rNew, dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok rNew ∧
      match rNew with
      | .Err _ => False
      | .Ok rule =>
        let mData := { m with stage := .Data, data := rule }
        (rdlen = 0#u16 → ∃ res m', dns_message.ReadMessage.record_done mData = ok (res, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => res = .Ok () ∧ TableRep m.lengths tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := m.lengths } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, res = .Err err ∧ m' = mData) ∧
        (rdlen ≠ 0#u16 → ∃ t m', runLoop mData bytes taken true = ok (t, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => t.val = taken.val + rdlen.val ∧ ∃ L', TableRep L' tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := L' } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
                m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed) := by
    intro sk lf fk c hlay hsk18 hequiv
    obtain ⟨tr, s0, htr, hs0v, hnew⟩ := hrow_ok sk lf (.Fixed fk) c hlay hsk18
    obtain ⟨h0_disp, hpos_disp⟩ := data_names_dispatch msg bytes rest rend m taken tbl sk lf (.Fixed fk) c
      (fun p => p + fk.val = rend)
      (fun tr' fr htr' hfr => by
        simp [dns_message.TailRule.new] at htr'; subst htr'
        simp only [dns_message.TailRule.finish, dns_message.whole] at hfr
        by_cases h : fk = 0#u8
        · subst h; simp at hfr; subst hfr; simp
        · have hnz : fk.val ≠ 0 := fun h0 => h (UScalar.eq_of_val_eq (by simpa using h0))
          simp [h] at hfr; subst hfr; simp [hnz])
      (fun tr' m0 tk0 sc0 htr' hs0' ho0' hd0' hE0' hlt0' hdr0' hs10' hs30' hcnt0' => by
        simp [dns_message.TailRule.new] at htr'; subst htr'
        obtain ⟨t', m'', hrun', hout'⟩ := tail_fixed_spec m0 bytes tk0
          ((msg.drop m0.offset.val).take (rend - m0.offset.val)) rest fk sc0 hs0' ho0' hd0' hdr0'
          (by simp; omega) (by rw [hE0']; simp; omega) (by simp; omega) hs10' hs30' hcnt0'
        have heqlen : ((msg.drop m0.offset.val).take (rend - m0.offset.val)).length = fk.val ↔ m0.offset.val + fk.val = rend := by
          simp; omega
        exact ⟨t', m'', hrun', fun h => hout'.1 (heqlen.mpr h), fun h => hout'.2 (fun h' => h (heqlen.mp h'))⟩)
      hrep hprior h12 hE (by omega) hlim hmax hdrop' hs1 hs3 hcnt tr htr s0 hs0v ho
    refine ⟨_, hnew, ?_, ?_⟩
    · intro h0; subst h0
      have hrend0 : rend = m.offset.val := by simpa [show (0#u16 : U16).val = 0 from rfl] using hrend
      obtain ⟨res, m', hrd, hok0, herr0⟩ := h0_disp hrend0.symm
      refine ⟨res, m', hrd, ?_⟩
      simp only [hk41, ↓reduceIte]
      have heq := hequiv _ rfl
      cases hdr : Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
      | ok r =>
        rw [hdr] at heq; obtain ⟨hfit, ns, p, hdn, hpf⟩ := heq
        have hsk0 : sk.val = 0 := by omega
        have hlf0 : lf.val = 0 := by
          cases hlv : lf.val with
          | zero => rfl
          | succ k' =>
            rw [hlv, show m.offset.val + sk.val = rend by omega] at hdn
            have hfail : ∀ t, Dns.decodeName wire(msg) t rend rend = .error .nameOutOfBounds :=
              fun t => by rw [DnsName.decodeName_eq, Dns.readLabels]; simp
            simp [Dns.decodeRDataNames, hfail, Bind.bind, Except.bind] at hdn
        rw [hlf0, show m.offset.val + sk.val = rend by omega] at hdn
        simp [Dns.decodeRDataNames, pure, Except.pure] at hdn
        obtain ⟨-, rfl, rfl⟩ := hdn
        have hok := hok0 ⟨hsk0, hlf0, hpf⟩
        exact ⟨hok.1, hrep, hok.2⟩
      | error _ =>
        rw [hdr] at heq
        refine herr0 ?_
        rintro ⟨hsk0, hlf0, hpf⟩; apply heq
        refine ⟨by omega, [], rend, tbl, ?_, hpf⟩
        rw [hlf0, show m.offset.val + sk.val = rend by omega]; rfl
    · intro hnz
      have hpos : 0 < rdlen.val := by
        rcases Nat.eq_zero_or_pos rdlen.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hnz
        · exact h
      obtain ⟨t, m', hrun, hout⟩ := hpos_disp (by omega)
      refine ⟨t, m', hrun, ?_⟩
      simp only [hk41, ↓reduceIte]
      have heq := hequiv _ rfl
      cases hdr : Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
      | ok r =>
        rw [hdr] at heq; obtain ⟨hfit, ns, p, hdn, hpf⟩ := heq
        rw [ite_eq_left hfit, hdn] at hout
        obtain ⟨ht, L', hrep', hcomp'⟩ := hout.1 hpf
        exact ⟨by rw [ht, hrd_sub], L', hrep', hcomp'⟩
      | error _ =>
        rw [hdr] at heq
        by_cases hfit : m.offset.val + sk.val ≤ rend
        · rw [ite_eq_left hfit] at hout
          revert hout
          cases hdn : Dns.decodeRDataNames wire(msg) (compBool c)
              rend lf.val (m.offset.val + sk.val) tbl with
          | error _ => exact id
          | ok r2 =>
            obtain ⟨ns, p, tbl'⟩ := r2
            rintro ⟨-, herr2⟩
            exact herr2 (fun hpf => heq ⟨hfit, ns, p, tbl', hdn, hpf⟩)
        · rw [ite_eq_right hfit] at hout; exact hout
  -- Helper for `Names` row with `Rest` tail (SIG, RRSIG, KEY, DS)!
  have hrest_names : ∀ (sk lf : U8) (c : dns_message.Compressed),
      dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, .Rest, c⟩) → sk.val ≤ 18 →
      (∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend →
        match d with
        | .ok (_, tbl') => m.offset.val + sk.val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames wire(msg) (compBool c)
              rend lf.val (m.offset.val + sk.val) tbl = .ok (ns, p, tbl')
        | .error _ => ¬ (m.offset.val + sk.val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames wire(msg) (compBool c)
              rend lf.val (m.offset.val + sk.val) tbl = .ok (ns, p, tbl'))) →
      ∃ rNew, dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok rNew ∧
      match rNew with
      | .Err _ => False
      | .Ok rule =>
        let mData := { m with stage := .Data, data := rule }
        (rdlen = 0#u16 → ∃ res m', dns_message.ReadMessage.record_done mData = ok (res, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => res = .Ok () ∧ TableRep m.lengths tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := m.lengths } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, res = .Err err ∧ m' = mData) ∧
        (rdlen ≠ 0#u16 → ∃ t m', runLoop mData bytes taken true = ok (t, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => t.val = taken.val + rdlen.val ∧ ∃ L', TableRep L' tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := L' } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
                m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed) := by
    intro sk lf c hlay hsk18 hequiv
    obtain ⟨tr, s0, htr, hs0v, hnew⟩ := hrow_ok sk lf .Rest c hlay hsk18
    obtain ⟨h0_disp, hpos_disp⟩ := data_names_dispatch msg bytes rest rend m taken tbl sk lf .Rest c
      (fun _ => True)
      (fun tr' fr htr' hfr => by simp [dns_message.TailRule.new] at htr'; subst htr'; simp [dns_message.TailRule.finish] at hfr; subst hfr; simp)
      (fun tr' m0 tk0 sc0 htr' hs0' ho0' hd0' hE0' hlt0' hdr0' hs10' hs30' hcnt0' => by
        simp [dns_message.TailRule.new] at htr'; subst htr'
        exact tail_rest_spec m0 bytes tk0 ((msg.drop m0.offset.val).take (rend - m0.offset.val)) rest sc0
          hs0' ho0' hd0' hdr0' (by simp; omega) (by rw [hE0']; simp; omega) (by simp; omega) hs10' hs30' hcnt0')
      hrep hprior h12 hE (by omega) hlim hmax hdrop' hs1 hs3 hcnt tr htr s0 hs0v ho
    refine ⟨_, hnew, ?_, ?_⟩
    · intro h0; subst h0
      have hrend0 : rend = m.offset.val := by simpa [show (0#u16 : U16).val = 0 from rfl] using hrend
      obtain ⟨res, m', hrd, hok0, herr0⟩ := h0_disp hrend0.symm
      refine ⟨res, m', hrd, ?_⟩
      simp only [hk41, ↓reduceIte]
      have heq := hequiv _ rfl
      cases hdr : Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
      | ok r =>
        rw [hdr] at heq; obtain ⟨hfit, ns, p, hdn⟩ := heq
        have hsk0 : sk.val = 0 := by omega
        have hlf0 : lf.val = 0 := by
          cases hlv : lf.val with
          | zero => rfl
          | succ k' =>
            rw [hlv, show m.offset.val + sk.val = rend by omega] at hdn
            have hfail : ∀ t, Dns.decodeName wire(msg) t rend rend = .error .nameOutOfBounds :=
              fun t => by rw [DnsName.decodeName_eq, Dns.readLabels]; simp
            simp [Dns.decodeRDataNames, hfail, Bind.bind, Except.bind] at hdn
        rw [hlf0, show m.offset.val + sk.val = rend by omega] at hdn
        simp [Dns.decodeRDataNames, pure, Except.pure] at hdn
        obtain ⟨-, rfl, rfl⟩ := hdn
        have hok := hok0 ⟨hsk0, hlf0, trivial⟩
        exact ⟨hok.1, hrep, hok.2⟩
      | error _ =>
        rw [hdr] at heq
        refine herr0 ?_
        rintro ⟨hsk0, hlf0, _⟩; apply heq
        refine ⟨by omega, [], rend, tbl, ?_⟩
        rw [hlf0, show m.offset.val + sk.val = rend by omega]; rfl
    · intro hnz
      have hpos : 0 < rdlen.val := by
        rcases Nat.eq_zero_or_pos rdlen.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hnz
        · exact h
      obtain ⟨t, m', hrun, hout⟩ := hpos_disp (by omega)
      refine ⟨t, m', hrun, ?_⟩
      simp only [hk41, ↓reduceIte]
      have heq := hequiv _ rfl
      cases hdr : Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
      | ok r =>
        rw [hdr] at heq; obtain ⟨hfit, ns, p, hdn⟩ := heq
        rw [ite_eq_left hfit, hdn] at hout
        obtain ⟨ht, L', hrep', hcomp'⟩ := hout.1 trivial
        exact ⟨by rw [ht, hrd_sub], L', hrep', hcomp'⟩
      | error _ =>
        rw [hdr] at heq
        by_cases hfit : m.offset.val + sk.val ≤ rend
        · rw [ite_eq_left hfit] at hout
          revert hout
          cases hdn : Dns.decodeRDataNames wire(msg) (compBool c)
              rend lf.val (m.offset.val + sk.val) tbl with
          | error _ => exact id
          | ok r2 =>
            obtain ⟨ns, p, tbl'⟩ := r2
            exfalso; exact heq ⟨hfit, ns, p, tbl', hdn⟩
        · rw [ite_eq_right hfit] at hout; exact hout
  -- Helper for extension formats with specialized tails (NXT, NSEC, SVCB, TSIG, CAA)
  have hext_names : ∀ (sk lf : U8) (tl : dns_message.Tail) (c : dns_message.Compressed)
      (tailSpec : Nat → Prop),
      dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, tl, c⟩) → sk.val ≤ 18 →
      (∀ tr fr, dns_message.TailRule.new tl = ok tr →
        dns_message.TailRule.finish tr = ok fr → (fr = .Ok () ↔ tailSpec rend)) →
      (∀ (tr : dns_message.TailRule) (m0 : RM) (tk0 : Usize) (sc0 : dns_message.NameScan),
        dns_message.TailRule.new tl = ok tr →
        m0.stage = .Data → m0.out = none → m0.data = .Names 0#u8 0#u8 tr sc0 →
        m0.record.data.end.val = rend → m0.offset.val < rend →
        bytes.val.drop tk0.val = (msg.drop m0.offset.val).take (rend - m0.offset.val) ++ rest →
        1 ≤ m0.section.val → m0.section.val ≤ 3 → m0.counts.val[m0.section.val]! ≠ 0#u16 →
        ∃ t m', runLoop m0 bytes tk0 true = ok (t, m') ∧
          DataOutcome m0 m' ((msg.drop m0.offset.val).take (rend - m0.offset.val)) t tk0
            (tailSpec m0.offset.val) m0.lengths) →
      (∀ (d : Except Dns.DecodeError (Dns.RData × Dns.Table)),
        d = Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend →
        match d with
        | .ok (_, tbl') => m.offset.val + sk.val ≤ rend ∧
            ∃ ns p, Dns.decodeRDataNames wire(msg) (compBool c)
              rend lf.val (m.offset.val + sk.val) tbl = .ok (ns, p, tbl') ∧ tailSpec p
        | .error _ => ¬ (m.offset.val + sk.val ≤ rend ∧
            ∃ ns p tbl', Dns.decodeRDataNames wire(msg) (compBool c)
              rend lf.val (m.offset.val + sk.val) tbl = .ok (ns, p, tbl') ∧ tailSpec p)) →
      ∃ rNew, dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok rNew ∧
      match rNew with
      | .Err _ => False
      | .Ok rule =>
        let mData := { m with stage := .Data, data := rule }
        (rdlen = 0#u16 → ∃ res m', dns_message.ReadMessage.record_done mData = ok (res, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => res = .Ok () ∧ TableRep m.lengths tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := m.lengths } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, res = .Err err ∧ m' = mData) ∧
        (rdlen ≠ 0#u16 → ∃ t m', runLoop mData bytes taken true = ok (t, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => t.val = taken.val + rdlen.val ∧ ∃ L', TableRep L' tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := L' } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
                m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed) := by
    intro sk lf tl c tailSpec hlay hsk18 hte htn hequiv
    obtain ⟨tr, s0, htr, hs0v, hnew⟩ := hrow_ok sk lf tl c hlay hsk18
    obtain ⟨h0_disp, hpos_disp⟩ := data_names_dispatch msg bytes rest rend m taken tbl sk lf tl c
      tailSpec hte htn hrep hprior h12 hE (by omega) hlim hmax hdrop' hs1 hs3 hcnt tr htr s0 hs0v ho
    refine ⟨_, hnew, ?_, ?_⟩
    · intro h0; subst h0
      have hrend0 : rend = m.offset.val := by simpa [show (0#u16 : U16).val = 0 from rfl] using hrend
      obtain ⟨res, m', hrd, hok0, herr0⟩ := h0_disp hrend0.symm
      refine ⟨res, m', hrd, ?_⟩
      simp only [hk41, ↓reduceIte]
      have heq := hequiv _ rfl
      cases hdr : Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
      | ok r =>
        rw [hdr] at heq; obtain ⟨hfit, ns, p, hdn, hts⟩ := heq
        have hsk0 : sk.val = 0 := by omega
        have hlf0 : lf.val = 0 := by
          cases hlv : lf.val with
          | zero => rfl
          | succ k' =>
            rw [hlv, show m.offset.val + sk.val = rend by omega] at hdn
            have hfail : ∀ t, Dns.decodeName wire(msg) t rend rend = .error .nameOutOfBounds :=
              fun t => by rw [DnsName.decodeName_eq, Dns.readLabels]; simp
            simp [Dns.decodeRDataNames, hfail, Bind.bind, Except.bind] at hdn
        rw [hlf0, show m.offset.val + sk.val = rend by omega] at hdn
        simp [Dns.decodeRDataNames, pure, Except.pure] at hdn
        obtain ⟨-, rfl, rfl⟩ := hdn
        have hok := hok0 ⟨hsk0, hlf0, hts⟩
        exact ⟨hok.1, hrep, hok.2⟩
      | error _ =>
        rw [hdr] at heq
        refine herr0 ?_
        rintro ⟨hsk0, hlf0, hts⟩; apply heq
        refine ⟨by omega, [], rend, tbl, ?_, hts⟩
        rw [hlf0, show m.offset.val + sk.val = rend by omega]; rfl
    · intro hnz
      have hpos : 0 < rdlen.val := by
        rcases Nat.eq_zero_or_pos rdlen.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hnz
        · exact h
      obtain ⟨t, m', hrun, hout⟩ := hpos_disp (by omega)
      refine ⟨t, m', hrun, ?_⟩
      simp only [hk41, ↓reduceIte]
      have heq := hequiv _ rfl
      cases hdr : Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
      | ok r =>
        rw [hdr] at heq; obtain ⟨hfit, ns, p, hdn, hts⟩ := heq
        rw [ite_eq_left hfit, hdn] at hout
        obtain ⟨ht, L', hrep', hcomp'⟩ := hout.1 hts
        exact ⟨by rw [ht, hrd_sub], L', hrep', hcomp'⟩
      | error _ =>
        rw [hdr] at heq
        by_cases hfit : m.offset.val + sk.val ≤ rend
        · rw [ite_eq_left hfit] at hout
          revert hout
          cases hdn : Dns.decodeRDataNames wire(msg) (compBool c)
              rend lf.val (m.offset.val + sk.val) tbl with
          | error _ => exact id
          | ok r2 =>
            obtain ⟨ns, p, tbl'⟩ := r2
            rintro ⟨-, herr2⟩
            exact herr2 (fun hts => heq ⟨hfit, ns, p, tbl', hdn, hts⟩)
        · rw [ite_eq_right hfit] at hout; exact hout
  -- Dispatch every remaining `(kind, cls)` via the pre-proved pure spec classification!
  suffices hweak :
      ∃ rNew, dns_message.DataRule.new kind cls (core.convert.num.FromUsizeU16.from rdlen) m.offset = ok rNew ∧
      match rNew with
      | .Err _ => False
      | .Ok rule =>
        let mData := { m with stage := .Data, data := rule }
        (rdlen = 0#u16 → ∃ res m', dns_message.ReadMessage.record_done mData = ok (res, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => res = .Ok () ∧ TableRep m.lengths tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := m.lengths } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, res = .Err err ∧ m' = mData) ∧
        (rdlen ≠ 0#u16 → ∃ t m', runLoop mData bytes taken true = ok (t, m') ∧
          if kind = 41#u16 then True else
            match Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) m.offset.val rend with
            | .ok (_, tbl') => t.val = taken.val + rdlen.val ∧ ∃ L', TableRep L' tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := L' } m' (.Record (secOf m.section.val) m.record)
            | .error _ => ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
                m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed) by
    obtain ⟨rNew, hnew, hr⟩ := hweak
    refine ⟨rNew, hnew, ?_⟩
    cases rNew with
    | Err _ => exact hr.elim
    | Ok rule => simpa only [hk41, ↓reduceIte] using hr
  rcases rdata_kind_classify wire(msg) tbl m.offset.val rend kind cls (by omega)
      hnot13 hnot16 hA hAAAA hWKS hA6 hNAPTR with
    ⟨hlay, hfmt⟩ | ⟨sk, lf, fk, c, hlay, hsk18, heq⟩ | ⟨sk, lf, c, hlay, hsk18, heq⟩ |
    ⟨hlay, heq⟩ | ⟨hlay, heq⟩ | ⟨hlay, heq⟩ | ⟨hlay, heq⟩ | ⟨hlay, heq⟩
  · exact hopaque_done hlay hfmt
  · exact hfixed_names sk lf fk c hlay hsk18 heq
  · exact hrest_names sk lf c hlay hsk18 heq
  · exact hext_names 0#u8 1#u8 .Nxt .Allowed
      (fun p => p ≠ rend ∧ (Dns.octet wire(msg) p < 128 →
        4 ≤ rend - p ∧ rend - p ≤ 16 ∧ Dns.octet wire(msg) (rend - 1) ≠ 0 ∧ Dns.octet wire(msg) (p + 3) / 2 % 2 = 1))
      hlay (by decide)
      (fun tr fr htr hfr => by
        simp [dns_message.TailRule.new] at htr; subst htr
        simp [dns_message.TailRule.finish, dns_message.Nxt.whole, dns_message.whole] at hfr; subst hfr; simp)
      (fun tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0 =>
        tail_nxt_nonempty msg bytes rest rend hlim (by omega) tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0)
      heq
  · exact hext_names 0#u8 1#u8 .Bitmaps .Refused
      (fun p => p ≠ rend ∧ Dns.typeBitmaps wire(msg) rend p = true)
      hlay (by decide)
      (fun tr fr htr hfr => by rw [tail_bitmaps_empty tr fr htr hfr]; simp)
      (fun tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0 =>
        tail_bitmaps_nonempty msg bytes rest rend hlim (by omega) tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0)
      heq
  · exact hext_names 2#u8 1#u8 .SvcParams .Refused
      (fun p => Dns.svcParams wire(msg) rend p = true)
      hlay (by decide)
      (fun tr fr htr hfr => by
        simp [dns_message.TailRule.new] at htr; subst htr
        simp [dns_message.TailRule.finish, dns_message.whole] at hfr; subst hfr
        rw [Dns.svcParams]; simp)
      (fun tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0 =>
        tail_svc_nonempty msg bytes rest rend hlim (by omega) tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0)
      heq
  · exact hext_names 0#u8 1#u8 .Tsig .Refused
      (fun p => p + 10 ≤ rend ∧
        p + 10 + Dns.be16 wire(msg) (p + 8) + 6 ≤ rend ∧
        p + 10 + Dns.be16 wire(msg) (p + 8) + 6 +
          Dns.be16 wire(msg) (p + 10 + Dns.be16 wire(msg) (p + 8) + 4) = rend)
      hlay (by decide)
      (fun tr fr htr hfr => by
        simp [dns_message.TailRule.new] at htr; subst htr
        simp [dns_message.TailRule.finish, dns_message.whole] at hfr; subst hfr; simp)
      (fun tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0 =>
        tail_tsig_nonempty msg bytes rest rend hlim (by omega) tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0)
      heq
  · exact hext_names 0#u8 0#u8 .Caa .Refused
      (fun p => p + 2 ≤ rend ∧ Dns.octet wire(msg) (p + 1) ≠ 0 ∧
        p + (2 + Dns.octet wire(msg) (p + 1)) ≤ rend ∧
        (Dns.slice wire(msg) (p + 2) (Dns.octet wire(msg) (p + 1))).all (fun b =>
          (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
          (97 ≤ b.toNat && b.toNat ≤ 122)) = true)
      hlay (by decide)
      (fun tr fr htr hfr => by
        simp [dns_message.TailRule.new] at htr; subst htr
        simp [dns_message.TailRule.finish, dns_message.whole] at hfr; subst hfr; simp)
      (fun tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0 =>
        tail_caa_nonempty msg bytes rest rend hlim (by omega) tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0)
      heq


end DnsRData
