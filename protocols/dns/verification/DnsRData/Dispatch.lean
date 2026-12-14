import DnsRData.A6Naptr

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsRData

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

open DnsData (full rbyte runLoop)

/-! ## Dispatch table: `rdataFormat` vs `DataRule::new` and master `data_stage_rfc` -/

/-- Helper: `rdata_layout` for all `(kind, cls)` pairs not handled earlier in `DataRule::new`. -/
theorem decodeRData_oneName_eq (M : Dns.Bytes) (tbl : Dns.Table) (s e : Nat)
    (mk : Dns.Name → Dns.RData) :
    (do let (n, p, tbl') ← Dns.decodeName M tbl e s; Dns.expectEnd p e; pure (mk n, tbl')) =
      (match Dns.decodeRDataNames M true e 1 s tbl with
      | .ok ([n], p, tbl') => if p = e then .ok (mk n, tbl') else .error .rdataLengthMismatch
      | .ok (_, _, _) => .error .rdataLengthMismatch
      | .error err => .error err) := by
  simp only [Dns.decodeRDataNames, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, Dns.expectEnd]
  cases Dns.decodeName M tbl e s with
  | error err => rfl
  | ok r =>
    obtain ⟨n, p, tbl'⟩ := r
    by_cases h : p = e <;> simp [h, throw, throwThe, MonadExceptOf.throw]

theorem decodeRData_twoNames_eq (M : Dns.Bytes) (tbl : Dns.Table) (s e k : Nat)
    (f : Dns.Name → Dns.Name → Nat → Dns.RData) :
    (do let (n1, p1, tbl1) ← Dns.decodeName M tbl e s
        let (n2, p2, tbl2) ← Dns.decodeName M tbl1 e p1
        Dns.expectEnd (p2 + k) e
        pure (f n1 n2 p2, tbl2)) =
      (match Dns.decodeRDataNames M true e 2 s tbl with
      | .ok ([n1, n2], p2, tbl2) => if p2 + k = e then .ok (f n1 n2 p2, tbl2) else .error .rdataLengthMismatch
      | .ok (_, _, _) => .error .rdataLengthMismatch
      | .error err => .error err) := by
  simp only [Dns.decodeRDataNames, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, Dns.expectEnd]
  cases Dns.decodeName M tbl e s with
  | error err => rfl
  | ok r1 =>
    dsimp only
    obtain ⟨n1, p1, tbl1⟩ := r1
    cases Dns.decodeName M tbl1 e p1 with
    | error err => rfl
    | ok r2 =>
      dsimp only
      obtain ⟨n2, p2, tbl2⟩ := r2
      by_cases h : p2 + k = e <;> simp [h, throw, throwThe, MonadExceptOf.throw]

/-- For every non-OPT `(kind, cls)` whose `DataRule::new` returns `Names`,
running `DataRule::new` and either `record_done` (when `rdlen = 0`) or `runLoop` (when `rdlen > 0`)
matches `Dns.decodeRData wire(msg) true tbl (Dns.rdataFormat kind.val cls.val) start rend`! -/
theorem data_names_dispatch (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (m : RM) (taken : Usize) (tbl : Dns.Table)
    (skip left : U8) (tl : dns_message.Tail) (c : dns_message.Compressed)
    (tailSpec : Nat → Prop)
    (htail_empty : ∀ tr fr, dns_message.TailRule.new tl = ok tr →
      dns_message.TailRule.finish tr = ok fr → (fr = .Ok () ↔ tailSpec rend))
    (htail_nonempty : ∀ (tr : dns_message.TailRule) (m0 : RM) (tk0 : Usize) (sc0 : dns_message.NameScan),
      dns_message.TailRule.new tl = ok tr →
      m0.stage = .Data → m0.out = none → m0.data = .Names 0#u8 0#u8 tr sc0 →
      m0.record.data.end.val = rend → m0.offset.val < rend →
      bytes.val.drop tk0.val = (msg.drop m0.offset.val).take (rend - m0.offset.val) ++ rest →
      1 ≤ m0.section.val → m0.section.val ≤ 3 → m0.counts.val[m0.section.val]! ≠ 0#u16 →
      ∃ t m', runLoop m0 bytes tk0 true = ok (t, m') ∧
        DataOutcome m0 m' ((msg.drop m0.offset.val).take (rend - m0.offset.val)) t tk0
          (tailSpec m0.offset.val) m0.lengths)
    (hrep : TableRep m.lengths tbl) (hprior : Prior tbl m.offset.val) (h12 : 12 ≤ m.offset.val)
    (hE : m.record.data.end.val = rend) (_hposle : m.offset.val ≤ rend)
    (hlim : rend ≤ msg.length) (hmax : rend + 32 ≤ Usize.max)
    (hdrop : bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16)
    (tr : dns_message.TailRule) (htr : dns_message.TailRule.new tl = ok tr)
    (s0 : Usize) (hs0 : s0.val = m.offset.val + skip.val)
    (ho : m.out = none) :
    let mData := { m with stage := .Data, data := .Names skip left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩ }
    (m.offset.val = rend →
      ∃ res m', dns_message.ReadMessage.record_done mData = ok (res, m') ∧
        ((skip.val = 0 ∧ left.val = 0 ∧ tailSpec rend) →
          res = .Ok () ∧ Completed { m with offset := m.record.data.end, lengths := m.lengths } m'
            (.Record (secOf m.section.val) m.record)) ∧
        (¬ (skip.val = 0 ∧ left.val = 0 ∧ tailSpec rend) →
          ∃ err, res = .Err err ∧ m' = mData)) ∧
    (m.offset.val < rend →
      ∃ t m', runLoop mData bytes taken true = ok (t, m') ∧
        if m.offset.val + skip.val ≤ rend then
          match Dns.decodeRDataNames wire(msg) (compBool c)
              rend left.val (m.offset.val + skip.val) tbl with
          | .ok (_, p, tbl') =>
            (tailSpec p → t.val = taken.val + (rend - m.offset.val) ∧
              ∃ L', TableRep L' tbl' ∧
                Completed { m with offset := m.record.data.end, lengths := L' } m'
                  (.Record (secOf m.section.val) m.record)) ∧
            (¬ tailSpec p → ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
              m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed)
          | .error _ =>
            ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
              m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed
        else
          ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
            m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed) := by
  intro mData
  constructor
  · intro heq
    have hoff_eq : m.offset = m.record.data.end := UScalar.eq_of_val_eq (by rw [heq, hE])
    by_cases hsk0 : skip = 0#u8
    · by_cases hlf0 : left = 0#u8
      · obtain ⟨fr, hfr⟩ := tail_finish_ok tr
        have hfin : dns_message.DataRule.finish mData.data = ok fr := by
          simp [mData, dns_message.DataRule.finish, hsk0, hlf0, hfr]
        obtain ⟨res, m', hrd, hok, herr⟩ := record_done_spec mData hs1 hs3 hcnt fr hfin
        refine ⟨res, m', hrd, ?_, ?_⟩
        · intro hcond
          rcases fr with u | err
          · obtain ⟨rfl, hcomp⟩ := hok rfl
            exact ⟨rfl, Completed.of_stage_data (by simpa [mData, hoff_eq] using hcomp)⟩
          · have := (htail_empty tr (.Err err) htr hfr).mpr hcond.2.2; cases this
        · intro hnc
          rcases fr with u | err
          · exact absurd ⟨by rw [hsk0]; rfl, by rw [hlf0]; rfl, (htail_empty tr (.Ok ()) htr hfr).mp rfl⟩ hnc
          · exact ⟨err, herr err rfl⟩
      · have hfin : dns_message.DataRule.finish mData.data = ok (.Err .Rdata) := by
          simp [mData, dns_message.DataRule.finish, hsk0, hlf0]
        obtain ⟨res, m', hrd, -, herr⟩ := record_done_spec mData hs1 hs3 hcnt (.Err .Rdata) hfin
        exact ⟨res, m', hrd, fun h => absurd (UScalar.eq_of_val_eq (by simpa using h.2.1)) hlf0,
          fun _ => ⟨.Rdata, herr .Rdata rfl⟩⟩
    · have hfin : dns_message.DataRule.finish mData.data = ok (.Err .Rdata) := by
        simp [mData, dns_message.DataRule.finish, hsk0]
      obtain ⟨res, m', hrd, -, herr⟩ := record_done_spec mData hs1 hs3 hcnt (.Err .Rdata) hfin
      exact ⟨res, m', hrd, fun h => absurd (UScalar.eq_of_val_eq (by simpa using h.1)) hsk0,
        fun _ => ⟨.Rdata, herr .Rdata rfl⟩⟩
  · intro hlt
    exact loop_names_gen msg bytes rest rend skip left tr c tailSpec
      (fun fr hfr => htail_empty tr fr htr hfr)
      (fun m0 tk0 sc0 hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0 =>
        htail_nonempty tr m0 tk0 sc0 htr hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0)
      mData taken tbl s0 hs0 rfl ho rfl hrep hprior h12 hE hlt hlim (by omega) hdrop hs1 hs3 hcnt

/-- Helpers to package `TailRule` instantiations for `data_names_dispatch`. -/
theorem tail_bitmaps_empty (tr : dns_message.TailRule) (fr : core.result.Result Unit dns_message.Error)
    (htr : dns_message.TailRule.new .Bitmaps = ok tr) (hfr : dns_message.TailRule.finish tr = ok fr) :
    fr = .Ok () ↔ False := by
  simp [dns_message.TailRule.new] at htr; subst htr
  simp [dns_message.TailRule.finish, dns_message.Bitmaps.whole, dns_message.whole] at hfr; subst hfr; simp

theorem tail_bitmaps_nonempty (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (hlim : rend ≤ msg.length) (hmax : rend + 1 ≤ Usize.max)
    (tr : dns_message.TailRule) (m0 : RM) (tk0 : Usize) (sc0 : dns_message.NameScan)
    (htr : dns_message.TailRule.new .Bitmaps = ok tr)
    (hs0 : m0.stage = .Data) (ho0 : m0.out = none) (hd0 : m0.data = .Names 0#u8 0#u8 tr sc0)
    (hE0 : m0.record.data.end.val = rend) (hlt0 : m0.offset.val < rend)
    (hdr0 : bytes.val.drop tk0.val = (msg.drop m0.offset.val).take (rend - m0.offset.val) ++ rest)
    (hs10 : 1 ≤ m0.section.val) (hs30 : m0.section.val ≤ 3) (hcnt0 : m0.counts.val[m0.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m0 bytes tk0 true = ok (t, m') ∧
      DataOutcome m0 m' ((msg.drop m0.offset.val).take (rend - m0.offset.val)) t tk0
        (m0.offset.val ≠ rend ∧ Dns.typeBitmaps wire(msg) rend m0.offset.val = true) m0.lengths := by
  let y := (msg.drop m0.offset.val).take (rend - m0.offset.val)
  have hylen : y.length = rend - m0.offset.val := by simp [y]; omega
  have hat : Dns.Wire.At wire(msg) m0.offset.val wire(y) := at_take_drop msg m0.offset.val rend (by omega)
  obtain ⟨fin, hfin, hacc⟩ := DnsTail.bitmaps_from y y.length 0 ⟨none, 0#u8, 0#u8, 0#u8⟩ (by simp) (by omega) rfl
  rw [List.drop_zero] at hfin
  simp [dns_message.TailRule.new] at htr; subst htr
  obtain ⟨t, m', hrun, hout⟩ := loop_tail_fold bytes rest y.length m0 tk0 y _ sc0 fin rfl
    (by omega) hdr0 hs0 ho0 hd0 (by rw [hE0, hylen]; omega) (by rw [hylen]; omega) hs10 hs30 hcnt0 hfin
  have hin := Dns.Wire.typeBitmaps_in hat wire(y).length 0 (by simp) none
  simp only [List.length_map, hylen, Nat.add_zero, show m0.offset.val + (rend - m0.offset.val) = rend by omega] at hin
  have hiff : DnsTail.Accepts fin ↔ (m0.offset.val ≠ rend ∧ Dns.typeBitmaps wire(msg) rend m0.offset.val = true) := by
    rw [hacc, hylen, hin]; simp [show 0 < rend - m0.offset.val by omega, show m0.offset.val ≠ rend by omega]
  exact ⟨t, m', hrun, fun h => hout.1 (hiff.mpr h), fun h => hout.2 (fun h' => h (hiff.mp h'))⟩

theorem tail_svc_nonempty (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (hlim : rend ≤ msg.length) (hmax : rend + 1 ≤ Usize.max)
    (tr : dns_message.TailRule) (m0 : RM) (tk0 : Usize) (sc0 : dns_message.NameScan)
    (htr : dns_message.TailRule.new .SvcParams = ok tr)
    (hs0 : m0.stage = .Data) (ho0 : m0.out = none) (hd0 : m0.data = .Names 0#u8 0#u8 tr sc0)
    (hE0 : m0.record.data.end.val = rend) (hlt0 : m0.offset.val < rend)
    (hdr0 : bytes.val.drop tk0.val = (msg.drop m0.offset.val).take (rend - m0.offset.val) ++ rest)
    (hs10 : 1 ≤ m0.section.val) (hs30 : m0.section.val ≤ 3) (hcnt0 : m0.counts.val[m0.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m0 bytes tk0 true = ok (t, m') ∧
      DataOutcome m0 m' ((msg.drop m0.offset.val).take (rend - m0.offset.val)) t tk0
        (Dns.svcParams wire(msg) rend m0.offset.val = true) m0.lengths := by
  let y := (msg.drop m0.offset.val).take (rend - m0.offset.val)
  have hylen : y.length = rend - m0.offset.val := by simp [y]; omega
  have hat : Dns.Wire.At wire(msg) m0.offset.val wire(y) := at_take_drop msg m0.offset.val rend (by omega)
  obtain ⟨fin, hfin, hacc⟩ := DnsTail.svc_from y y.length 0 ⟨none, 0#u8, 0#u16, 0#u16⟩ (by simp) (by omega) rfl
  rw [List.drop_zero] at hfin
  simp [dns_message.TailRule.new] at htr; subst htr
  obtain ⟨t, m', hrun, hout⟩ := loop_tail_fold bytes rest y.length m0 tk0 y _ sc0 fin rfl
    (by omega) hdr0 hs0 ho0 hd0 (by rw [hE0, hylen]; omega) (by rw [hylen]; omega) hs10 hs30 hcnt0 hfin
  have hin := Dns.Wire.svcParams_in hat wire(y).length 0 (by simp) none
  simp only [List.length_map, hylen, Nat.add_zero, show m0.offset.val + (rend - m0.offset.val) = rend by omega] at hin
  have hiff : DnsTail.Accepts fin ↔ Dns.svcParams wire(msg) rend m0.offset.val = true := by
    rw [hacc, hylen, hin]; rfl
  exact ⟨t, m', hrun, fun h => hout.1 (hiff.mpr h), fun h => hout.2 (fun h' => h (hiff.mp h'))⟩

theorem tail_tsig_nonempty (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (hlim : rend ≤ msg.length) (hmax : rend + 1 ≤ Usize.max)
    (tr : dns_message.TailRule) (m0 : RM) (tk0 : Usize) (sc0 : dns_message.NameScan)
    (htr : dns_message.TailRule.new .Tsig = ok tr)
    (hs0 : m0.stage = .Data) (ho0 : m0.out = none) (hd0 : m0.data = .Names 0#u8 0#u8 tr sc0)
    (hE0 : m0.record.data.end.val = rend) (hlt0 : m0.offset.val < rend)
    (hdr0 : bytes.val.drop tk0.val = (msg.drop m0.offset.val).take (rend - m0.offset.val) ++ rest)
    (hs10 : 1 ≤ m0.section.val) (hs30 : m0.section.val ≤ 3) (hcnt0 : m0.counts.val[m0.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m0 bytes tk0 true = ok (t, m') ∧
      DataOutcome m0 m' ((msg.drop m0.offset.val).take (rend - m0.offset.val)) t tk0
        (m0.offset.val + 10 ≤ rend ∧
         m0.offset.val + 10 + Dns.be16 wire(msg) (m0.offset.val + 8) + 6 ≤ rend ∧
         m0.offset.val + 10 + Dns.be16 wire(msg) (m0.offset.val + 8) + 6 +
           Dns.be16 wire(msg) (m0.offset.val + 10 + Dns.be16 wire(msg) (m0.offset.val + 8) + 4) = rend) m0.lengths := by
  let y := (msg.drop m0.offset.val).take (rend - m0.offset.val)
  have hylen : y.length = rend - m0.offset.val := by simp [y]; omega
  have hat : Dns.Wire.At wire(msg) m0.offset.val wire(y) := at_take_drop msg m0.offset.val rend (by omega)
  obtain ⟨fin, hfin, hacc⟩ := tsig_fold_spec y
  simp [dns_message.TailRule.new] at htr; subst htr
  obtain ⟨t, m', hrun, hout⟩ := loop_tail_fold bytes rest y.length m0 tk0 y _ sc0 fin rfl
    (by omega) hdr0 hs0 ho0 hd0 (by rw [hE0, hylen]; omega) (by rw [hylen]; omega) hs10 hs30 hcnt0 hfin
  have hiff : DnsTail.Accepts fin ↔
      (m0.offset.val + 10 ≤ rend ∧
       m0.offset.val + 10 + Dns.be16 wire(msg) (m0.offset.val + 8) + 6 ≤ rend ∧
       m0.offset.val + 10 + Dns.be16 wire(msg) (m0.offset.val + 8) + 6 +
         Dns.be16 wire(msg) (m0.offset.val + 10 + Dns.be16 wire(msg) (m0.offset.val + 8) + 4) = rend) := by
    rw [hacc]
    constructor
    · rintro ⟨h10, h16, heq⟩
      have hb8 := Dns.Wire.at_be16_in hat (i := 8) (by simp; omega)
      have hb4 := Dns.Wire.at_be16_in hat (i := 10 + Dns.be16 wire(y) 8 + 4) (by simp; omega)
      rw [show m0.offset.val + (10 + Dns.be16 wire(y) 8 + 4) = m0.offset.val + 10 + Dns.be16 wire(y) 8 + 4 by omega] at hb4
      rw [hb8, hb4]; omega
    · rintro ⟨h10, h16, heq⟩
      have hb8 := Dns.Wire.at_be16_in hat (i := 8) (by simp; omega)
      rw [hb8] at h16 heq
      have hb4 := Dns.Wire.at_be16_in hat (i := 10 + Dns.be16 wire(y) 8 + 4) (by simp; omega)
      rw [show m0.offset.val + (10 + Dns.be16 wire(y) 8 + 4) = m0.offset.val + 10 + Dns.be16 wire(y) 8 + 4 by omega] at hb4
      rw [hb4] at heq; omega
  exact ⟨t, m', hrun, fun h => hout.1 (hiff.mpr h), fun h => hout.2 (fun h' => h (hiff.mp h'))⟩

theorem tail_nxt_nonempty (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (hlim : rend ≤ msg.length) (hmax : rend + 1 ≤ Usize.max)
    (tr : dns_message.TailRule) (m0 : RM) (tk0 : Usize) (sc0 : dns_message.NameScan)
    (htr : dns_message.TailRule.new .Nxt = ok tr)
    (hs0 : m0.stage = .Data) (ho0 : m0.out = none) (hd0 : m0.data = .Names 0#u8 0#u8 tr sc0)
    (hE0 : m0.record.data.end.val = rend) (hlt0 : m0.offset.val < rend)
    (hdr0 : bytes.val.drop tk0.val = (msg.drop m0.offset.val).take (rend - m0.offset.val) ++ rest)
    (hs10 : 1 ≤ m0.section.val) (hs30 : m0.section.val ≤ 3) (hcnt0 : m0.counts.val[m0.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m0 bytes tk0 true = ok (t, m') ∧
      DataOutcome m0 m' ((msg.drop m0.offset.val).take (rend - m0.offset.val)) t tk0
        (m0.offset.val ≠ rend ∧ (Dns.octet wire(msg) m0.offset.val < 128 →
          4 ≤ rend - m0.offset.val ∧ rend - m0.offset.val ≤ 16 ∧
          Dns.octet wire(msg) (rend - 1) ≠ 0 ∧ Dns.octet wire(msg) (m0.offset.val + 3) / 2 % 2 = 1)) m0.lengths := by
  let y := (msg.drop m0.offset.val).take (rend - m0.offset.val)
  have hylen : y.length = rend - m0.offset.val := by simp [y]; omega
  have hat : Dns.Wire.At wire(msg) m0.offset.val wire(y) := at_take_drop msg m0.offset.val rend (by omega)
  obtain ⟨fin, hfin, hacc⟩ := nxt_fold_spec y
  simp [dns_message.TailRule.new] at htr; subst htr
  obtain ⟨t, m', hrun, hout⟩ := loop_tail_fold bytes rest y.length m0 tk0 y _ sc0 fin rfl
    (by omega) hdr0 hs0 ho0 hd0 (by rw [hE0, hylen]; omega) (by rw [hylen]; omega) hs10 hs30 hcnt0 hfin
  have ho0' : Dns.octet wire(msg) m0.offset.val = Dns.octet wire(y) 0 := by
    simpa using Dns.Wire.at_octet_in hat (i := 0) (by simp; omega)
  have hiff : DnsTail.Accepts fin ↔
      (m0.offset.val ≠ rend ∧ (Dns.octet wire(msg) m0.offset.val < 128 →
        4 ≤ rend - m0.offset.val ∧ rend - m0.offset.val ≤ 16 ∧
        Dns.octet wire(msg) (rend - 1) ≠ 0 ∧ Dns.octet wire(msg) (m0.offset.val + 3) / 2 % 2 = 1)) := by
    rw [hacc, ho0']
    have hne : y ≠ [] := List.ne_nil_of_length_pos (by omega)
    simp only [hne, ne_eq, show m0.offset.val ≠ rend by omega, not_false_eq_true, true_and]
    constructor
    · intro h h128; obtain ⟨h4, h16, hlast, h3⟩ := h h128
      have o3 := Dns.Wire.at_octet_in hat (i := 3) (by simp; omega)
      have ol := Dns.Wire.at_octet_in hat (i := y.length - 1) (by simp; omega)
      rw [show m0.offset.val + (y.length - 1) = rend - 1 by omega] at ol
      rw [o3, ol]; omega
    · intro h h128; obtain ⟨h4, h16, hlast, h3⟩ := h h128
      have o3 := Dns.Wire.at_octet_in hat (i := 3) (by simp; omega)
      have ol := Dns.Wire.at_octet_in hat (i := y.length - 1) (by simp; omega)
      rw [show m0.offset.val + (y.length - 1) = rend - 1 by omega] at ol
      rw [ol] at hlast; rw [o3] at h3; omega
  exact ⟨t, m', hrun, fun h => hout.1 (hiff.mpr h), fun h => hout.2 (fun h' => h (hiff.mp h'))⟩

theorem tail_caa_nonempty (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (hlim : rend ≤ msg.length) (hmax : rend + 1 ≤ Usize.max)
    (tr : dns_message.TailRule) (m0 : RM) (tk0 : Usize) (sc0 : dns_message.NameScan)
    (htr : dns_message.TailRule.new .Caa = ok tr)
    (hs0 : m0.stage = .Data) (ho0 : m0.out = none) (hd0 : m0.data = .Names 0#u8 0#u8 tr sc0)
    (hE0 : m0.record.data.end.val = rend) (hlt0 : m0.offset.val < rend)
    (hdr0 : bytes.val.drop tk0.val = (msg.drop m0.offset.val).take (rend - m0.offset.val) ++ rest)
    (hs10 : 1 ≤ m0.section.val) (hs30 : m0.section.val ≤ 3) (hcnt0 : m0.counts.val[m0.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m0 bytes tk0 true = ok (t, m') ∧
      DataOutcome m0 m' ((msg.drop m0.offset.val).take (rend - m0.offset.val)) t tk0
        (m0.offset.val + 2 ≤ rend ∧ Dns.octet wire(msg) (m0.offset.val + 1) ≠ 0 ∧
         m0.offset.val + (2 + Dns.octet wire(msg) (m0.offset.val + 1)) ≤ rend ∧
         (Dns.slice wire(msg) (m0.offset.val + 2) (Dns.octet wire(msg) (m0.offset.val + 1))).all (fun b =>
           (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
           (97 ≤ b.toNat && b.toNat ≤ 122)) = true) m0.lengths := by
  let y := (msg.drop m0.offset.val).take (rend - m0.offset.val)
  have hylen : y.length = rend - m0.offset.val := by simp [y]; omega
  have hat : Dns.Wire.At wire(msg) m0.offset.val wire(y) := at_take_drop msg m0.offset.val rend (by omega)
  obtain ⟨fin, hfin, hacc⟩ := caa_fold_spec y
  simp [dns_message.TailRule.new] at htr; subst htr
  obtain ⟨t, m', hrun, hout⟩ := loop_tail_fold bytes rest y.length m0 tk0 y _ sc0 fin rfl
    (by omega) hdr0 hs0 ho0 hd0 (by rw [hE0, hylen]; omega) (by rw [hylen]; omega) hs10 hs30 hcnt0 hfin
  have hiff : DnsTail.Accepts fin ↔
      (m0.offset.val + 2 ≤ rend ∧ Dns.octet wire(msg) (m0.offset.val + 1) ≠ 0 ∧
       m0.offset.val + (2 + Dns.octet wire(msg) (m0.offset.val + 1)) ≤ rend ∧
       (Dns.slice wire(msg) (m0.offset.val + 2) (Dns.octet wire(msg) (m0.offset.val + 1))).all (fun b =>
         (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
         (97 ≤ b.toNat && b.toNat ≤ 122)) = true) := by
    rw [hacc]
    constructor
    · rintro ⟨h2, hnz, hfit, hall⟩
      have o1 := Dns.Wire.at_octet_in hat (i := 1) (by simp; omega)
      have sl := Dns.Wire.at_slice_in hat (i := 2) (k := Dns.octet wire(y) 1) (by simp; omega)
      rw [o1, sl]; exact ⟨by omega, hnz, by omega, hall⟩
    · rintro ⟨h2, hnz, hfit, hall⟩
      have o1 := Dns.Wire.at_octet_in hat (i := 1) (by simp; omega)
      rw [o1] at hnz hfit hall
      have sl := Dns.Wire.at_slice_in hat (i := 2) (k := Dns.octet wire(y) 1) (by simp; omega)
      rw [sl] at hall; exact ⟨by omega, hnz, by omega, hall⟩
  exact ⟨t, m', hrun, fun h => hout.1 (hiff.mpr h), fun h => hout.2 (fun h' => h (hiff.mp h'))⟩

theorem dataRule_new_nonchars (kind cls : U16) (len off : Usize)
    (h41 : kind ≠ 41#u16) (h13 : kind ≠ 13#u16) (h16 : kind ≠ 16#u16) :
    dns_message.DataRule.new kind cls len off = ((
      if cls = 1#u16 ∧ ((kind = 1#u16 ∧ len ≠ 4#usize) ∨ (kind = 28#u16 ∧ len ≠ 16#usize) ∨ (kind = 11#u16 ∧ len < 5#usize)) then
        ok (core.result.Result.Err dns_message.Error.Rdata)
      else if cls = 1#u16 ∧ kind = 38#u16 then
        ok (core.result.Result.Ok dns_message.DataRule.A6)
      else if kind = 35#u16 then
        ok (core.result.Result.Ok (dns_message.DataRule.Naptr 4#u8 0#u8 0#u8))
      else do
        let o ← dns_message.rdata_layout kind cls
        match o with
        | none => ok (core.result.Result.Ok dns_message.DataRule.Opaque)
        | some layout => do
          let tr ← dns_message.TailRule.new layout.tail
          let i ← lift (core.convert.num.FromUsizeU8.from layout.skip)
          let o1 ← lift (Usize.checked_add off i)
          let r ← core.option.Option.ok_or o1 dns_message.Error.Length
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue val =>
            let ns ← dns_message.NameScan.new val layout.compressed
            ok (core.result.Result.Ok (dns_message.DataRule.Names layout.skip layout.names tr ns))
          | .Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              dns_message.DataRule (core.convert.FromSame dns_message.Error) residual) :
      Result (core.result.Result dns_message.DataRule dns_message.Error)) := by
  unfold dns_message.DataRule.new
  rw [ite_eq_right h41]
  split
  · exact absurd rfl h13
  · exact absurd rfl h16
  · rw [bind_ok, ite_eq_right (by decide : ¬ false = true)]
    by_cases hc : cls = 1#u16
    · subst hc
      rw [ite_eq_left rfl]
      split
      · have h1 : (1#16#uscalar : U16) = 1#u16 := rfl
        have h28 : (1#16#uscalar : U16) ≠ 28#u16 := by decide
        have h11 : (1#16#uscalar : U16) ≠ 11#u16 := by decide
        by_cases h4 : len = 4#usize <;> (simp [h4, h1, h28, h11]; try rfl)
      · have h1 : (28#16#uscalar : U16) ≠ 1#u16 := by decide
        have h28 : (28#16#uscalar : U16) = 28#u16 := rfl
        have h11 : (28#16#uscalar : U16) ≠ 11#u16 := by decide
        by_cases h16' : len = 16#usize <;> (simp [h16', h1, h28, h11]; try rfl)
      · have h1 : (11#16#uscalar : U16) ≠ 1#u16 := by decide
        have h28 : (11#16#uscalar : U16) ≠ 28#u16 := by decide
        have h11 : (11#16#uscalar : U16) = 11#u16 := rfl
        by_cases h5 : len < 5#usize <;> (simp [h5, h1, h28, h11]; try rfl)
      · rename_i hk1 hk28 hk11
        have h1' : kind ≠ 1#u16 := fun h => hk1 (by rw [h]; rfl)
        have h28' : kind ≠ 28#u16 := fun h => hk28 (by rw [h]; rfl)
        have h11' : kind ≠ 11#u16 := fun h => hk11 (by rw [h]; rfl)
        rw [bind_ok, ite_eq_right (by decide : ¬ false = true)]
        simp [h1', h28', h11']; rfl
    · simp [hc]; rfl

theorem dataRule_new_a (len off : Usize) :
    dns_message.DataRule.new 1#u16 1#u16 len off =
      if len = 4#usize then ok (.Ok .Opaque) else ok (.Err .Rdata) := by
  rw [dataRule_new_nonchars 1#u16 1#u16 len off (by decide) (by decide) (by decide)]
  have hrl : dns_message.rdata_layout 1#u16 1#u16 = ok none := rfl
  by_cases h : len = 4#usize <;> simp [h, hrl]

theorem dataRule_new_aaaa (len off : Usize) :
    dns_message.DataRule.new 28#u16 1#u16 len off =
      if len = 16#usize then ok (.Ok .Opaque) else ok (.Err .Rdata) := by
  rw [dataRule_new_nonchars 28#u16 1#u16 len off (by decide) (by decide) (by decide)]
  have hrl : dns_message.rdata_layout 28#u16 1#u16 = ok none := rfl
  by_cases h : len = 16#usize <;> simp [h, hrl]

theorem dataRule_new_wks (len off : Usize) :
    dns_message.DataRule.new 11#u16 1#u16 len off =
      if len < 5#usize then ok (.Err .Rdata) else ok (.Ok .Opaque) := by
  rw [dataRule_new_nonchars 11#u16 1#u16 len off (by decide) (by decide) (by decide)]
  have hrl : dns_message.rdata_layout 11#u16 1#u16 = ok none := rfl
  by_cases h : len < 5#usize <;> simp [h, hrl]

theorem dataRule_new_a6 (len off : Usize) :
    dns_message.DataRule.new 38#u16 1#u16 len off = ok (.Ok .A6) := by
  rw [dataRule_new_nonchars 38#u16 1#u16 len off (by decide) (by decide) (by decide)]
  simp

theorem dataRule_new_naptr (cls : U16) (len off : Usize) :
    dns_message.DataRule.new 35#u16 cls len off = ok (.Ok (.Naptr 4#u8 0#u8 0#u8)) := by
  rw [dataRule_new_nonchars 35#u16 cls len off (by decide) (by decide) (by decide)]
  simp


end DnsRData
