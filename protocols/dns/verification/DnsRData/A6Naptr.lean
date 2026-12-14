import DnsRData.NamesStage

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsRData

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

open DnsData (full rbyte runLoop)

/-! ## `DataRule::A6` and `DataRule::Naptr` -/

theorem loop_a6 (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (m : RM) (taken : Usize) (tbl : Dns.Table)
    (hs : m.stage = .Data) (ho : m.out = none) (hd : m.data = .A6)
    (hrep : TableRep m.lengths tbl) (hprior : Prior tbl m.offset.val) (h12 : 12 ≤ m.offset.val)
    (hE : m.record.data.end.val = rend) (hlt : m.offset.val < rend)
    (hlim : rend ≤ msg.length) (hmax : rend + 32 ≤ Usize.max)
    (hdrop : bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
      match Dns.decodeExtension wire(msg) true tbl .a6 m.offset.val rend with
      | .ok (_, tbl') =>
        t.val = taken.val + (rend - m.offset.val) ∧
        ∃ L', TableRep L' tbl' ∧
          Completed { m with offset := m.record.data.end, lengths := L' } m'
            (.Record (secOf m.section.val) m.record)
      | .error _ =>
        ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
          m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed := by
  let y := (msg.drop m.offset.val).take (rend - m.offset.val)
  have hylen : y.length = rend - m.offset.val := by simp [y]; omega
  have hcons := DnsName.window_cons msg m.offset.val rend hlt hlim
  obtain ⟨b0, hb0⟩ : ∃ b0, msg[m.offset.val]! = b0 := ⟨_, rfl⟩
  rw [hb0] at hcons
  have hob0 : Dns.octet wire(msg) m.offset.val = b0.val := by
    rw [← hb0]; exact DnsName.octet_wire msg m.offset.val (by omega)
  have hy_eq : y = b0 :: (msg.drop (m.offset.val + 1)).take (rend - (m.offset.val + 1)) := hcons
  have h1min : min (1#usize).val y.length = 1 := by show min 1 y.length = 1; omega
  by_cases h128 : 128 < b0.val
  · have hgt : b0 > 128#u8 := by simp only [GT.gt, UScalar.lt_equiv]; exact h128
    have hpb : dns_message.DataRule.plain_byte .A6 b0 m.offset = ok (.Err .Rdata, .A6) := by
      simp [dns_message.DataRule.plain_byte, dns_message.DataRule.a6_byte, hgt]
    have hb := data_byte_of_plain .A6 _ b0 m.offset m.lengths m.labels (fun _ h => by cases h) rfl _ hpb
    obtain ⟨mErr, hrb, hErrP⟩ : ∃ mErr : RM,
        rbyte { m with data := .A6 } b0 = ok mErr ∧
        (mErr.out = some (.Err .Rdata) ∧ mErr.stage = .Done ∧ mErr.opt_seen = m.opt_seen ∧
          mErr.section = m.section ∧ mErr.have = m.have ∧ mErr.fixed = m.fixed) :=
      ⟨_, (rbyte_plain { m with data := .A6 } b0 (.Failed .Rdata) hs ho (by simp only; omega) hb).1 .Rdata rfl,
        rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest 1#usize .A6 mErr hs ho hdrop
      (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega) (by rw [hd]; rfl)
      (by rw [hd]; simp [dns_message.DataRule.run_length]) (by decide)
      (fun sk _ => by rw [hd]; rfl)
      (fun i3 hi3 => by
        have hi : i3 = m.offset := UScalar.eq_of_val_eq (by rw [hi3, h1min]; simp)
        have h0 : y[min (1#usize).val y.length - 1]'(by omega) = b0 := by
          simp [h1min, hy_eq]
        rw [hi, h0]; exact hrb)
    refine ⟨t1, mErr, by rw [hstep, DnsData.loop_out mErr bytes t1 _ hErrP.1], ?_⟩
    simp only [Dns.decodeExtension, Dns.extensionLayout, hob0, h128, or_true, ↓reduceIte,
      Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    exact ⟨.Rdata, hErrP⟩
  · have hle128 : b0.val ≤ 128 := by omega
    have hngt : ¬ (b0 > 128#u8) := by
      simp only [GT.gt, UScalar.lt_equiv, show (128#u8 : U8).val = 128 from rfl]; omega
    obtain ⟨q8, hq8, hq8v⟩ := Library.ok_of_spec (U8.div_spec (x := b0) (y := 8#u8) (by decide))
    have hq8v' : q8.val = b0.val / 8 := by simpa using hq8v
    obtain ⟨suf, hsuf, hsufv⟩ := Library.ok_of_spec (U8.sub_spec (x := 16#u8) (y := q8) (by
      rw [hq8v']; simp; omega))
    have hsufv' : suf.val = 16 - b0.val / 8 := by simpa [hq8v'] using hsufv.1
    have harith : 1 + (128 - b0.val + 7) / 8 = 1 + suf.val := by omega
    obtain ⟨off1, hoff1, hoff1v⟩ := Library.ok_of_spec (Usize.add_spec (x := 1#usize)
      (y := UScalar.cast .Usize suf) (by rw [u8_to_usize_val]; scalar_tac))
    have hoff1v' : off1.val = 1 + suf.val := by rw [hoff1v, u8_to_usize_val]; rfl
    obtain ⟨nm, hnm, hnmv⟩ := DnsName.usize_add_some m.offset off1 (by rw [hoff1v']; omega)
    let lf : U8 := if b0 = 0#u8 then 0#u8 else 1#u8
    have hlfv : lf.val = if b0.val = 0 then 0 else 1 := by
      by_cases h0 : b0 = 0#u8
      · subst h0; rfl
      · have : b0.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
        simp [lf, h0, this]
    have hpb : dns_message.DataRule.plain_byte .A6 b0 m.offset =
        ok (.Ok (), .Names suf lf (.Fixed 0#u8) ⟨.Ok false, nm, 0#u8, 0#u8, none, 0#usize, .Refused⟩) := by
      simp only [dns_message.DataRule.plain_byte, dns_message.DataRule.a6_byte, hngt, ↓reduceIte,
        hq8, bind_ok, hsuf, lift, hoff1, hnm, dns_message.NameScan.new, lf]
      by_cases h0 : b0 = 0#u8 <;> simp [h0]
    have hb := data_byte_of_plain .A6 _ b0 m.offset m.lengths m.labels (fun _ h => by cases h) rfl _ hpb
    by_cases hlt1 : m.offset.val + 1 < rend
    · obtain ⟨o1, ho1, hm1⟩ := (rbyte_plain { m with data := .A6 } b0
        (.Names suf lf (.Fixed 0#u8) ⟨.Ok false, nm, 0#u8, 0#u8, none, 0#usize, .Refused⟩) hs ho
        (by simp only; omega) hb).2.1 (fun _ h => by cases h) (by simp only; omega)
      simp only at ho1
      obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest 1#usize .A6 _ hs ho hdrop
        (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega) (by rw [hd]; rfl)
        (by rw [hd]; simp [dns_message.DataRule.run_length]) (by decide)
        (fun sk _ => by rw [hd]; rfl)
        (fun i3 hi3 => by
          have hi : i3 = m.offset := UScalar.eq_of_val_eq (by rw [hi3, h1min]; simp)
          have h0 : y[min (1#usize).val y.length - 1]'(by omega) = b0 := by simp [h1min, hy_eq]
          rw [hi, h0]; exact hm1)
      have hdrop1 : bytes.val.drop t1.val = (msg.drop o1.val).take (rend - o1.val) ++ rest := by
        rw [ht1, h1min, ← List.drop_drop, hdrop,
          hcons, List.cons_append, List.drop_succ_cons, List.drop_zero, ho1]
      obtain ⟨tf, mf, hloop, hout⟩ := loop_names_gen msg bytes rest rend suf lf (.Fixed 0#u8) .Refused
        (fun p => p = rend)
        (fun fr hfr => by
          simp [dns_message.TailRule.finish, dns_message.whole] at hfr; subst hfr; simp)
        (fun m0 tk0 sc0 hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0 => by
          obtain ⟨t', m'', hrun', hout'⟩ := tail_fixed_spec m0 bytes tk0
            ((msg.drop m0.offset.val).take (rend - m0.offset.val)) rest 0#u8 sc0 hs0 ho0 hd0 hdr0
            (by simp; omega) (by rw [hE0]; simp; omega) (by simp; omega) hs10 hs30 hcnt0
          refine ⟨t', m'', hrun', ?_, ?_⟩
          · intro h; omega
          · intro _; exact hout'.2 (by simp; omega))
        { m with offset := o1, data := .Names suf lf (.Fixed 0#u8) ⟨.Ok false, nm, 0#u8, 0#u8, none, 0#usize, .Refused⟩ }
        t1 tbl nm (by simp only; omega) hs ho rfl hrep (fun e he => by simp only; have := hprior e he; omega)
        (by simp only; omega) hE (by simp only; omega) hlim (by omega) hdrop1 hs1 hs3 hcnt
      refine ⟨tf, mf, by rw [hstep, hloop], ?_⟩
      simp only [Dns.decodeExtension, Dns.extensionLayout, hob0, show ¬ (m.offset.val = rend ∨ b0.val > 128) by omega,
        ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, harith, Dns.RDataFormat.legacy, Bool.and_false]
      rw [show m.offset.val + (1 + suf.val) = o1.val + suf.val by omega, ← hlfv]
      by_cases hfit : o1.val + suf.val ≤ rend
      · simp only [show ¬ o1.val + suf.val > rend by omega, hfit, ↓reduceIte, compBool] at hout ⊢
        revert hout
        cases Dns.decodeRDataNames wire(msg) false rend lf.val (o1.val + suf.val) tbl with
        | error _ => exact id
        | ok r2 =>
          obtain ⟨ns, p, tbl2⟩ := r2
          rintro ⟨hok2, herr2⟩
          by_cases hpe : p = rend
          · simp only [Dns.expectEnd, hpe, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
            obtain ⟨htf, L2, hrep2, hcomp2⟩ := hok2 hpe
            exact ⟨by rw [htf, ht1, h1min]; omega, L2, hrep2, hcomp2⟩
          · simp only [Dns.expectEnd, hpe, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
            exact herr2 hpe
      · simp only [show o1.val + suf.val > rend by omega, hfit, ↓reduceIte] at hout ⊢
        exact hout
    · -- `rend = m.offset.val + 1`: only 1 byte of A6 RDATA -> fails!
      have hrend1 : rend = m.offset.val + 1 := by omega
      have hfin : dns_message.DataRule.finish (.Names suf lf (.Fixed 0#u8) ⟨.Ok false, nm, 0#u8, 0#u8, none, 0#usize, .Refused⟩) =
          ok (.Err .Rdata) := by
        by_cases h0 : b0 = 0#u8
        · have hs16 : suf ≠ 0#u8 := fun h => by rw [h, h0] at hsufv'; simp at hsufv'
          simp [dns_message.DataRule.finish, hs16]
        · have hl1 : lf ≠ 0#u8 := by simp [lf, h0]
          by_cases hs0 : suf = 0#u8 <;> simp [dns_message.DataRule.finish, hs0, hl1]
      obtain ⟨m1, hm1, -, herr1⟩ := (rbyte_plain { m with data := .A6 } b0
        (.Names suf lf (.Fixed 0#u8) ⟨.Ok false, nm, 0#u8, 0#u8, none, 0#usize, .Refused⟩) hs ho
        (by simp only; omega) hb).2.2 (fun _ h => by cases h) (by simp only; omega) hs1 hs3 hcnt (.Err .Rdata) hfin
      obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr1 .Rdata rfl
      obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest 1#usize .A6 m1 hs ho hdrop
        (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega) (by rw [hd]; rfl)
        (by rw [hd]; simp [dns_message.DataRule.run_length]) (by decide)
        (fun sk _ => by rw [hd]; rfl)
        (fun i3 hi3 => by
          have hi : i3 = m.offset := UScalar.eq_of_val_eq (by rw [hi3, h1min]; simp)
          have h0 : y[min (1#usize).val y.length - 1]'(by omega) = b0 := by simp [h1min, hy_eq]
          rw [hi, h0]; exact hm1)
      refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1], ?_⟩
      simp only [Dns.decodeExtension, Dns.extensionLayout, hob0, show ¬ (m.offset.val = rend ∨ b0.val > 128) by omega,
        ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, harith, Dns.RDataFormat.legacy, Bool.and_false]
      by_cases h0 : b0.val = 0
      · have hgt1 : m.offset.val + (1 + suf.val) > rend := by omega
        simp only [hgt1, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
        exact ⟨.Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩
      · by_cases hs0 : suf.val = 0
        · have hfail : Dns.decodeName wire(msg) [] rend rend = .error .nameOutOfBounds := by
            rw [DnsName.decodeName_eq, Dns.readLabels]; simp
          have hreq : m.offset.val + (1 + suf.val) = rend := by omega
          simp only [hreq, show ¬ rend > rend by omega, h0, ↓reduceIte,
            Dns.decodeRDataNames, Bool.false_eq_true, hfail, Bind.bind, Except.bind]
          exact ⟨.Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩
        · have hgt1 : m.offset.val + (1 + suf.val) > rend := by omega
          simp only [hgt1, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
          exact ⟨.Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩

/-- One character-string step inside `DataRule::Naptr` (for string `st ∈ {0, 1, 2}`). -/
theorem loop_naptr_str (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (m : RM) (taken : Usize) (s : U8) (hs_lt : s.val < 3)
    (hs : m.stage = .Data) (ho : m.out = none) (hd : m.data = .Naptr 0#u8 0#u8 s)
    (hE : m.record.data.end.val = rend) (hlt : m.offset.val < rend)
    (hlim : rend ≤ msg.length) (hmax : rend + 1 ≤ Usize.max)
    (hdrop : bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16) :
    match Dns.decodeCharString wire(msg) rend m.offset.val with
    | .error _ =>
      ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
        ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
          m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed
    | .ok (_, p) =>
      (p = rend →
        ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
          ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
            m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed) ∧
      (p < rend →
        ∃ (t1 o1 : Usize) (s1 : U8), t1.val = taken.val + (p - m.offset.val) ∧ o1.val = p ∧
          s1.val = s.val + 1 ∧
          runLoop m bytes taken true = runLoop { m with
            offset := o1,
            data := if s.val = 2 then .Names 0#u8 1#u8 (.Fixed 0#u8) ⟨.Ok false, o1, 0#u8, 0#u8, none, 0#usize, .Allowed⟩
                    else .Naptr 0#u8 0#u8 s1 } bytes t1 true) := by
  let y := (msg.drop m.offset.val).take (rend - m.offset.val)
  have hylen : y.length = rend - m.offset.val := by simp [y]; omega
  have hcons := DnsName.window_cons msg m.offset.val rend hlt hlim
  obtain ⟨b0, hb0⟩ : ∃ b0, msg[m.offset.val]! = b0 := ⟨_, rfl⟩
  rw [hb0] at hcons
  have hob0 : Dns.octet wire(msg) m.offset.val = b0.val := by
    rw [← hb0]; exact DnsName.octet_wire msg m.offset.val (by omega)
  have hy_eq : y = b0 :: (msg.drop (m.offset.val + 1)).take (rend - (m.offset.val + 1)) := hcons
  let s1 := core.num.U8.saturating_add s 1#u8
  have hs1v : s1.val = s.val + 1 := by
    rw [core.num.U8.saturating_add_val_eq]; simp [U8.max_eq]; omega
  have hsk0 : dns_message.DataRule.skip (.Naptr 0#u8 0#u8 s) 0#usize = ok (.Naptr 0#u8 0#u8 s) := by
    have hss0 : core.num.U8.saturating_sub 0#u8 (UScalar.cast .U8 0#usize) = 0#u8 :=
      UScalar.eq_of_val_eq (by rw [DnsName.u8_sat_sub_val]; simp)
    simp [dns_message.DataRule.skip, lift, hss0]
  have hrl1 : dns_message.DataRule.run_length (.Naptr 0#u8 0#u8 s) = ok 1#usize := by
    simp [dns_message.DataRule.run_length]
  have h1min : min (1#usize).val y.length = 1 := by show min 1 y.length = 1; omega
  by_cases hb0z : b0 = 0#u8
  · -- Empty string: `p = m.offset.val + 1`.
    have hb0v : b0.val = 0 := by rw [hb0z]; rfl
    have hcs : Dns.decodeCharString wire(msg) rend m.offset.val = .ok ([], m.offset.val + 1) := by
      simp [Dns.decodeCharString, hlt, hob0, hb0v, show m.offset.val + 1 ≤ rend by omega, Dns.slice]
    rw [hcs]
    obtain ⟨o1, ho1, ho1v⟩ := DnsData.usize_succ_some m.offset (by omega)
    let rNext : dns_message.DataRule :=
      if s.val = 2 then .Names 0#u8 1#u8 (.Fixed 0#u8) ⟨.Ok false, o1, 0#u8, 0#u8, none, 0#usize, .Allowed⟩
      else .Naptr 0#u8 0#u8 s1
    have hpb : dns_message.DataRule.plain_byte (.Naptr 0#u8 0#u8 s) b0 m.offset = ok (.Ok (), rNext) := by
      by_cases hs2 : s.val = 2
      · have hs13 : s1 = 3#u8 := UScalar.eq_of_val_eq (by rw [hs1v, hs2]; rfl)
        simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hb0z,
          s1, hs13, ho1, core.option.Option.ok_or, Library.result_branch_ok, dns_message.NameScan.new,
          rNext, hs2]
      · have hs13 : s1 ≠ 3#u8 := fun h => hs2 (by
          have := congrArg UScalar.val h; rw [hs1v] at this; simp at this; omega)
        simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hb0z,
          s1, hs13, rNext, hs2]
    have hb := data_byte_of_plain _ _ b0 m.offset m.lengths m.labels (fun _ h => by cases h) rfl _ hpb
    constructor
    · intro hpe
      have hfin : dns_message.DataRule.finish rNext = ok (.Err .Rdata) := by
        by_cases hs2 : s.val = 2 <;> simp [rNext, hs2, dns_message.DataRule.finish]
      obtain ⟨m1, hm1, -, herr1⟩ := (rbyte_plain { m with data := .Naptr 0#u8 0#u8 s } b0 rNext hs ho
        (by simp only; omega) hb).2.2 (by intro e h; by_cases hs2 : s.val = 2 <;> simp [rNext, hs2] at h)
        (by simp only; omega) hs1 hs3 hcnt (.Err .Rdata) hfin
      obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr1 .Rdata rfl
      obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest 1#usize (.Naptr 0#u8 0#u8 s) m1
        hs ho hdrop (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega)
        (by rw [hd]; rfl) (by rw [hd]; exact hrl1) (by decide)
        (fun sk hsk => by
          have : sk = 0#usize := UScalar.eq_of_val_eq (by rw [hsk, h1min]; rfl)
          rw [this, hd]; exact hsk0)
        (fun i3 hi3 => by
          have hi : i3 = m.offset := UScalar.eq_of_val_eq (by rw [hi3, h1min]; simp)
          have h0 : y[min (1#usize).val y.length - 1]'(by omega) = b0 := by simp [h1min, hy_eq]
          rw [hi, h0]; exact hm1)
      exact ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
        .Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩
    · intro hlt1
      obtain ⟨v, hvv, hm1⟩ := (rbyte_plain { m with data := .Naptr 0#u8 0#u8 s } b0 rNext hs ho
        (by simp only; omega) hb).2.1 (by intro e h; by_cases hs2 : s.val = 2 <;> simp [rNext, hs2] at h)
        (by simp only; omega)
      simp only at hvv
      have hvo : v = o1 := UScalar.eq_of_val_eq (by rw [hvv, ho1v])
      subst hvo
      obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest 1#usize (.Naptr 0#u8 0#u8 s) _
        hs ho hdrop (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega)
        (by rw [hd]; rfl) (by rw [hd]; exact hrl1) (by decide)
        (fun sk hsk => by
          have : sk = 0#usize := UScalar.eq_of_val_eq (by rw [hsk, h1min]; rfl)
          rw [this, hd]; exact hsk0)
        (fun i3 hi3 => by
          have hi : i3 = m.offset := UScalar.eq_of_val_eq (by rw [hi3, h1min]; simp)
          have h0 : y[min (1#usize).val y.length - 1]'(by omega) = b0 := by simp [h1min, hy_eq]
          rw [hi, h0]; exact hm1)
      exact ⟨t1, v, s1, by rw [ht1, h1min]; omega, ho1v, hs1v, hstep⟩
  · -- Non-empty string (`b0.val > 0`): 1 byte length, then `min b0.val (rend - offset - 1)` bytes payload!
    have hb0pos : 0 < b0.val := by
      rcases Nat.eq_zero_or_pos b0.val with h | h
      · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hb0z
      · exact h
    have hpb0 : dns_message.DataRule.plain_byte (.Naptr 0#u8 0#u8 s) b0 m.offset =
        ok (.Ok (), .Naptr 0#u8 b0 s1) := by
      simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hb0z, s1]
    have hb0_rule := data_byte_of_plain _ _ b0 m.offset m.lengths m.labels (fun _ h => by cases h) rfl _ hpb0
    by_cases hlt1 : m.offset.val + 1 < rend
    · obtain ⟨o1, ho1v, hm1⟩ := (rbyte_plain { m with data := .Naptr 0#u8 0#u8 s } b0 (.Naptr 0#u8 b0 s1)
        hs ho (by simp only; omega) hb0_rule).2.1 (fun _ h => by cases h) (by simp only; omega)
      simp only at ho1v
      obtain ⟨t1, ht1, hstep1⟩ := run_loop_plain_step m bytes taken y rest 1#usize (.Naptr 0#u8 0#u8 s) _
        hs ho hdrop (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega)
        (by rw [hd]; rfl) (by rw [hd]; exact hrl1) (by decide)
        (fun sk hsk => by
          have : sk = 0#usize := UScalar.eq_of_val_eq (by rw [hsk, h1min]; rfl)
          rw [this, hd]; exact hsk0)
        (fun i3 hi3 => by
          have hi : i3 = m.offset := UScalar.eq_of_val_eq (by rw [hi3, h1min]; simp)
          have h0 : y[min (1#usize).val y.length - 1]'(by omega) = b0 := by simp [h1min, hy_eq]
          rw [hi, h0]; exact hm1)
      let y1 := (msg.drop (m.offset.val + 1)).take (rend - (m.offset.val + 1))
      have hy1len : y1.length = rend - (m.offset.val + 1) := by simp [y1]; omega
      have hdrop1 : bytes.val.drop t1.val = y1 ++ rest := by
        rw [ht1, h1min, ← List.drop_drop, hdrop,
          hcons, List.cons_append, List.drop_succ_cons, List.drop_zero]
      let rl : Usize := UScalar.cast .Usize b0
      have hrlv : rl.val = b0.val := u8_to_usize_val b0
      have hrl_b0 : dns_message.DataRule.run_length (.Naptr 0#u8 b0 s1) = ok rl := by
        have hne0 : rl ≠ 0#usize := fun h => by
          have := congrArg UScalar.val h; rw [hrlv] at this; simp at this; omega
        simp [dns_message.DataRule.run_length, rl, hne0]
      let cnt := min b0.val y1.length
      have hcnt0 : 0 < cnt := by simp only [cnt]; omega
      have hb0255 : b0.val < 256 := by scalar_tac
      let b1 : U8 := mkU8 (b0.val - (cnt - 1))
      have hb1v : b1.val = b0.val - (cnt - 1) := mkU8_val _ (by omega)
      have hb1nz : b1 ≠ 0#u8 := fun h => by
        have := congrArg UScalar.val h; rw [hb1v] at this; simp at this; omega
      have hsk_b0 : ∀ sk : Usize, sk.val = min rl.val y1.length - 1 →
          dns_message.DataRule.skip (.Naptr 0#u8 b0 s1) sk = ok (.Naptr 0#u8 b1 s1) := by
        intro sk hsk
        have heq : core.num.U8.saturating_sub b0 (UScalar.cast .U8 sk) = b1 := by
          apply UScalar.eq_of_val_eq
          rw [DnsName.u8_sat_sub_val, u8_cast_val sk (by rw [hsk, hrlv]; omega), hsk, hrlv, hb1v]
        simp [dns_message.DataRule.skip, lift, heq]
      obtain ⟨i30, hi30⟩ : ∃ i30 : Usize, i30.val = o1.val + (cnt - 1) :=
        ⟨mkUsize (o1.val + (cnt - 1)), mkUsize_val _ (by omega)⟩
      by_cases hfit : m.offset.val + 1 + b0.val ≤ rend
      · have hcs : Dns.decodeCharString wire(msg) rend m.offset.val =
            .ok (Dns.slice wire(msg) (m.offset.val + 1) b0.val, m.offset.val + 1 + b0.val) := by
          simp [Dns.decodeCharString, hlt, hob0, hfit]
        rw [hcs]
        have hcnt_eq : cnt = b0.val := Nat.min_eq_left (by omega)
        have hb1_1 : b1 = 1#u8 := UScalar.eq_of_val_eq (by rw [hb1v, hcnt_eq]; show _ = 1; omega)
        obtain ⟨o2, ho2, ho2v⟩ := DnsData.usize_succ_some i30 (by omega)
        let rNext : dns_message.DataRule :=
          if s.val = 2 then .Names 0#u8 1#u8 (.Fixed 0#u8) ⟨.Ok false, o2, 0#u8, 0#u8, none, 0#usize, .Allowed⟩
          else .Naptr 0#u8 0#u8 s1
        have hpb2 : ∀ x : U8, dns_message.DataRule.plain_byte (.Naptr 0#u8 b1 s1) x i30 = ok (.Ok (), rNext) := by
          intro x
          have hsub0 : core.num.U8.saturating_sub b1 1#u8 = 0#u8 := by rw [hb1_1]; decide
          by_cases hs2 : s.val = 2
          · have hs13 : s1 = 3#u8 := UScalar.eq_of_val_eq (by rw [hs1v, hs2]; rfl)
            simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hb1nz,
              hsub0, hs13, ho2, core.option.Option.ok_or, Library.result_branch_ok,
              dns_message.NameScan.new, rNext, hs2]
          · have hs13 : s1 ≠ 3#u8 := fun h => hs2 (by
              have := congrArg UScalar.val h; rw [hs1v] at this; simp at this; omega)
            simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hb1nz,
              hsub0, hs13, rNext, hs2]
        have hb2 := data_byte_of_plain _ _ (y1[cnt - 1]'(by omega)) i30 m.lengths m.labels
          (fun _ h => by cases h) rfl _ (hpb2 _)
        constructor
        · intro hpe
          have hfin : dns_message.DataRule.finish rNext = ok (.Err .Rdata) := by
            by_cases hs2 : s.val = 2 <;> simp [rNext, hs2, dns_message.DataRule.finish]
          obtain ⟨m2, hm2, -, herr2⟩ := (rbyte_plain { m with offset := i30, data := .Naptr 0#u8 b1 s1 }
            (y1[cnt - 1]'(by omega)) rNext hs ho (by simp only; rw [hi30]; omega) hb2).2.2
            (by intro e h; by_cases hs2 : s.val = 2 <;> simp [rNext, hs2] at h)
            (by simp only; rw [hi30, hcnt_eq, ho1v, hE]; omega) hs1 hs3 hcnt (.Err .Rdata) hfin
          obtain ⟨hout2, hst2, hopt2, hsec2, hhv2, hfx2⟩ := herr2 .Rdata rfl
          obtain ⟨t2, ht2, hstep2⟩ := run_loop_plain_step { m with offset := o1, data := .Naptr 0#u8 b0 s1 }
            bytes t1 y1 rest rl (.Naptr 0#u8 b1 s1) m2 hs ho hdrop1 (by omega)
            (by simp only; rw [hE, hy1len, ho1v]; omega) (by simp only; rw [hy1len, ho1v]; omega)
            rfl hrl_b0 (by omega) hsk_b0
            (fun i3 hi3 => by
              have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
              rw [this]; simpa [hrlv] using hm2)
          exact ⟨t2, m2, by rw [hstep1, hstep2, DnsData.loop_out m2 bytes t2 _ hout2],
            .Rdata, hout2, hst2, hopt2, hsec2, hhv2, hfx2⟩
        · intro hplt
          obtain ⟨v, hvv, hm2⟩ := (rbyte_plain { m with offset := i30, data := .Naptr 0#u8 b1 s1 }
            (y1[cnt - 1]'(by omega)) rNext hs ho (by simp only; rw [hi30]; omega) hb2).2.1
            (by intro e h; by_cases hs2 : s.val = 2 <;> simp [rNext, hs2] at h)
            (by simp only; rw [hi30, hcnt_eq, ho1v, hE]; omega)
          simp only at hvv
          have hvo2 : v = o2 := UScalar.eq_of_val_eq (by rw [hvv, ho2v])
          subst hvo2
          obtain ⟨t2, ht2, hstep2⟩ := run_loop_plain_step { m with offset := o1, data := .Naptr 0#u8 b0 s1 }
            bytes t1 y1 rest rl (.Naptr 0#u8 b1 s1) _ hs ho hdrop1 (by omega)
            (by simp only; rw [hE, hy1len, ho1v]; omega) (by simp only; rw [hy1len, ho1v]; omega)
            rfl hrl_b0 (by omega) hsk_b0
            (fun i3 hi3 => by
              have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
              rw [this]; simpa [hrlv] using hm2)
          exact ⟨t2, v, s1,
            by rw [ht2, ht1, hrlv, show min b0.val y1.length = b0.val from hcnt_eq, h1min]; omega,
            by rw [ho2v, hi30, ho1v, hcnt_eq]; omega, hs1v, by rw [hstep1, hstep2]⟩
      · -- String runs past `rend`!
        have hcs : Dns.decodeCharString wire(msg) rend m.offset.val = .error .characterStringPastEnd := by
          simp [Dns.decodeCharString, hlt, hob0, hfit]
        rw [hcs]
        have hcnt_eq : cnt = y1.length := Nat.min_eq_right (by omega)
        let b2 := core.num.U8.saturating_sub b1 1#u8
        have hb2nz : b2 ≠ 0#u8 := fun h => by
          have := congrArg UScalar.val h; rw [DnsName.u8_sat_sub_val, hb1v, hcnt_eq, hy1len] at this
          simp at this; omega
        have hpb2 : ∀ x : U8, dns_message.DataRule.plain_byte (.Naptr 0#u8 b1 s1) x i30 =
            ok (.Ok (), .Naptr 0#u8 b2 s1) := by
          intro x; simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hb1nz, b2, hb2nz]
        have hb2 := data_byte_of_plain _ _ (y1[cnt - 1]'(by omega)) i30 m.lengths m.labels
          (fun _ h => by cases h) rfl _ (hpb2 _)
        obtain ⟨m2, hm2, -, herr2⟩ := (rbyte_plain { m with offset := i30, data := .Naptr 0#u8 b1 s1 }
          (y1[cnt - 1]'(by omega)) (.Naptr 0#u8 b2 s1) hs ho (by simp only; rw [hi30]; omega) hb2).2.2
          (fun _ h => by cases h) (by simp only; rw [hi30, hcnt_eq, hy1len, ho1v, hE]; omega) hs1 hs3 hcnt
          (.Err .Rdata) rfl
        obtain ⟨hout2, hst2, hopt2, hsec2, hhv2, hfx2⟩ := herr2 .Rdata rfl
        obtain ⟨t2, ht2, hstep2⟩ := run_loop_plain_step { m with offset := o1, data := .Naptr 0#u8 b0 s1 }
          bytes t1 y1 rest rl (.Naptr 0#u8 b1 s1) m2 hs ho hdrop1 (by omega)
          (by simp only; rw [hE, hy1len, ho1v]; omega) (by simp only; rw [hy1len, ho1v]; omega)
          rfl hrl_b0 (by omega) hsk_b0
          (fun i3 hi3 => by
            have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
            rw [this]; simpa [hrlv] using hm2)
        exact ⟨t2, m2, by rw [hstep1, hstep2, DnsData.loop_out m2 bytes t2 _ hout2],
          .Rdata, hout2, hst2, hopt2, hsec2, hhv2, hfx2⟩
    · -- Only 1 byte left (`rend = offset + 1`), but `b0 > 0` -> string runs past end!
      have hcs : Dns.decodeCharString wire(msg) rend m.offset.val = .error .characterStringPastEnd := by
        simp [Dns.decodeCharString, hlt, hob0, show ¬ m.offset.val + 1 + b0.val ≤ rend by omega]
      rw [hcs]
      obtain ⟨m1, hm1, -, herr1⟩ := (rbyte_plain { m with data := .Naptr 0#u8 0#u8 s } b0
        (.Naptr 0#u8 b0 s1) hs ho (by simp only; omega) hb0_rule).2.2 (fun _ h => by cases h)
        (by simp only; omega) hs1 hs3 hcnt (.Err .Rdata) rfl
      obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr1 .Rdata rfl
      obtain ⟨t1, ht1, hstep1⟩ := run_loop_plain_step m bytes taken y rest 1#usize (.Naptr 0#u8 0#u8 s) m1
        hs ho hdrop (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega)
        (by rw [hd]; rfl) (by rw [hd]; exact hrl1) (by decide)
        (fun sk hsk => by
          have : sk = 0#usize := UScalar.eq_of_val_eq (by rw [hsk, h1min]; rfl)
          rw [this, hd]; exact hsk0)
        (fun i3 hi3 => by
          have hi : i3 = m.offset := UScalar.eq_of_val_eq (by rw [hi3, h1min]; simp)
          have h0 : y[min (1#usize).val y.length - 1]'(by omega) = b0 := by simp [h1min, hy_eq]
          rw [hi, h0]; exact hm1)
      exact ⟨t1, m1, by rw [hstep1, DnsData.loop_out m1 bytes t1 _ hout1],
        .Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩

theorem loop_naptr (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (m : RM) (taken : Usize) (tbl : Dns.Table)
    (hs : m.stage = .Data) (ho : m.out = none) (hd : m.data = .Naptr 4#u8 0#u8 0#u8)
    (hrep : TableRep m.lengths tbl) (hprior : Prior tbl m.offset.val) (h12 : 12 ≤ m.offset.val)
    (hE : m.record.data.end.val = rend) (hlt : m.offset.val < rend)
    (hlim : rend ≤ msg.length) (hmax : rend + 32 ≤ Usize.max)
    (hdrop : bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
      match Dns.decodeExtension wire(msg) true tbl .naptr m.offset.val rend with
      | .ok (_, tbl') =>
        t.val = taken.val + (rend - m.offset.val) ∧
        ∃ L', TableRep L' tbl' ∧
          Completed { m with offset := m.record.data.end, lengths := L' } m'
            (.Record (secOf m.section.val) m.record)
      | .error _ =>
        ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
          m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed := by
  let y := (msg.drop m.offset.val).take (rend - m.offset.val)
  have hylen : y.length = rend - m.offset.val := by simp [y]; omega
  let cnt := min 4 y.length
  have hcnt0 : 0 < cnt := by simp only [cnt]; omega
  let sk1 : U8 := mkU8 (4 - (cnt - 1))
  have hsk1v : sk1.val = 4 - (cnt - 1) := mkU8_val _ (by omega)
  have hsk1nz : sk1 ≠ 0#u8 := fun h => by
    have := congrArg UScalar.val h; rw [hsk1v] at this; simp at this; omega
  let sk2 := core.num.U8.saturating_sub sk1 1#u8
  have hsk2v : sk2.val = 4 - cnt := by rw [DnsName.u8_sat_sub_val, hsk1v]; simp; omega
  have hrl4 : dns_message.DataRule.run_length (.Naptr 4#u8 0#u8 0#u8) = ok 4#usize := by
    have h4c : UScalar.cast .Usize 4#u8 = 4#usize := UScalar.eq_of_val_eq (by rw [u8_to_usize_val]; rfl)
    simp [dns_message.DataRule.run_length, h4c, show (4#usize : Usize) ≠ 0#usize by decide]
  have hsk_fn : ∀ sk : Usize, sk.val = min (4#usize).val y.length - 1 →
      dns_message.DataRule.skip (.Naptr 4#u8 0#u8 0#u8) sk = ok (.Naptr sk1 0#u8 0#u8) := by
    intro sk hsk
    have heq : core.num.U8.saturating_sub 4#u8 (UScalar.cast .U8 sk) = sk1 := by
      apply UScalar.eq_of_val_eq
      rw [DnsName.u8_sat_sub_val, u8_cast_val sk (by rw [hsk]; simp; omega), hsk, hsk1v]; rfl
    simp [dns_message.DataRule.skip, lift, heq]
  have hpb : ∀ (x : U8) (o : Usize),
      dns_message.DataRule.plain_byte (.Naptr sk1 0#u8 0#u8) x o = ok (.Ok (), .Naptr sk2 0#u8 0#u8) := by
    intro x o; simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hsk1nz, sk2]
  obtain ⟨i30, hi30⟩ : ∃ i30 : Usize, i30.val = m.offset.val + (cnt - 1) :=
    ⟨mkUsize (m.offset.val + (cnt - 1)), mkUsize_val _ (by omega)⟩
  have hcs_bounds : ∀ p q a, Dns.decodeCharString wire(msg) rend p = .ok (a, q) → p < q ∧ q ≤ rend := by
    intro p q a h; simp only [Dns.decodeCharString] at h
    split at h
    · rename_i hc; simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; omega
    · cases h
  by_cases hlt4 : m.offset.val + 4 < rend
  · have hcnt_eq : cnt = 4 := Nat.min_eq_left (by omega)
    have h4min : min (4#usize).val y.length = 4 := by show min 4 y.length = 4; omega
    have hsk2z : sk2 = 0#u8 := UScalar.eq_of_val_eq (by rw [hsk2v, hcnt_eq]; rfl)
    obtain ⟨o4, ho4v, hm4⟩ := (rbyte_plain { m with offset := i30, data := .Naptr sk1 0#u8 0#u8 }
      (y[cnt - 1]'(by omega)) (.Naptr sk2 0#u8 0#u8) hs ho (by simp only; rw [hi30]; omega)
      (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) rfl _ (hpb _ _))).2.1
      (fun _ h => by cases h) (by simp only; rw [hi30, hcnt_eq, hE]; omega)
    simp only at ho4v
    obtain ⟨t4, ht4, hstep4⟩ := run_loop_plain_step m bytes taken y rest 4#usize (.Naptr sk1 0#u8 0#u8) _
      hs ho hdrop (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega)
      (by rw [hd]; rfl) (by rw [hd]; exact hrl4) (by decide) (by rw [hd]; exact hsk_fn)
      (fun i3 hi3 => by
        have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30]; rfl)
        rw [this]; exact hm4)
    rw [hsk2z] at hstep4
    have hdrop4 : bytes.val.drop t4.val = (msg.drop o4.val).take (rend - o4.val) ++ rest := by
      rw [ht4, h4min, ← List.drop_drop, hdrop,
        List.drop_append_of_le_length (by rw [hylen]; omega), List.drop_take, List.drop_drop,
        show o4.val = m.offset.val + 4 by omega, show rend - m.offset.val - 4 = rend - (m.offset.val + 4) by omega]
    have hstr1 := loop_naptr_str msg bytes rest rend { m with offset := o4, data := .Naptr 0#u8 0#u8 0#u8 }
      t4 0#u8 (by decide) hs ho rfl hE (by simp only; omega) hlim (by omega) hdrop4 hs1 hs3 hcnt
    simp only [show o4.val = m.offset.val + 4 by omega] at hstr1
    simp only [Dns.decodeExtension, Dns.extensionLayout, show ¬ m.offset.val + 4 > rend by omega,
      ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, Dns.RDataFormat.legacy, Bool.and_true]
    revert hstr1
    cases hc1 : Dns.decodeCharString wire(msg) rend (m.offset.val + 4) with
    | error _ =>
      rintro ⟨t', m', hrun', herr'⟩
      exact ⟨t', m', by rw [hstep4, hrun'], herr'⟩
    | ok r1 =>
      dsimp only
      obtain ⟨_, p1⟩ := r1
      have hp1b := hcs_bounds _ _ _ hc1
      rintro ⟨hp1_eq, hp1_lt⟩
      by_cases hp1e : p1 = rend
      · obtain ⟨t', m', hrun', herr'⟩ := hp1_eq hp1e
        have hc2 : Dns.decodeCharString wire(msg) rend p1 = .error .characterStringPastEnd := by
          simp [Dns.decodeCharString, hp1e]
        simp only [hc2, Bind.bind, Except.bind]
        exact ⟨t', m', by rw [hstep4, hrun'], herr'⟩
      · obtain ⟨t5, o5, s1, ht5, ho5, hs1v, hstep5⟩ := hp1_lt (by omega)
        simp only [show ¬ (0#u8 : U8).val = 2 by decide, ↓reduceIte] at hstep5
        have hs1e : s1 = 1#u8 := UScalar.eq_of_val_eq (by simpa using hs1v)
        subst hs1e
        have ho4' : o4.val = m.offset.val + 4 := by rw [ho4v, hi30]; simp only [hcnt_eq]
        have hdrop5 : bytes.val.drop t5.val = (msg.drop o5.val).take (rend - o5.val) ++ rest := by
          have ha1 : o4.val + (p1 - (m.offset.val + 4)) = o5.val := by rw [ho4', ho5]; omega
          have ha2 : rend - o4.val - (p1 - (m.offset.val + 4)) = rend - o5.val := by rw [ho4', ho5]; omega
          have hl1 : p1 - (m.offset.val + 4) ≤ ((msg.drop o4.val).take (rend - o4.val)).length := by
            simp only [List.length_take, List.length_drop]; rw [ho4']; omega
          rw [ht5, ← List.drop_drop, hdrop4, List.drop_append_of_le_length hl1,
            List.drop_take, List.drop_drop, ha1, ha2]
        have hstr2 := loop_naptr_str msg bytes rest rend { m with offset := o5, data := .Naptr 0#u8 0#u8 1#u8 }
          t5 1#u8 (by decide) hs ho rfl hE (by simp only; omega) hlim (by omega) hdrop5 hs1 hs3 hcnt
        simp only [ho5] at hstr2
        revert hstr2
        cases hc2 : Dns.decodeCharString wire(msg) rend p1 with
        | error _ =>
          rintro ⟨t', m', hrun', herr'⟩
          exact ⟨t', m', by rw [hstep4, hstep5, hrun'], herr'⟩
        | ok r2 =>
          dsimp only
          obtain ⟨_, p2⟩ := r2
          have hp2b := hcs_bounds _ _ _ hc2
          rintro ⟨hp2_eq, hp2_lt⟩
          by_cases hp2e : p2 = rend
          · obtain ⟨t', m', hrun', herr'⟩ := hp2_eq hp2e
            have hc3 : Dns.decodeCharString wire(msg) rend p2 = .error .characterStringPastEnd := by
              simp [Dns.decodeCharString, hp2e]
            simp only [hc3, Bind.bind, Except.bind]
            exact ⟨t', m', by rw [hstep4, hstep5, hrun'], herr'⟩
          · obtain ⟨t6, o6, s2, ht6, ho6, hs2v, hstep6⟩ := hp2_lt (by omega)
            simp only [show ¬ (1#u8 : U8).val = 2 by decide, ↓reduceIte] at hstep6
            have hs2e : s2 = 2#u8 := UScalar.eq_of_val_eq (by simpa using hs2v)
            subst hs2e
            have hdrop6 : bytes.val.drop t6.val = (msg.drop o6.val).take (rend - o6.val) ++ rest := by
              have ha1 : o5.val + (p2 - p1) = o6.val := by rw [ho5, ho6]; omega
              have ha2 : rend - o5.val - (p2 - p1) = rend - o6.val := by rw [ho5, ho6]; omega
              have hl1 : p2 - p1 ≤ ((msg.drop o5.val).take (rend - o5.val)).length := by
                simp only [List.length_take, List.length_drop]; rw [ho5]; omega
              rw [ht6, ← List.drop_drop, hdrop5, List.drop_append_of_le_length hl1,
                List.drop_take, List.drop_drop, ha1, ha2]
            have hstr3 := loop_naptr_str msg bytes rest rend { m with offset := o6, data := .Naptr 0#u8 0#u8 2#u8 }
              t6 2#u8 (by decide) hs ho rfl hE (by simp only; omega) hlim (by omega) hdrop6 hs1 hs3 hcnt
            simp only [ho6] at hstr3
            revert hstr3
            cases hc3 : Dns.decodeCharString wire(msg) rend p2 with
            | error _ =>
              rintro ⟨t', m', hrun', herr'⟩
              exact ⟨t', m', by rw [hstep4, hstep5, hstep6, hrun'], herr'⟩
            | ok r3 =>
              dsimp only
              obtain ⟨_, p3⟩ := r3
              have hp3b := hcs_bounds _ _ _ hc3
              rintro ⟨hp3_eq, hp3_lt⟩
              have hpref : m.offset.val + (p3 - m.offset.val) = p3 := by omega
              simp only [hpref, show ¬ p3 > rend by omega, ↓reduceIte]
              by_cases hp3e : p3 = rend
              · obtain ⟨t', m', hrun', herr'⟩ := hp3_eq hp3e
                have hfail : Dns.decodeName wire(msg) tbl rend p3 = .error .nameOutOfBounds := by
                  rw [DnsName.decodeName_eq, Dns.readLabels]; simp [hp3e]
                simp only [Dns.decodeRDataNames, ↓reduceIte, hfail, Bind.bind, Except.bind]
                exact ⟨t', m', by rw [hstep4, hstep5, hstep6, hrun'], herr'⟩
              · obtain ⟨t7, o7, _, ht7, ho7, _, hstep7⟩ := hp3_lt (by omega)
                have hstep7' : runLoop { m with offset := o6, data := .Naptr 0#u8 0#u8 2#u8 } bytes t6 true =
                    runLoop { m with offset := o7, data := .Names 0#u8 1#u8 (.Fixed 0#u8) ⟨.Ok false, o7, 0#u8, 0#u8, none, 0#usize, .Allowed⟩ }
                      bytes t7 true := by
                  simpa [show (2#u8 : U8).val = 2 from rfl] using hstep7
                have hdrop7 : bytes.val.drop t7.val = (msg.drop o7.val).take (rend - o7.val) ++ rest := by
                  have ha1 : o6.val + (p3 - p2) = o7.val := by rw [ho6, ho7]; omega
                  have ha2 : rend - o6.val - (p3 - p2) = rend - o7.val := by rw [ho6, ho7]; omega
                  have hl1 : p3 - p2 ≤ ((msg.drop o6.val).take (rend - o6.val)).length := by
                    simp only [List.length_take, List.length_drop]; rw [ho6]; omega
                  rw [ht7, ← List.drop_drop, hdrop6, List.drop_append_of_le_length hl1,
                    List.drop_take, List.drop_drop, ha1, ha2]
                obtain ⟨tf, mf, hloop, hout⟩ := loop_names_zero_skip msg bytes rest rend (.Fixed 0#u8) .Allowed
                  (fun p => p = rend)
                  (fun fr hfr => by simp [dns_message.TailRule.finish, dns_message.whole] at hfr; subst hfr; simp)
                  (fun m0 tk0 sc0 hs0 ho0 hd0 hE0 hlt0 hdr0 hs10 hs30 hcnt0 => by
                    obtain ⟨t', m'', hrun', hout'⟩ := tail_fixed_spec m0 bytes tk0
                      ((msg.drop m0.offset.val).take (rend - m0.offset.val)) rest 0#u8 sc0 hs0 ho0 hd0 hdr0
                      (by simp; omega) (by rw [hE0]; simp; omega) (by simp; omega) hs10 hs30 hcnt0
                    exact ⟨t', m'', hrun', fun h => by omega, fun _ => hout'.2 (by simp; omega)⟩)
                  hlim (by omega) 1 1#u8 rfl
                  { m with offset := o7, data := .Names 0#u8 1#u8 (.Fixed 0#u8) ⟨.Ok false, o7, 0#u8, 0#u8, none, 0#usize, .Allowed⟩ }
                  t7 tbl hs ho rfl hrep (fun e he => by simp only; have := hprior e he; omega)
                  (by simp only; omega) hE (by simp only; omega) hdrop7 hs1 hs3 hcnt
                refine ⟨tf, mf, by rw [hstep4, hstep5, hstep6, hstep7', hloop], ?_⟩
                simp only [ho7, compBool] at hout
                revert hout
                cases Dns.decodeRDataNames wire(msg) true rend 1 p3 tbl with
                | error _ => exact id
                | ok r4 =>
                  obtain ⟨ns, pf, tbl2⟩ := r4
                  rintro ⟨hok4, herr4⟩
                  by_cases hpf : pf = rend
                  · simp only [Dns.expectEnd, hpf, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
                    obtain ⟨htf, L2, hrep2, hcomp2⟩ := hok4 hpf
                    have hsum : tf.val = taken.val + (rend - m.offset.val) := by
                      rw [htf, ht7, ht6, ht5, ht4, h4min]
                      dsimp only
                      have h1 : m.offset.val + 4 ≤ p1 := by omega
                      have h2 : p1 ≤ p2 := by omega
                      have h3 : p2 ≤ p3 := by omega
                      have h4 : p3 ≤ rend := by omega
                      have h5 : m.offset.val + 4 ≤ rend := by omega
                      clear * - h1 h2 h3 h4 h5
                      omega
                    exact ⟨hsum, L2, hrep2, hcomp2⟩
                  · simp only [Dns.expectEnd, hpf, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                      Bind.bind, Except.bind]
                    exact herr4 hpf
  · -- `rend ≤ m.offset.val + 4`: ends during or right after the 4 fixed bytes -> fails!
    have hcnt_eq : cnt = y.length := Nat.min_eq_right (by omega)
    obtain ⟨m1, hm1, -, herr1⟩ := (rbyte_plain { m with offset := i30, data := .Naptr sk1 0#u8 0#u8 }
      (y[cnt - 1]'(by omega)) (.Naptr sk2 0#u8 0#u8) hs ho (by simp only; rw [hi30]; omega)
      (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) rfl _ (hpb _ _))).2.2
      (fun _ h => by cases h) (by simp only; rw [hi30, hcnt_eq, hylen, hE]; omega) hs1 hs3 hcnt
      (.Err .Rdata) rfl
    obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr1 .Rdata rfl
    obtain ⟨t1, ht1, hstep1⟩ := run_loop_plain_step m bytes taken y rest 4#usize (.Naptr sk1 0#u8 0#u8) m1
      hs ho hdrop (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega)
      (by rw [hd]; rfl) (by rw [hd]; exact hrl4) (by decide) (by rw [hd]; exact hsk_fn)
      (fun i3 hi3 => by
        have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30]; rfl)
        rw [this]; exact hm1)
    refine ⟨t1, m1, by rw [hstep1, DnsData.loop_out m1 bytes t1 _ hout1], ?_⟩
    by_cases heq4 : m.offset.val + 4 = rend
    · have hc1 : Dns.decodeCharString wire(msg) rend (m.offset.val + 4) = .error .characterStringPastEnd := by
        simp [Dns.decodeCharString, heq4]
      simp only [Dns.decodeExtension, Dns.extensionLayout, show ¬ m.offset.val + 4 > rend by omega,
        ↓reduceIte, hc1, Bind.bind, Except.bind]
      exact ⟨.Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩
    · simp only [Dns.decodeExtension, Dns.extensionLayout, show m.offset.val + 4 > rend by omega,
        ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
      exact ⟨.Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩


end DnsRData
