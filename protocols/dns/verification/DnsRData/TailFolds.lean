import DnsRData.NamesTails

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsRData

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

open DnsData (full rbyte runLoop)

/-! ## Concrete `TailRule` fold specs for TSIG, NXT, CAA -/

/-- TSIG tail fold matches RFC 8945 4.2 (`decodeExtension` for `.tsig`). -/
theorem tsig_fold_spec (x : List U8) :
    ∃ fin, List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨.Head, 0#u8, 0#u16⟩)) x = ok fin ∧
      (DnsTail.Accepts fin ↔
        10 ≤ x.length ∧ 10 + Dns.be16 wire(x) 8 + 6 ≤ x.length ∧
        10 + Dns.be16 wire(x) 8 + 6 + Dns.be16 wire(x) (10 + Dns.be16 wire(x) 8 + 4) = x.length) := by
  have hdone_err : ∀ (b : U8) (l : List U8) (hv : U8) (lf : U16),
      List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨.Done, hv, lf⟩)) (b :: l) = ok (.Err .Rdata) := by
    intro b l hv lf
    exact DnsTail.fold_refuse (.Tsig ⟨.Done, hv, lf⟩) (.Tsig ⟨.Done, hv, lf⟩) b l .Rdata
      (by simp [dns_message.TailRule.byte, dns_message.Tsig.byte])
  have haccept_tsig : ∀ (ts : dns_message.Tsig),
      DnsTail.Accepts (.Ok (.Tsig ts)) ↔ ts.part = .Done := by
    intro ts; constructor
    · rintro ⟨t, ht, hf⟩; cases ht
      cases hp : ts.part <;> simp [dns_message.TailRule.finish, dns_message.whole, hp] at hf ⊢
    · intro hp; exact ⟨_, rfl, by simp [dns_message.TailRule.finish, dns_message.whole, hp]⟩
  have hrun_mo : ∀ (pt nextPt : dns_message.TsigPart) (hpt : (pt = .Mac ∧ nextPt = .Trailer) ∨ (pt = .Other ∧ nextPt = .Done)),
      ∀ (l : List U8) (hv : U8) (lf : U16), 1 ≤ lf.val →
      if lf.val ≤ l.length then
        List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨pt, hv, lf⟩)) l =
          List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨nextPt, hv, 0#u16⟩)) (l.drop lf.val)
      else ∃ lf', List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨pt, hv, lf⟩)) l = ok (.Ok (.Tsig ⟨pt, hv, lf'⟩)) := by
    intro pt nextPt hpt l
    induction l with
    | nil => intro hv lf hl; rw [ite_eq_right (by simp; omega)]; exact ⟨lf, rfl⟩
    | cons a l ih =>
      intro hv lf hl
      have hsub : (core.num.U16.saturating_sub lf 1#u16).val = lf.val - 1 := by
        rw [DnsTail.u16_sat_sub_val]; rfl
      by_cases hl1 : lf.val ≤ 1
      · have hz : core.num.U16.saturating_sub lf 1#u16 = 0#u16 :=
          UScalar.eq_of_val_eq (by rw [hsub]; simp; omega)
        have hstep : dns_message.TailRule.byte (.Tsig ⟨pt, hv, lf⟩) a = ok (.Ok (), .Tsig ⟨nextPt, hv, 0#u16⟩) := by
          rcases hpt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [dns_message.TailRule.byte, dns_message.Tsig.byte, lift, hz]
        rw [ite_eq_left (by simp; omega), DnsTail.fold_step _ _ a l hstep,
          show lf.val = 1 by omega, List.drop_succ_cons, List.drop_zero]
      · have hnz : core.num.U16.saturating_sub lf 1#u16 ≠ 0#u16 := fun h => by
          have := congrArg UScalar.val h; rw [hsub] at this; simp at this; omega
        have hstep : dns_message.TailRule.byte (.Tsig ⟨pt, hv, lf⟩) a =
            ok (.Ok (), .Tsig ⟨pt, hv, core.num.U16.saturating_sub lf 1#u16⟩) := by
          rcases hpt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [dns_message.TailRule.byte, dns_message.Tsig.byte, lift, hnz]
        rw [DnsTail.fold_step _ _ a l hstep]
        have hih := ih hv (core.num.U16.saturating_sub lf 1#u16) (by omega)
        simp only [hsub] at hih
        by_cases hfit : lf.val ≤ (a :: l).length
        · rw [ite_eq_left hfit]; rw [ite_eq_left (by simp at hfit ⊢; omega)] at hih
          rw [show lf.val = (lf.val - 1) + 1 by omega, List.drop_succ_cons, hih]
        · rw [ite_eq_right hfit]; rw [ite_eq_right (by simp at hfit ⊢; omega)] at hih
          exact hih
  have hhead_step : ∀ (k : Nat) (l : List U8) (hv : U8) (lf : U16), hv.val + k ≤ 8 → l.length = k →
      ∃ hv' : U8, hv'.val = hv.val + k ∧
        List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨.Head, hv, lf⟩)) l = ok (.Ok (.Tsig ⟨.Head, hv', lf⟩)) := by
    intro k; induction k with
    | zero => intro l hv lf _ hl; cases l with | nil => exact ⟨hv, rfl, rfl⟩ | cons _ _ => simp at hl
    | succ k ih =>
      intro l hv lf hle hl
      cases l with | nil => simp at hl | cons a l =>
      obtain ⟨hv1, hhv1, hhv1v⟩ := Library.ok_of_spec (U8.add_spec (x := hv) (y := 1#u8) (by
        simp [U8.max_eq]; omega))
      have hne9 : hv1 ≠ 9#u8 := fun h => by rw [h] at hhv1v; simp at hhv1v; omega
      have hne10 : hv1 ≠ 10#u8 := fun h => by rw [h] at hhv1v; simp at hhv1v; omega
      have hstep : dns_message.TailRule.byte (.Tsig ⟨.Head, hv, lf⟩) a = ok (.Ok (), .Tsig ⟨.Head, hv1, lf⟩) := by
        simp [dns_message.TailRule.byte, dns_message.Tsig.byte, hhv1, hne9, hne10]
      rw [DnsTail.fold_step _ _ a l hstep]
      obtain ⟨hv', hhv', hf⟩ := ih l hv1 lf (by simp at hhv1v; omega) (by simp at hl; omega)
      exact ⟨hv', by simp at hhv1v; omega, hf⟩
  have htr_step : ∀ (k : Nat) (l : List U8) (hv : U8) (lf : U16), hv.val + k ≤ 4 → l.length = k →
      ∃ hv' : U8, hv'.val = hv.val + k ∧
        List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨.Trailer, hv, lf⟩)) l = ok (.Ok (.Tsig ⟨.Trailer, hv', lf⟩)) := by
    intro k; induction k with
    | zero => intro l hv lf _ hl; cases l with | nil => exact ⟨hv, rfl, rfl⟩ | cons _ _ => simp at hl
    | succ k ih =>
      intro l hv lf hle hl
      cases l with | nil => simp at hl | cons a l =>
      obtain ⟨hv1, hhv1, hhv1v⟩ := Library.ok_of_spec (U8.add_spec (x := hv) (y := 1#u8) (by
        simp [U8.max_eq]; omega))
      have hne5 : hv1 ≠ 5#u8 := fun h => by rw [h] at hhv1v; simp at hhv1v; omega
      have hne6 : hv1 ≠ 6#u8 := fun h => by rw [h] at hhv1v; simp at hhv1v; omega
      have hstep : dns_message.TailRule.byte (.Tsig ⟨.Trailer, hv, lf⟩) a = ok (.Ok (), .Tsig ⟨.Trailer, hv1, lf⟩) := by
        simp [dns_message.TailRule.byte, dns_message.Tsig.byte, hhv1, hne5, hne6]
      rw [DnsTail.fold_step _ _ a l hstep]
      obtain ⟨hv', hhv', hf⟩ := ih l hv1 lf (by simp at hhv1v; omega) (by simp at hl; omega)
      exact ⟨hv', by simp at hhv1v; omega, hf⟩
  by_cases h10 : 10 ≤ x.length
  · have hxsplit : x = x.take 8 ++ x[8]! :: x[9]! :: x.drop 10 := by
      have h1 := List.take_append_drop 8 x
      have h2 := DnsTail.get_cons x 8 (by omega)
      have h3 := DnsTail.get_cons x 9 (by omega)
      rw [h2, h3] at h1; exact h1.symm
    obtain ⟨hv8, hhv8, hf8⟩ := hhead_step 8 (x.take 8) 0#u8 0#u16 (by decide) (by simp; omega)
    have hhv8e : hv8 = 8#u8 := UScalar.eq_of_val_eq (by simpa using hhv8)
    subst hhv8e
    obtain ⟨z, hz, hzv⟩ := u8_shift8 x[8]!
    have hs8 : dns_message.TailRule.byte (.Tsig ⟨.Head, 8#u8, 0#u16⟩) x[8]! =
        ok (.Ok (), .Tsig ⟨.Head, 9#u8, z⟩) := by
      have h89 : (8#u8 : U8) + 1#u8 = ok 9#u8 := u8_add_ok 8#u8 1#u8 9#u8 rfl
      simp only [dns_message.TailRule.byte, dns_message.Tsig.byte, h89, bind_ok, ↓reduceIte, lift, hz]; rfl
    let mlen := z ||| core.convert.num.FromU16U8.from x[9]!
    have hmlenv : mlen.val = Dns.be16 wire(x) 8 := by
      rw [DnsTail.or_low z _ _ hzv, DnsFraming.be16_at x 8 (by omega)]
    have hs9 : dns_message.TailRule.byte (.Tsig ⟨.Head, 9#u8, z⟩) x[9]! =
        ok (.Ok (), .Tsig ⟨if mlen = 0#u16 then .Trailer else .Mac, 0#u8, mlen⟩) := by
      have h910 : (9#u8 : U8) + 1#u8 = ok 10#u8 := u8_add_ok 9#u8 1#u8 10#u8 rfl
      have hne : (10#u8 : U8) ≠ 9#u8 := by decide
      by_cases hz0 : mlen = 0#u16 <;>
        (simp only [dns_message.TailRule.byte, dns_message.Tsig.byte, h910, hne, ↓reduceIte,
          lift, bind_ok, show z ||| core.convert.num.FromU16U8.from x[9]! = mlen from rfl, hz0]; rfl)
    have hpre : List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨.Head, 0#u8, 0#u16⟩)) x =
        List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨if mlen = 0#u16 then .Trailer else .Mac, 0#u8, mlen⟩))
          (x.drop 10) := by
      conv_lhs => rw [hxsplit]
      rw [List.foldlM_append, hf8, bind_tc_ok, DnsTail.fold_step _ _ _ _ hs8,
        DnsTail.fold_step _ _ _ _ hs9]
    -- Continue past MAC to Trailer.
    have hafterMac : ∀ (rest : List U8), rest = x.drop (10 + mlen.val) →
        ∃ fin, List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨.Trailer, 0#u8, 0#u16⟩)) rest = ok fin ∧
          (DnsTail.Accepts fin ↔
            10 + mlen.val + 6 ≤ x.length ∧
            10 + mlen.val + 6 + Dns.be16 wire(x) (10 + mlen.val + 4) = x.length) := by
      intro rest hrest; subst hrest
      by_cases h6 : 10 + mlen.val + 6 ≤ x.length
      · have htsplit : x.drop (10 + mlen.val) = (x.drop (10 + mlen.val)).take 4 ++
            x[10 + mlen.val + 4]! :: x[10 + mlen.val + 5]! :: x.drop (10 + mlen.val + 6) := by
          have h1 := List.take_append_drop 4 (x.drop (10 + mlen.val))
          rw [List.drop_drop, DnsTail.get_cons x (10 + mlen.val + 4) (by omega),
            DnsTail.get_cons x (10 + mlen.val + 5) (by omega)] at h1
          exact h1.symm
        obtain ⟨hv4, hhv4, hf4⟩ := htr_step 4 ((x.drop (10 + mlen.val)).take 4) 0#u8 0#u16
          (by decide) (by simp; omega)
        have hhv4e : hv4 = 4#u8 := UScalar.eq_of_val_eq (by simpa using hhv4)
        subst hhv4e
        obtain ⟨z2, hz2, hz2v⟩ := u8_shift8 x[10 + mlen.val + 4]!
        have hs4 : dns_message.TailRule.byte (.Tsig ⟨.Trailer, 4#u8, 0#u16⟩) x[10 + mlen.val + 4]! =
            ok (.Ok (), .Tsig ⟨.Trailer, 5#u8, z2⟩) := by
          have h45 : (4#u8 : U8) + 1#u8 = ok 5#u8 := u8_add_ok 4#u8 1#u8 5#u8 rfl
          simp only [dns_message.TailRule.byte, dns_message.Tsig.byte, h45, bind_ok, ↓reduceIte, lift, hz2]; rfl
        let olen := z2 ||| core.convert.num.FromU16U8.from x[10 + mlen.val + 5]!
        have holenv : olen.val = Dns.be16 wire(x) (10 + mlen.val + 4) := by
          rw [DnsTail.or_low z2 _ _ hz2v, DnsFraming.be16_at x (10 + mlen.val + 4) (by omega)]
        have hs5 : dns_message.TailRule.byte (.Tsig ⟨.Trailer, 5#u8, z2⟩) x[10 + mlen.val + 5]! =
            ok (.Ok (), .Tsig ⟨if olen = 0#u16 then .Done else .Other, 0#u8, olen⟩) := by
          have h56 : (5#u8 : U8) + 1#u8 = ok 6#u8 := u8_add_ok 5#u8 1#u8 6#u8 rfl
          have hne : (6#u8 : U8) ≠ 5#u8 := by decide
          by_cases hz0 : olen = 0#u16 <;>
            (simp only [dns_message.TailRule.byte, dns_message.Tsig.byte, h56, hne, ↓reduceIte,
              lift, bind_ok,
              show z2 ||| core.convert.num.FromU16U8.from x[10 + mlen.val + 5]! = olen from rfl, hz0]; rfl)
        have hpre2 : List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨.Trailer, 0#u8, 0#u16⟩)) (x.drop (10 + mlen.val)) =
            List.foldlM DnsTail.tstep (.Ok (.Tsig ⟨if olen = 0#u16 then .Done else .Other, 0#u8, olen⟩))
              (x.drop (10 + mlen.val + 6)) := by
          conv_lhs => rw [htsplit]
          rw [List.foldlM_append, hf4, bind_tc_ok, DnsTail.fold_step _ _ _ _ hs4,
            DnsTail.fold_step _ _ _ _ hs5]
        rw [hpre2]
        by_cases hoz : olen = 0#u16
        · simp only [hoz, ↓reduceIte]
          have hozv : olen.val = 0 := by rw [hoz]; rfl
          cases hrem : x.drop (10 + mlen.val + 6) with
          | nil =>
            refine ⟨_, rfl, ?_⟩
            rw [haccept_tsig]; simp [h6, ← holenv, hozv]
            have := congrArg List.length hrem; simp at this; omega
          | cons b bs =>
            refine ⟨_, hdone_err b bs _ _, ?_⟩
            simp only [DnsTail.not_accepts_err, false_iff, not_and]
            intro _
            have := congrArg List.length hrem; simp at this
            rw [← holenv, hozv]; omega
        · simp only [hoz, ↓reduceIte]
          have hopos : 1 ≤ olen.val := by
            rcases Nat.eq_zero_or_pos olen.val with h | h
            · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hoz
            · omega
          have hro := hrun_mo .Other .Done (Or.inr ⟨rfl, rfl⟩) (x.drop (10 + mlen.val + 6)) 0#u8 olen hopos
          by_cases hofit : olen.val ≤ (x.drop (10 + mlen.val + 6)).length
          · rw [ite_eq_left hofit] at hro
            rw [hro, List.drop_drop]
            cases hrem : x.drop (10 + mlen.val + 6 + olen.val) with
            | nil =>
              refine ⟨_, rfl, ?_⟩
              rw [haccept_tsig]; simp [h6, ← holenv]
              have := congrArg List.length hrem; simp at this hofit; omega
            | cons b bs =>
              refine ⟨_, hdone_err b bs _ _, ?_⟩
              simp only [DnsTail.not_accepts_err, false_iff, not_and]
              intro _; have := congrArg List.length hrem; simp at this; rw [← holenv]; omega
          · rw [ite_eq_right hofit] at hro
            obtain ⟨lf', hlf'⟩ := hro
            refine ⟨_, hlf', ?_⟩
            rw [haccept_tsig]; simp only [reduceCtorEq, false_iff, not_and]
            intro _; simp at hofit; rw [← holenv]; omega
      · -- Fewer than 6 bytes left for trailer
        by_cases h4 : (x.drop (10 + mlen.val)).length ≤ 4
        · obtain ⟨hv', -, hf⟩ := htr_step (x.drop (10 + mlen.val)).length (x.drop (10 + mlen.val)) 0#u8 0#u16
            (by simp only [show (0#u8 : U8).val = 0 from rfl]; omega) rfl
          refine ⟨_, hf, ?_⟩
          rw [haccept_tsig]; simp [h6]
        · have h5 : (x.drop (10 + mlen.val)).length = 5 := by simp at h4 ⊢; omega
          have htsplit : x.drop (10 + mlen.val) = (x.drop (10 + mlen.val)).take 4 ++ [x[10 + mlen.val + 4]!] := by
            have h1 := List.take_append_drop 4 (x.drop (10 + mlen.val))
            rw [List.drop_drop, DnsTail.get_cons x (10 + mlen.val + 4) (by simp at h5; omega)] at h1
            have hnil : x.drop (10 + mlen.val + 4 + 1) = [] := by simp; simp at h5; omega
            rw [hnil] at h1; exact h1.symm
          obtain ⟨hv4, hhv4, hf4⟩ := htr_step 4 ((x.drop (10 + mlen.val)).take 4) 0#u8 0#u16
            (by decide) (by rw [List.length_take, h5]; rfl)
          have hhv4e : hv4 = 4#u8 := UScalar.eq_of_val_eq (by simpa using hhv4)
          subst hhv4e
          obtain ⟨z2, hz2, -⟩ := u8_shift8 x[10 + mlen.val + 4]!
          have hs4 : dns_message.TailRule.byte (.Tsig ⟨.Trailer, 4#u8, 0#u16⟩) x[10 + mlen.val + 4]! =
              ok (.Ok (), .Tsig ⟨.Trailer, 5#u8, z2⟩) := by
            have h45 : (4#u8 : U8) + 1#u8 = ok 5#u8 := u8_add_ok 4#u8 1#u8 5#u8 rfl
            simp only [dns_message.TailRule.byte, dns_message.Tsig.byte, h45, bind_ok, ↓reduceIte, lift, hz2]; rfl
          refine ⟨_, by rw [htsplit, List.foldlM_append, hf4, bind_tc_ok, DnsTail.fold_step _ _ _ _ hs4]; rfl, ?_⟩
          rw [haccept_tsig]; simp [h6]
    rw [hpre]
    by_cases hmz : mlen = 0#u16
    · simp only [hmz, ↓reduceIte]
      have hmv : mlen.val = 0 := by rw [hmz]; rfl
      obtain ⟨fin, hfin, hacc⟩ := hafterMac (x.drop 10) (by rw [hmv])
      refine ⟨fin, hfin, ?_⟩
      rw [hacc, hmlenv]; simp [h10]
    · simp only [hmz, ↓reduceIte]
      have hmpos : 1 ≤ mlen.val := by
        rcases Nat.eq_zero_or_pos mlen.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hmz
        · omega
      have hrm := hrun_mo .Mac .Trailer (Or.inl ⟨rfl, rfl⟩) (x.drop 10) 0#u8 mlen hmpos
      by_cases hmfit : mlen.val ≤ (x.drop 10).length
      · rw [ite_eq_left hmfit] at hrm
        rw [hrm, List.drop_drop]
        obtain ⟨fin, hfin, hacc⟩ := hafterMac (x.drop (10 + mlen.val)) rfl
        refine ⟨fin, hfin, ?_⟩
        rw [hacc, hmlenv]; simp [h10]
      · rw [ite_eq_right hmfit] at hrm
        obtain ⟨lf', hlf'⟩ := hrm
        refine ⟨_, hlf', ?_⟩
        rw [haccept_tsig]; simp only [reduceCtorEq, false_iff, not_and]
        intro _ h2; simp at hmfit; rw [← hmlenv] at h2; omega
  · -- x.length < 10
    by_cases h8 : x.length ≤ 8
    · obtain ⟨hv', -, hf⟩ := hhead_step x.length x 0#u8 0#u16 (by simp; omega) rfl
      refine ⟨_, hf, ?_⟩; rw [haccept_tsig]; simp [h10]
    · have h9 : x.length = 9 := by omega
      have hxsplit : x = x.take 8 ++ [x[8]!] := by
        have h1 := List.take_append_drop 8 x
        rw [DnsTail.get_cons x 8 (by omega)] at h1
        have hnil : x.drop 9 = [] := by simp; omega
        rw [hnil] at h1; exact h1.symm
      obtain ⟨hv8, hhv8, hf8⟩ := hhead_step 8 (x.take 8) 0#u8 0#u16 (by decide) (by simp; omega)
      have hhv8e : hv8 = 8#u8 := UScalar.eq_of_val_eq (by simpa using hhv8)
      subst hhv8e
      obtain ⟨z, hz, -⟩ := u8_shift8 x[8]!
      have hs8 : dns_message.TailRule.byte (.Tsig ⟨.Head, 8#u8, 0#u16⟩) x[8]! =
          ok (.Ok (), .Tsig ⟨.Head, 9#u8, z⟩) := by
        have h89 : (8#u8 : U8) + 1#u8 = ok 9#u8 := u8_add_ok 8#u8 1#u8 9#u8 rfl
        simp only [dns_message.TailRule.byte, dns_message.Tsig.byte, h89, bind_ok, ↓reduceIte, lift, hz]; rfl
      refine ⟨_, by rw [hxsplit, List.foldlM_append, hf8, bind_tc_ok, DnsTail.fold_step _ _ _ _ hs8]; rfl, ?_⟩
      rw [haccept_tsig]; simp [h10]

/-- NXT bit 30 check: `(b >>> 1) &&& 1 = 1 ↔ b.val / 2 % 2 = 1`. -/
theorem nxt_bit_fin : ∀ n : Fin 256, ((n.val >>> 1) &&& 1 == 1) = (n.val / 2 % 2 == 1) := by
  decide +kernel

theorem nxt_fold_spec (x : List U8) :
    ∃ fin, List.foldlM DnsTail.tstep (.Ok (.Nxt ⟨0#u16, 0#u8, 0#u8, 0#u8⟩)) x = ok fin ∧
      (DnsTail.Accepts fin ↔
        x ≠ [] ∧ (Dns.octet wire(x) 0 < 128 →
          4 ≤ x.length ∧ x.length ≤ 16 ∧
          Dns.octet wire(x) (x.length - 1) ≠ 0 ∧ Dns.octet wire(x) 3 / 2 % 2 = 1)) := by
  have hfold : ∀ (l : List U8) (nx : dns_message.Nxt),
      ∃ nx' : dns_message.Nxt,
        List.foldlM DnsTail.tstep (.Ok (.Nxt nx)) l = ok (.Ok (.Nxt nx')) ∧
        nx'.count.val = min 65535 (nx.count.val + l.length) ∧
        nx'.first = (if nx.count.val = 0 ∧ 0 < l.length then l[0]! else nx.first) ∧
        nx'.fourth = (if nx.count.val ≤ 3 ∧ 3 < nx.count.val + l.length then l[3 - nx.count.val]! else nx.fourth) ∧
        nx'.last = (if 0 < l.length then l[l.length - 1]! else nx.last) := by
    intro l
    induction l with
    | nil =>
      intro nx
      have hle : nx.count.val ≤ 65535 := by scalar_tac
      exact ⟨nx, rfl, by simp; omega, by simp, by simp, by simp⟩
    | cons a l ih =>
      intro nx
      have hstep : dns_message.TailRule.byte (.Nxt nx) a = ok (.Ok (), .Nxt {
          count := core.num.U16.saturating_add nx.count 1#u16
          first := if nx.count = 0#u16 then a else nx.first
          fourth := if nx.count = 3#u16 then a else nx.fourth
          last := a }) := by
        by_cases h0 : nx.count = 0#u16 <;> by_cases h3 : nx.count = 3#u16 <;>
          simp [dns_message.TailRule.byte, dns_message.Nxt.byte, lift, h0, h3]
      have hc1 : (core.num.U16.saturating_add nx.count 1#u16).val = min 65535 (nx.count.val + 1) := by
        rw [core.num.U16.saturating_add_val_eq, UScalar.max_U16_eq]; rfl
      rw [DnsTail.fold_step _ _ a l hstep]
      obtain ⟨nx', hnx', hc', hf', h4', hl'⟩ := ih _
      refine ⟨nx', hnx', by simp only [hc', hc1, List.length_cons]; omega, ?_, ?_, ?_⟩
      · rw [hf', hc1]
        have hnz : ¬ (min 65535 (nx.count.val + 1) = 0 ∧ 0 < l.length) := by omega
        rw [ite_eq_right hnz]
        by_cases h0 : nx.count.val = 0
        · have h0' : nx.count = 0#u16 := UScalar.eq_of_val_eq (by simpa using h0)
          simp [h0, h0']
        · have h0' : nx.count ≠ 0#u16 := fun h => h0 (by rw [h]; rfl)
          simp [h0, h0']
      · rw [h4', hc1]
        by_cases h3 : nx.count.val = 3
        · have h3' : nx.count = 3#u16 := UScalar.eq_of_val_eq (by simpa using h3)
          have hno : ¬ (min 65535 (nx.count.val + 1) ≤ 3 ∧ 3 < min 65535 (nx.count.val + 1) + l.length) := by omega
          simp [h3, h3', hno]
        · have h3' : nx.count ≠ 3#u16 := fun h => h3 (by rw [h]; rfl)
          by_cases hin : nx.count.val ≤ 3 ∧ 3 < nx.count.val + (a :: l).length
          · have hlt3 : nx.count.val < 3 := by omega
            have hmin : min 65535 (nx.count.val + 1) = nx.count.val + 1 := by omega
            have hin' : min 65535 (nx.count.val + 1) ≤ 3 ∧ 3 < min 65535 (nx.count.val + 1) + l.length := by
              rw [hmin]; simp at hin; omega
            rw [ite_eq_left hin', ite_eq_left hin, hmin]
            have hidx : 3 - nx.count.val = (3 - (nx.count.val + 1)) + 1 := by omega
            rw [hidx]; simp
          · have hin' : ¬ (min 65535 (nx.count.val + 1) ≤ 3 ∧ 3 < min 65535 (nx.count.val + 1) + l.length) := by
              simp at hin; omega
            rw [ite_eq_right hin', ite_eq_right hin]; simp [h3']
      · rw [hl']
        cases l with
        | nil => simp
        | cons b l' => simp
  obtain ⟨nx', hnx', hc', hf', h4', hl'⟩ := hfold x ⟨0#u16, 0#u8, 0#u8, 0#u8⟩
  simp only [show (0#u16 : U16).val = 0 from rfl, Nat.zero_add, Nat.zero_le, true_and,
    Nat.sub_zero] at hc' hf' h4' hl'
  refine ⟨.Ok (.Nxt nx'), hnx', ?_⟩
  have hacc : DnsTail.Accepts (.Ok (.Nxt nx')) ↔ dns_message.Nxt.whole nx' = ok true := by
    constructor
    · rintro ⟨t, ht, hf⟩; cases ht
      simp only [dns_message.TailRule.finish] at hf
      obtain ⟨b, hb, hw⟩ := DnsNameRun.bind_ok_inv hf
      cases b
      · simp [dns_message.whole] at hw
      · exact hb
    · intro hw; exact ⟨_, rfl, by simp [dns_message.TailRule.finish, hw, dns_message.whole]⟩
  rw [hacc]
  cases hx : x with
  | nil =>
    have hc0 : nx'.count = 0#u16 := UScalar.eq_of_val_eq (by rw [hc', hx]; rfl)
    simp [dns_message.Nxt.whole, hc0]
  | cons a xs =>
    have hpos : 0 < x.length := by rw [hx]; simp
    have hcnz : nx'.count ≠ 0#u16 := fun h => by
      have := congrArg UScalar.val h; rw [hc'] at this
      simp only [show (0#u16 : U16).val = 0 from rfl] at this; omega
    have hcnz_b : (nx'.count != 0#u16) = true := by simp [hcnz]
    have hfirst : nx'.first.val = Dns.octet wire(x) 0 := by
      rw [hf', ite_eq_left hpos, DnsName.octet_wire x 0 hpos]
    have hlast : nx'.last.val = Dns.octet wire(x) (x.length - 1) := by
      rw [hl', ite_eq_left hpos, DnsName.octet_wire x (x.length - 1) (by omega)]
    rw [← hx]
    unfold dns_message.Nxt.whole
    simp only [hcnz_b, ↓reduceIte, ne_eq,
      show x ≠ [] by rw [hx]; simp, not_false_eq_true, true_and]
    by_cases h128 : Dns.octet wire(x) 0 < 128
    · have hlt : ¬ (nx'.first ≥ 128#u8) := by
        simp only [ge_iff_le, UScalar.le_equiv, hfirst]; show ¬ (128 ≤ _); omega
      simp only [hlt, ↓reduceIte, h128, forall_const]
      by_cases h416 : 4 ≤ x.length ∧ x.length ≤ 16
      · have hge4 : nx'.count ≥ 4#u16 := by
          simp only [ge_iff_le, UScalar.le_equiv, hc', show (4#u16 : U16).val = 4 from rfl]; omega
        have hle16 : nx'.count ≤ 16#u16 := by
          simp only [UScalar.le_equiv, hc', show (16#u16 : U16).val = 16 from rfl]; omega
        have hfourth : nx'.fourth.val = Dns.octet wire(x) 3 := by
          rw [h4', ite_eq_left (by omega), DnsName.octet_wire x 3 (by omega)]
        simp only [hge4, hle16, h416.1, h416.2, true_and, ↓reduceIte]
        by_cases hlz : Dns.octet wire(x) (x.length - 1) = 0
        · have hln : nx'.last = 0#u8 := UScalar.eq_of_val_eq (by rw [hlast, hlz]; rfl)
          simp [hln, hlz]
        · have hln : nx'.last ≠ 0#u8 := fun h => hlz (by rw [← hlast, h]; rfl)
          have hln_b : (nx'.last != 0#u8) = true := by simp [hln]
          simp only [hln_b, ↓reduceIte, ne_eq, hlz,
            not_false_eq_true, true_and]
          obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec
            (U8.ShiftRight_IScalar_spec nx'.fourth 1#i32 (by decide) (by decide))
          simp only [hz, bind_ok, lift, ok.injEq, decide_eq_true_eq]
          have hfv : nx'.fourth.val < 256 := by scalar_tac
          have hbit := nxt_bit_fin ⟨nx'.fourth.val, hfv⟩
          dsimp only at hbit
          have hzval : (z &&& 1#u8).val = (nx'.fourth.val >>> 1) &&& 1 := by
            rw [UScalar.val_and, hzv.1]; rfl
          constructor
          · intro h1
            have : (z &&& 1#u8).val = 1 := by rw [h1]; rfl
            rw [hzval] at this
            have hbeq := beq_iff_eq.mpr this
            rw [hbit, beq_iff_eq, hfourth] at hbeq; exact hbeq
          · intro h1
            rw [← hfourth] at h1
            have hbeq := beq_iff_eq.mpr h1
            rw [← hbit, beq_iff_eq] at hbeq
            exact UScalar.eq_of_val_eq (by rw [hzval, hbeq]; rfl)
      · have hnot : ¬ (nx'.count ≥ 4#u16 ∧ nx'.count ≤ 16#u16) := by
          simp only [ge_iff_le, UScalar.le_equiv, hc', show (4#u16 : U16).val = 4 from rfl,
            show (16#u16 : U16).val = 16 from rfl]; omega
        by_cases hge4 : nx'.count ≥ 4#u16
        · have hle16 : ¬ (nx'.count ≤ 16#u16) := fun h => hnot ⟨hge4, h⟩
          simp only [hge4, hle16, ↓reduceIte, ok.injEq, Bool.false_eq_true, false_iff]
          intro h; exact h416 ⟨h.1, h.2.1⟩
        · simp only [hge4, ↓reduceIte, ok.injEq, Bool.false_eq_true, false_iff]
          intro h; exact h416 ⟨h.1, h.2.1⟩
    · have hge : nx'.first ≥ 128#u8 := by
        simp only [ge_iff_le, UScalar.le_equiv, hfirst]; show 128 ≤ _; omega
      simp [hge, h128]

theorem ascii_alnum_spec (b : U8) :
    dns_message.ascii_alphanumeric b = ok
      ((48 ≤ b.val && b.val ≤ 57) || (65 ≤ b.val && b.val ≤ 90) || (97 ≤ b.val && b.val ≤ 122)) := by
  have h1 : ∀ n : Fin 256,
      (if 48 ≤ n.val then if n.val ≤ 57 then true else if 65 ≤ n.val then if n.val ≤ 90 then true else if 97 ≤ n.val then n.val ≤ 122 else false else if 97 ≤ n.val then n.val ≤ 122 else false
       else if 65 ≤ n.val then if n.val ≤ 90 then true else if 97 ≤ n.val then n.val ≤ 122 else false
       else if 97 ≤ n.val then n.val ≤ 122 else false) =
      ((48 ≤ n.val && n.val ≤ 57) || (65 ≤ n.val && n.val ≤ 90) || (97 ≤ n.val && n.val ≤ 122)) := by
    decide +kernel
  have hb : b.val < 256 := by scalar_tac
  unfold dns_message.ascii_alphanumeric
  have hcmp : ∀ a c : U8, decide (a ≤ c) = decide (a.val ≤ c.val) := fun _ _ => by
    simp [UScalar.le_equiv]
  have := h1 ⟨b.val, hb⟩
  simp only [UScalar.le_equiv]
  split_ifs <;> simp_all

/-- CAA tail fold matches RFC 8659 4.1 (`extensionLayout` + `decodeExtension` for `.caa`). -/
theorem caa_fold_spec (x : List U8) :
    ∃ fin, List.foldlM DnsTail.tstep (.Ok (.Caa ⟨0#u8, 0#u8⟩)) x = ok fin ∧
      (DnsTail.Accepts fin ↔
        2 ≤ x.length ∧ Dns.octet wire(x) 1 ≠ 0 ∧ 2 + Dns.octet wire(x) 1 ≤ x.length ∧
        (Dns.slice wire(x) 2 (Dns.octet wire(x) 1)).all (fun b =>
          (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
          (97 ≤ b.toNat && b.toNat ≤ 122)) = true) := by
  have hacc_caa : ∀ (ca : dns_message.Caa), DnsTail.Accepts (.Ok (.Caa ca)) ↔ ca.head = 3#u8 := by
    intro ca; constructor
    · rintro ⟨t, ht, hf⟩; cases ht
      by_contra h; simp [dns_message.TailRule.finish, dns_message.whole, h] at hf
    · intro h; exact ⟨_, rfl, by simp [dns_message.TailRule.finish, dns_message.whole, h]⟩
  have hrest3 : ∀ (l : List U8) (lf : U8),
      List.foldlM DnsTail.tstep (.Ok (.Caa ⟨3#u8, lf⟩)) l = ok (.Ok (.Caa ⟨3#u8, lf⟩)) := by
    intro l lf; induction l with
    | nil => rfl
    | cons a l ih =>
      rw [DnsTail.fold_step _ (.Caa ⟨3#u8, lf⟩) a l (by simp [dns_message.TailRule.byte, caa_byte_3 ⟨3#u8, lf⟩ rfl])]
      exact ih
  have htag : ∀ (l : List U8) (lf : U8), 1 ≤ lf.val →
      ∃ fin, List.foldlM DnsTail.tstep (.Ok (.Caa ⟨2#u8, lf⟩)) l = ok fin ∧
        (DnsTail.Accepts fin ↔ lf.val ≤ l.length ∧
          (wire(l.take lf.val)).all (fun b =>
            (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 90) ||
            (97 ≤ b.toNat && b.toNat ≤ 122)) = true) := by
    intro l; induction l with
    | nil => intro lf hl; exact ⟨_, rfl, by rw [hacc_caa]; simp; omega⟩
    | cons a l ih =>
      intro lf hl
      have hal := ascii_alnum_spec a
      by_cases ha : ((48 ≤ a.val && a.val ≤ 57) || (65 ≤ a.val && a.val ≤ 90) ||
          (97 ≤ a.val && a.val ≤ 122)) = true
      · rw [ha] at hal
        have hsub : (core.num.U8.saturating_sub lf 1#u8).val = lf.val - 1 := by
          rw [DnsName.u8_sat_sub_val]; rfl
        by_cases hl1 : lf.val ≤ 1
        · have hz : core.num.U8.saturating_sub lf 1#u8 = 0#u8 :=
            UScalar.eq_of_val_eq (by rw [hsub]; simp; omega)
          have hstep : dns_message.TailRule.byte (.Caa ⟨2#u8, lf⟩) a = ok (.Ok (), .Caa ⟨3#u8, 0#u8⟩) := by
            simp [dns_message.TailRule.byte, caa_byte_2, hal, lift, hz]
          refine ⟨_, by rw [DnsTail.fold_step _ _ a l hstep, hrest3], ?_⟩
          rw [hacc_caa]; simp [show lf.val = 1 by omega, DnsFraming.ofW_toNat, ha]
        · have hnz : core.num.U8.saturating_sub lf 1#u8 ≠ 0#u8 := fun h => by
            have := congrArg UScalar.val h; rw [hsub] at this; simp at this; omega
          have hstep : dns_message.TailRule.byte (.Caa ⟨2#u8, lf⟩) a =
              ok (.Ok (), .Caa ⟨2#u8, core.num.U8.saturating_sub lf 1#u8⟩) := by
            simp [dns_message.TailRule.byte, caa_byte_2, hal, lift, hnz]
          rw [DnsTail.fold_step _ _ a l hstep]
          obtain ⟨fin, hfin, hacc⟩ := ih (core.num.U8.saturating_sub lf 1#u8) (by omega)
          refine ⟨fin, hfin, ?_⟩
          rw [hacc, hsub, show lf.val = (lf.val - 1) + 1 by omega]
          simp [DnsFraming.ofW_toNat, ha]
      · have haf : ((48 ≤ a.val && a.val ≤ 57) || (65 ≤ a.val && a.val ≤ 90) ||
            (97 ≤ a.val && a.val ≤ 122)) = false := Bool.eq_false_iff.mpr ha
        rw [haf] at hal
        have hstep : dns_message.TailRule.byte (.Caa ⟨2#u8, lf⟩) a = ok (.Err .Rdata, .Caa ⟨2#u8, lf⟩) := by
          simp [dns_message.TailRule.byte, caa_byte_2, hal]
        refine ⟨_, DnsTail.fold_refuse _ _ a l .Rdata hstep, ?_⟩
        rw [show lf.val = (lf.val - 1) + 1 by omega]
        simp [DnsTail.not_accepts_err, DnsFraming.ofW_toNat, haf]
  match x with
  | [] => exact ⟨_, rfl, by rw [hacc_caa]; simp⟩
  | [b0] =>
    have h0 : dns_message.TailRule.byte (.Caa ⟨0#u8, 0#u8⟩) b0 = ok (.Ok (), .Caa ⟨1#u8, 0#u8⟩) := by
      simp [dns_message.TailRule.byte, caa_byte_0]
    exact ⟨_, by rw [DnsTail.fold_step _ _ b0 [] h0]; rfl, by rw [hacc_caa]; simp⟩
  | b0 :: b1 :: tl =>
    have h0 : dns_message.TailRule.byte (.Caa ⟨0#u8, 0#u8⟩) b0 = ok (.Ok (), .Caa ⟨1#u8, 0#u8⟩) := by
      simp [dns_message.TailRule.byte, caa_byte_0]
    have ob1 : Dns.octet wire(b0 :: b1 :: tl) 1 = b1.val := DnsName.octet_wire (b0 :: b1 :: tl) 1 (by simp)
    by_cases h1z : b1 = 0#u8
    · subst h1z
      have h1 : dns_message.TailRule.byte (.Caa ⟨1#u8, 0#u8⟩) 0#u8 = ok (.Err .Rdata, .Caa ⟨1#u8, 0#u8⟩) := by
        simp [dns_message.TailRule.byte, caa_byte_1]
      refine ⟨_, by rw [DnsTail.fold_step _ _ b0 _ h0, DnsTail.fold_refuse _ _ 0#u8 tl .Rdata h1], ?_⟩
      simp only [DnsTail.not_accepts_err, ob1, show (0#u8 : U8).val = 0 from rfl]
      simp
    · have hb1pos : 1 ≤ b1.val := by
        rcases Nat.eq_zero_or_pos b1.val with h | h
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) h1z
        · omega
      have h1 : dns_message.TailRule.byte (.Caa ⟨1#u8, 0#u8⟩) b1 = ok (.Ok (), .Caa ⟨2#u8, b1⟩) := by
        simp [dns_message.TailRule.byte, caa_byte_1, h1z]
      obtain ⟨fin, hfin, hacc⟩ := htag tl b1 hb1pos
      refine ⟨fin, by rw [DnsTail.fold_step _ _ b0 _ h0, DnsTail.fold_step _ _ b1 tl h1, hfin], ?_⟩
      rw [hacc, ob1, DnsName.slice_wire]
      simp only [List.length_cons, List.drop_succ_cons, List.drop_zero, ne_eq,
        show b1.val ≠ 0 by omega, not_false_eq_true, true_and,
        show 2 ≤ tl.length + 1 + 1 by omega]
      constructor
      · intro h; exact ⟨by omega, h.2⟩
      · intro h; exact ⟨by omega, h.2⟩


end DnsRData
