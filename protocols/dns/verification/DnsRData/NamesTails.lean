import DnsRData.Options

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsRData

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

open DnsData (full rbyte runLoop)

/-! ## `DataRule::Characters` with exact post-completion state -/

theorem loop_chars_exact (bytes : Slice U8) (rest : List U8) :
    ∀ (n : Nat) (m : RM) (taken : Usize) (y : List U8) (left : U8) (c : Usize) (pair : Bool)
      (st : DnsChars.St), y.length = n → 0 < y.length →
      bytes.val.drop taken.val = y ++ rest →
      m.stage = .Data → m.out = none → m.data = .Characters left c pair →
      m.record.data.end.val = m.offset.val + y.length →
      m.offset.val + y.length + 1 ≤ Usize.max → c.val + y.length + 1 ≤ Usize.max →
      1 ≤ m.section.val → m.section.val ≤ 3 → m.counts.val[m.section.val]! ≠ 0#u16 →
      List.foldlM DnsChars.step (m.data, m.lengths, m.labels, m.offset) y = ok st →
      ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
        DataOutcome m m' y t taken (dns_message.DataRule.finish st.1 = ok (.Ok ())) m.lengths := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m taken y left c pair st hn hy hdrop hs ho hd hE hmax hc hs1 hs3 hcnt hfold
    let rlN := if left.val = 0 then 1 else left.val
    let rl : Usize := if left.val = 0 then 1#usize else UScalar.cast .Usize left
    have hrlv : rl.val = rlN := by
      simp only [rl, rlN]
      split
      · rfl
      · exact u8_to_usize_val left
    have hrl : dns_message.DataRule.run_length (.Characters left c pair) = ok rl := by
      by_cases h0 : left.val = 0
      · have hcast : UScalar.cast .Usize left = 0#usize := UScalar.eq_of_val_eq (by
          rw [u8_to_usize_val, h0]; rfl)
        simp [dns_message.DataRule.run_length, lift, hcast, rl, h0]
      · have hcast : UScalar.cast .Usize left ≠ 0#usize := fun h => h0 (by
          have := congrArg UScalar.val h; rw [u8_to_usize_val] at this; simpa using this)
        simp [dns_message.DataRule.run_length, lift, hcast, rl, h0]
    let cnt := min rlN y.length
    have hcnt0 : 0 < cnt := by simp only [cnt, rlN]; split <;> omega
    have hcnty : cnt ≤ y.length := by simp only [cnt]; omega
    rw [hd] at hfold
    obtain ⟨st1, hst1, hrest⟩ := DnsData.fold_split _ st y cnt hfold
    have hleft255 : left.val ≤ 255 := by scalar_tac
    let left1 : U8 := mkU8 (left.val - (cnt - 1))
    have hl1v : left1.val = left.val - (cnt - 1) := mkU8_val _ (by omega)
    have hsk : ∀ sk : Usize, sk.val = min rl.val y.length - 1 →
        dns_message.DataRule.skip (.Characters left c pair) sk = ok (.Characters left1 c pair) := by
      intro sk hsk
      have heq : core.num.U8.saturating_sub left (UScalar.cast .U8 sk) = left1 := by
        apply UScalar.eq_of_val_eq
        rw [DnsName.u8_sat_sub_val, u8_cast_val sk (by
          rw [hsk, hrlv]; simp only [rlN]; split <;> omega), hsk, hrlv, hl1v]
      simp [dns_message.DataRule.skip, lift, heq]
    obtain ⟨i30, hi30⟩ : ∃ i30 : Usize, i30.val = m.offset.val + (cnt - 1) :=
      ⟨mkUsize (m.offset.val + (cnt - 1)), mkUsize_val _ (by omega)⟩
    let b := y[cnt - 1]'(by omega)
    by_cases hl0 : left.val = 0
    · have hcnt1 : cnt = 1 := by simp only [cnt, rlN, hl0, ↓reduceIte]; omega
      have hl1z : left1.val = 0 := by rw [hl1v, hl0]; omega
      obtain ⟨c1, hc1v, hb1⟩ := DnsChars.byte_chars left1 c pair b i30 m.lengths m.labels (by omega)
      rw [ite_eq_right_iff.mpr (fun h => absurd hl1z h)] at hb1
      obtain ⟨c1', hc1v', hb1'⟩ := DnsChars.byte_chars left c pair b m.offset m.lengths m.labels (by omega)
      rw [ite_eq_right_iff.mpr (fun h => absurd hl0 h)] at hb1'
      have hcc : c1' = c1 := UScalar.eq_of_val_eq (by rw [hc1v, hc1v'])
      rw [hcc] at hb1'
      have hy1 : y.take cnt = [b] := by
        rw [hcnt1]
        cases y with
        | nil => simp at hy
        | cons y0 ys => simp [b, hcnt1]
      rw [hy1] at hst1
      obtain ⟨o1, ho1, hstep0⟩ := DnsChars.step_eq _ b m.offset m.lengths m.labels _ hb1' (by omega)
      rw [List.foldlM_cons, hstep0, bind_tc_ok, List.foldlM_nil] at hst1
      simp only [pure, ok.injEq] at hst1
      subst hst1
      by_cases hf : pair = true ∧ 2 < c.val + 1
      · obtain ⟨hp, h2⟩ := hf; subst hp
        simp only [h2, and_self, ↓reduceIte] at hb1 hrest
        obtain ⟨o', hfail⟩ := DnsChars.fold_failed .Rdata m.lengths m.labels (y.drop cnt) o1 (by simp; omega)
        rw [hfail, ok.injEq] at hrest; subst hrest
        have hrb := (rbyte_plain { m with offset := i30, data := .Characters left1 c true }
          b (.Failed .Rdata) hs ho (by simp only; rw [hi30]; omega) hb1).1 .Rdata rfl
        obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
          (.Characters left1 c true) _ hs ho hdrop hy hE hmax (by rw [hd]; rfl) (by rw [hd]; exact hrl)
          (by rw [hrlv]; simp only [rlN]; split <;> omega) (by rw [hd]; exact hsk)
          (fun i3 hi3 => by
            have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
            rw [this]; simpa [hrlv, b] using hrb)
        refine ⟨t1, _, by rw [hstep, DnsData.loop_out _ bytes t1 _ rfl], ?_, ?_⟩
        · intro h; simp [dns_message.DataRule.finish] at h
        · intro _; exact ⟨.Rdata, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [hf, ↓reduceIte] at hb1 hrest
        by_cases hlast : cnt < y.length
        · obtain ⟨v, hvv, hm1⟩ := (rbyte_plain { m with offset := i30, data := .Characters left1 c pair }
            b (.Characters b c1 pair) hs ho (by simp only; rw [hi30]; omega) hb1).2.1
            (fun _ h => by cases h) (by simp only; rw [hi30]; omega)
          obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
            (.Characters left1 c pair) _ hs ho hdrop hy hE hmax (by rw [hd]; rfl) (by rw [hd]; exact hrl)
            (by rw [hrlv]; simp only [rlN]; split <;> omega) (by rw [hd]; exact hsk)
            (fun i3 hi3 => by
              have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
              rw [this]; simpa [hrlv, b] using hm1)
          simp only at hvv; have hvo : v = o1 := UScalar.eq_of_val_eq (by rw [hvv, ho1, hi30]; omega)
          obtain ⟨tf, mf, hloop, hout⟩ := ih (y.length - cnt) (by omega)
            { m with offset := v, data := .Characters b c1 pair } t1 (y.drop cnt) b c1 pair st
            (by simp) (by simp; omega)
            (by rw [ht1, hrlv, ← List.drop_drop, hdrop, List.drop_append_of_le_length hcnty])
            hs ho rfl (by simp; omega) (by simp; omega) (by simp; omega) hs1 hs3 hcnt
            (by rw [hvo]; exact hrest)
          refine ⟨tf, mf, by rw [hstep, hloop], ?_, ?_⟩
          · intro hok; obtain ⟨htf, hcomp⟩ := hout.1 hok
            exact ⟨by simp at htf ⊢; omega, hcomp⟩
          · exact hout.2
        · have hcy : cnt = y.length := by omega
          rw [hcy, List.drop_length, List.foldlM_nil] at hrest
          simp only [pure, ok.injEq] at hrest; subst hrest
          obtain ⟨fr, hfr⟩ : ∃ fr, dns_message.DataRule.finish (.Characters b c1 pair) = ok fr :=
            ⟨_, DnsChars.finish_chars b c1 pair⟩
          obtain ⟨m1, hm1, hok, herr⟩ := (rbyte_plain { m with offset := i30, data := .Characters left1 c pair }
            b (.Characters b c1 pair) hs ho (by simp only; rw [hi30]; omega) hb1).2.2
            (fun _ h => by cases h) (by simp only; rw [hi30]; omega) hs1 hs3 hcnt fr hfr
          obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
            (.Characters left1 c pair) m1 hs ho hdrop hy hE hmax (by rw [hd]; rfl) (by rw [hd]; exact hrl)
            (by rw [hrlv]; simp only [rlN]; split <;> omega) (by rw [hd]; exact hsk)
            (fun i3 hi3 => by
              have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
              rw [this]; simpa [hrlv, b] using hm1)
          rcases fr with u | e
          · have hcomp := hok rfl
            obtain ⟨_, hout1⟩ := hcomp.out_eq
            refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
              fun _ => ⟨by rw [ht1, hrlv]; exact congrArg (taken.val + ·) hcy, hcomp⟩,
              fun h => absurd hfr h⟩
          · obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr e rfl
            refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
              (fun h => by rw [hfr, ok.injEq] at h; cases h), fun _ => ⟨e, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩⟩
    · have hcntl : cnt ≤ left.val := by simp only [cnt, rlN, hl0, ↓reduceIte]; omega
      have hl1nz : left1.val ≠ 0 := by rw [hl1v]; omega
      obtain ⟨c1, -, hb1⟩ := DnsChars.byte_chars left1 c pair b i30 m.lengths m.labels (by omega)
      rw [ite_eq_left hl1nz] at hb1
      generalize hl2 : core.num.U8.saturating_sub left1 1#u8 = l2 at hb1
      have hl2v : l2.val = left.val - cnt := by rw [← hl2, DnsName.u8_sat_sub_val, hl1v]; simp; omega
      obtain ⟨left', o', hlv', hpay, hov'⟩ := DnsChars.chars_payload c pair m.lengths m.labels (by omega)
        (y.take cnt) left m.offset (by simp; omega) (by simp; omega)
      rw [hpay, ok.injEq] at hst1; subst hst1
      have hll : left' = l2 := UScalar.eq_of_val_eq (by rw [hlv', hl2v]; simp; omega)
      rw [hll] at hrest
      by_cases hlast : cnt < y.length
      · obtain ⟨v, hvv, hm1⟩ := (rbyte_plain { m with offset := i30, data := .Characters left1 c pair }
          b (.Characters l2 c pair) hs ho (by simp only; rw [hi30]; omega) hb1).2.1
          (fun _ h => by cases h) (by simp only; rw [hi30]; omega)
        obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
          (.Characters left1 c pair) _ hs ho hdrop hy hE hmax (by rw [hd]; rfl) (by rw [hd]; exact hrl)
          (by rw [hrlv]; simp only [rlN]; split <;> omega) (by rw [hd]; exact hsk)
          (fun i3 hi3 => by
            have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
            rw [this]; simpa [hrlv, b] using hm1)
        simp only at hvv; have hvo : v = o' := UScalar.eq_of_val_eq (by rw [hvv, hov', hi30]; simp; omega)
        obtain ⟨tf, mf, hloop, hout⟩ := ih (y.length - cnt) (by omega)
          { m with offset := v, data := .Characters l2 c pair } t1 (y.drop cnt) l2 c pair st
          (by simp) (by simp; omega)
          (by rw [ht1, hrlv, ← List.drop_drop, hdrop, List.drop_append_of_le_length hcnty])
          hs ho rfl (by simp; omega) (by simp; omega) (by simp; omega) hs1 hs3 hcnt
          (by rw [hvo]; exact hrest)
        refine ⟨tf, mf, by rw [hstep, hloop], ?_, hout.2⟩
        intro hok; obtain ⟨htf, hcomp⟩ := hout.1 hok
        exact ⟨by simp at htf ⊢; omega, hcomp⟩
      · have hcy : cnt = y.length := by omega
        rw [hcy, List.drop_length, List.foldlM_nil] at hrest
        simp only [pure, ok.injEq] at hrest; subst hrest
        obtain ⟨fr, hfr⟩ : ∃ fr, dns_message.DataRule.finish (.Characters l2 c pair) = ok fr :=
          ⟨_, DnsChars.finish_chars l2 c pair⟩
        obtain ⟨m1, hm1, hok, herr⟩ := (rbyte_plain { m with offset := i30, data := .Characters left1 c pair }
          b (.Characters l2 c pair) hs ho (by simp only; rw [hi30]; omega) hb1).2.2
          (fun _ h => by cases h) (by simp only; rw [hi30]; omega) hs1 hs3 hcnt fr hfr
        obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
          (.Characters left1 c pair) m1 hs ho hdrop hy hE hmax (by rw [hd]; rfl) (by rw [hd]; exact hrl)
          (by rw [hrlv]; simp only [rlN]; split <;> omega) (by rw [hd]; exact hsk)
          (fun i3 hi3 => by
            have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
            rw [this]; simpa [hrlv, b] using hm1)
        rcases fr with u | e
        · have hcomp := hok rfl
          obtain ⟨_, hout1⟩ := hcomp.out_eq
          refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
            fun _ => ⟨by rw [ht1, hrlv]; exact congrArg (taken.val + ·) hcy, hcomp⟩,
            fun h => absurd hfr h⟩
        · obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr e rfl
          refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
            (fun h => by rw [hfr, ok.injEq] at h; cases h), fun _ => ⟨e, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩⟩

/-! ## `DataRule::Names` tails: Fixed, Rest, Bitmaps, SvcParams, Tsig, Nxt, Caa -/

/-- Helper: running `Names 0 0 tail scan` over `y` with a tail that never skips (`run_length = 1`)
is a simple step-by-step fold of `TailRule::byte`, OR we prove the general equivalence
between `Names 0 0 tail scan` in `runLoop` and `List.foldlM DnsTail.tstep (.Ok tail) y`! -/

theorem tail_fixed_spec (m : RM) (bytes : Slice U8) (taken : Usize) (y rest : List U8)
    (k : U8) (sc : dns_message.NameScan)
    (hs : m.stage = .Data) (ho : m.out = none) (hd : m.data = .Names 0#u8 0#u8 (.Fixed k) sc)
    (hdrop : bytes.val.drop taken.val = y ++ rest) (hy : 0 < y.length)
    (hE : m.record.data.end.val = m.offset.val + y.length)
    (hmax : m.offset.val + y.length + 1 ≤ Usize.max)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
      DataOutcome m m' y t taken (y.length = k.val) m.lengths := by
  by_cases hk0 : k = 0#u8
  · subst hk0
    have hpb : dns_message.DataRule.plain_byte (.Names 0#u8 0#u8 (.Fixed 0#u8) sc) (y[0]'(by omega)) m.offset =
        ok (.Err .Rdata, .Names 0#u8 0#u8 (.Fixed 0#u8) sc) := by
      simp [dns_message.DataRule.plain_byte, dns_message.TailRule.byte,
        Library.result_branch_err, Library.result_residual_same]
    have hb := data_byte_of_plain _ _ (y[0]'(by omega)) m.offset m.lengths m.labels
      (fun _ h => by cases h) rfl _ hpb
    obtain ⟨mErr, hrb, hErrP⟩ : ∃ mErr : RM,
        rbyte { m with data := .Names 0#u8 0#u8 (.Fixed 0#u8) sc } (y[0]'(by omega)) = ok mErr ∧
        (mErr.out = some (.Err .Rdata) ∧ mErr.stage = .Done ∧ mErr.opt_seen = m.opt_seen ∧
          mErr.section = m.section ∧ mErr.have = m.have ∧ mErr.fixed = m.fixed) :=
      ⟨_, (rbyte_plain { m with data := .Names 0#u8 0#u8 (.Fixed 0#u8) sc } (y[0]'(by omega))
          (.Failed .Rdata) hs ho (by simp only; omega) hb).1 .Rdata rfl,
        rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsk0 : dns_message.DataRule.skip (.Names 0#u8 0#u8 (.Fixed 0#u8) sc) 0#usize =
        ok (.Names 0#u8 0#u8 (.Fixed 0#u8) sc) := by
      have hss0 : core.num.U8.saturating_sub 0#u8 (UScalar.cast .U8 0#usize) = 0#u8 :=
        UScalar.eq_of_val_eq (by rw [DnsName.u8_sat_sub_val]; simp)
      simp [dns_message.DataRule.skip, dns_message.TailRule.skip, lift, hss0]
    have h1min : min (1#usize).val y.length = 1 := by show min 1 y.length = 1; omega
    obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest 1#usize m.data mErr hs ho hdrop hy hE hmax
      (by rw [hd]; rfl) (by rw [hd]; rfl) (by decide)
      (fun sk hsk => by
        have : sk = 0#usize := UScalar.eq_of_val_eq (by rw [hsk, h1min]; rfl)
        rw [this, hd]; exact hsk0)
      (fun i3 hi3 => by
        have : i3 = m.offset := UScalar.eq_of_val_eq (by rw [hi3, h1min]; simp)
        rw [this, hd]; simpa only [h1min] using hrb)
    refine ⟨t1, mErr, by rw [hstep, DnsData.loop_out mErr bytes t1 _ hErrP.1],
      (fun h => by simp only [show (0#u8 : U8).val = 0 from rfl] at h; omega),
      fun _ => ⟨.Rdata, hErrP⟩⟩
  · have hkpos : 0 < k.val := by
      rcases Nat.eq_zero_or_pos k.val with h | h
      · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hk0
      · exact h
    let rl : Usize := UScalar.cast .Usize k
    have hrlv : rl.val = k.val := u8_to_usize_val k
    have hrl : dns_message.DataRule.run_length (.Names 0#u8 0#u8 (.Fixed k) sc) = ok rl := by
      simp [dns_message.DataRule.run_length, dns_message.TailRule.run_length, hk0, rl]
    let cnt := min k.val y.length
    have hcnt0 : 0 < cnt := by simp only [cnt]; omega
    have hk255 : k.val < 256 := by scalar_tac
    let k1 : U8 := mkU8 (k.val - (cnt - 1))
    have hk1v : k1.val = k.val - (cnt - 1) := mkU8_val _ (by omega)
    have hk1nz : k1 ≠ 0#u8 := fun h => by
      have := congrArg UScalar.val h; rw [hk1v] at this; simp at this; omega
    obtain ⟨k2, hk2, hk2v⟩ := Library.ok_of_spec (U8.sub_spec (x := k1) (y := 1#u8) (by
      rw [hk1v]; simp; omega))
    have hk2v' : k2.val = k.val - cnt := by rw [hk2v.1, hk1v]; simp; omega
    have hsk : ∀ sk : Usize, sk.val = min rl.val y.length - 1 →
        dns_message.DataRule.skip (.Names 0#u8 0#u8 (.Fixed k) sc) sk =
          ok (.Names 0#u8 0#u8 (.Fixed k1) sc) := by
      intro sk hsk
      have heq : core.num.U8.saturating_sub k (UScalar.cast .U8 sk) = k1 := by
        apply UScalar.eq_of_val_eq
        rw [DnsName.u8_sat_sub_val, u8_cast_val sk (by rw [hsk, hrlv]; omega), hsk, hrlv, hk1v]
      simp [dns_message.DataRule.skip, dns_message.TailRule.skip, lift, heq]
    have hpb : ∀ (x : U8) (o : Usize),
        dns_message.DataRule.plain_byte (.Names 0#u8 0#u8 (.Fixed k1) sc) x o =
          ok (.Ok (), .Names 0#u8 0#u8 (.Fixed k2) sc) := by
      intro x o
      simp [dns_message.DataRule.plain_byte, dns_message.TailRule.byte, hk1nz, hk2,
        Library.result_branch_ok]
    obtain ⟨i30, hi30⟩ : ∃ i30 : Usize, i30.val = m.offset.val + (cnt - 1) :=
      ⟨mkUsize (m.offset.val + (cnt - 1)), mkUsize_val _ (by omega)⟩
    by_cases hlt : k.val < y.length
    · have hcnt_eq : cnt = k.val := Nat.min_eq_left (by omega)
      have hk2z : k2 = 0#u8 := UScalar.eq_of_val_eq (by rw [hk2v', hcnt_eq]; simp)
      obtain ⟨v, hvv, hm1⟩ := (rbyte_plain { m with offset := i30, data := .Names 0#u8 0#u8 (.Fixed k1) sc }
        (y[cnt - 1]'(by omega)) (.Names 0#u8 0#u8 (.Fixed k2) sc) hs ho
        (by simp only; rw [hi30]; omega)
        (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) rfl _ (hpb _ _))).2.1
        (fun _ h => by cases h) (by simp only; rw [hi30, hcnt_eq]; omega)
      simp only at hvv
      obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
        (.Names 0#u8 0#u8 (.Fixed k1) sc) _ hs ho hdrop hy hE hmax (by rw [hd]; rfl) (by rw [hd]; exact hrl)
        (by omega) (by rw [hd]; exact hsk)
        (fun i3 hi3 => by
          have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
          rw [this]; simpa only [hrlv] using hm1)
      -- Now at `Fixed 0` with `y.drop k.val` nonempty -> fails in 1 step!
      have hd' : { m with offset := v, data := .Names 0#u8 0#u8 (.Fixed k2) sc }.data =
          .Names 0#u8 0#u8 (.Fixed 0#u8) sc := by rw [hk2z]
      have hy' : 0 < (y.drop cnt).length := by simp; omega
      have hpb0 : dns_message.DataRule.plain_byte (.Names 0#u8 0#u8 (.Fixed 0#u8) sc)
          ((y.drop cnt)[0]'hy') v = ok (.Err .Rdata, .Names 0#u8 0#u8 (.Fixed 0#u8) sc) := by
        simp [dns_message.DataRule.plain_byte, dns_message.TailRule.byte,
          Library.result_branch_err, Library.result_residual_same]
      have hb0 := data_byte_of_plain _ _ _ v m.lengths m.labels (fun _ h => by cases h) rfl _ hpb0
      obtain ⟨mErr, hrb0, hErrP⟩ : ∃ mErr : RM,
          rbyte { m with offset := v, data := .Names 0#u8 0#u8 (.Fixed 0#u8) sc } ((y.drop cnt)[0]'hy') = ok mErr ∧
          (mErr.out = some (.Err .Rdata) ∧ mErr.stage = .Done ∧ mErr.opt_seen = m.opt_seen ∧
            mErr.section = m.section ∧ mErr.have = m.have ∧ mErr.fixed = m.fixed) :=
        ⟨_, (rbyte_plain { m with offset := v, data := .Names 0#u8 0#u8 (.Fixed 0#u8) sc }
            ((y.drop cnt)[0]'hy') (.Failed .Rdata) hs ho (by simp only; rw [hvv, hi30]; omega) hb0).1 .Rdata rfl,
          rfl, rfl, rfl, rfl, rfl, rfl⟩
      have h1min' : min (1#usize).val (y.drop cnt).length = 1 := by show min 1 _ = 1; omega
      obtain ⟨t2, ht2, hstep2⟩ := run_loop_plain_step { m with offset := v, data := .Names 0#u8 0#u8 (.Fixed k2) sc }
        bytes t1 (y.drop cnt) rest 1#usize (.Names 0#u8 0#u8 (.Fixed 0#u8) sc) mErr hs ho
        (by rw [ht1, hrlv, show min k.val y.length = cnt from rfl, ← List.drop_drop, hdrop, List.drop_append_of_le_length (by omega)])
        hy' (by simp; omega) (by simp; omega) (by rw [hd']; rfl) (by rw [hd']; rfl) (by decide)
        (fun sk hsk => by
          have : sk = 0#usize := UScalar.eq_of_val_eq (by rw [hsk, h1min']; rfl)
          have hss0 : core.num.U8.saturating_sub 0#u8 (UScalar.cast .U8 0#usize) = 0#u8 :=
            UScalar.eq_of_val_eq (by rw [DnsName.u8_sat_sub_val]; simp)
          rw [this, hd']; simp [dns_message.DataRule.skip, dns_message.TailRule.skip, lift, hss0])
        (fun i3 hi3 => by
          have : i3 = v := UScalar.eq_of_val_eq (by rw [hi3, h1min']; simp)
          rw [this]; simpa only [h1min'] using hrb0)
      refine ⟨t2, mErr, by rw [hstep, hstep2, DnsData.loop_out mErr bytes t2 _ hErrP.1],
        (fun h => by omega), fun _ => ⟨.Rdata, hErrP⟩⟩
    · have hcnt_eq : cnt = y.length := Nat.min_eq_right (by omega)
      have hfin : dns_message.DataRule.finish (.Names 0#u8 0#u8 (.Fixed k2) sc) =
          ok (if k2 = 0#u8 then .Ok () else .Err .Rdata) := by
        simp only [dns_message.DataRule.finish, dns_message.TailRule.finish, dns_message.whole]
        by_cases h : k2 = 0#u8 <;> simp [h]
      obtain ⟨m1, hm1, hok1, herr1⟩ := (rbyte_plain { m with offset := i30, data := .Names 0#u8 0#u8 (.Fixed k1) sc }
        (y[cnt - 1]'(by omega)) (.Names 0#u8 0#u8 (.Fixed k2) sc) hs ho
        (by simp only; rw [hi30]; omega)
        (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) rfl _ (hpb _ _))).2.2
        (fun _ h => by cases h) (by simp only; rw [hi30, hcnt_eq]; omega) hs1 hs3 hcnt _ hfin
      obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
        (.Names 0#u8 0#u8 (.Fixed k1) sc) m1 hs ho hdrop hy hE hmax (by rw [hd]; rfl) (by rw [hd]; exact hrl)
        (by omega) (by rw [hd]; exact hsk)
        (fun i3 hi3 => by
          have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
          rw [this]; simpa only [hrlv] using hm1)
      by_cases heq : y.length = k.val
      · have hk2z : k2 = 0#u8 := UScalar.eq_of_val_eq (by rw [hk2v', hcnt_eq]; simp; omega)
        have hcomp := hok1 (by simp [hk2z])
        obtain ⟨_, hout1⟩ := hcomp.out_eq
        refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
          fun _ => ⟨by rw [ht1, hrlv]; exact congrArg (taken.val + ·) hcnt_eq, hcomp⟩, fun h => absurd heq h⟩
      · have hk2nz : k2 ≠ 0#u8 := fun h => heq (by
          have := congrArg UScalar.val h; rw [hk2v', hcnt_eq] at this; simp at this; omega)
        obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr1 .Rdata (by simp [hk2nz])
        refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
          fun h => absurd h heq, fun _ => ⟨.Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩⟩

theorem tail_rest_spec (m : RM) (bytes : Slice U8) (taken : Usize) (y rest : List U8)
    (sc : dns_message.NameScan)
    (hs : m.stage = .Data) (ho : m.out = none) (hd : m.data = .Names 0#u8 0#u8 .Rest sc)
    (hdrop : bytes.val.drop taken.val = y ++ rest) (hy : 0 < y.length)
    (hE : m.record.data.end.val = m.offset.val + y.length)
    (hmax : m.offset.val + y.length + 1 ≤ Usize.max)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
      DataOutcome m m' y t taken True m.lengths := by
  have hmin : min core.num.Usize.MAX.val y.length = y.length := by
    have : y.length ≤ core.num.Usize.MAX.val := by simp [core.num.Usize.MAX]; omega
    omega
  obtain ⟨i30, hi30⟩ : ∃ i30 : Usize, i30.val = m.offset.val + (y.length - 1) :=
    ⟨mkUsize (m.offset.val + (y.length - 1)), mkUsize_val _ (by omega)⟩
  have hpb : ∀ (x : U8) (o : Usize),
      dns_message.DataRule.plain_byte (.Names 0#u8 0#u8 .Rest sc) x o =
        ok (.Ok (), .Names 0#u8 0#u8 .Rest sc) := by
    intro x o; simp [dns_message.DataRule.plain_byte, dns_message.TailRule.byte, Library.result_branch_ok]
  obtain ⟨m1, hm1, hok1, -⟩ := (rbyte_plain { m with offset := i30, data := .Names 0#u8 0#u8 .Rest sc }
    (y[y.length - 1]'(by omega)) (.Names 0#u8 0#u8 .Rest sc) hs ho (by simp only; rw [hi30]; omega)
    (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) rfl _ (hpb _ _))).2.2
    (fun _ h => by cases h) (by simp only; rw [hi30]; omega) hs1 hs3 hcnt (.Ok ())
    (by simp [dns_message.DataRule.finish, dns_message.TailRule.finish])
  have hcomp := hok1 rfl
  obtain ⟨_, hout1⟩ := hcomp.out_eq
  obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest core.num.Usize.MAX
    (.Names 0#u8 0#u8 .Rest sc) m1 hs ho hdrop hy hE hmax (by rw [hd]; rfl) (by rw [hd]; rfl)
    (by simp [core.num.Usize.MAX]; scalar_tac)
    (fun sk _ => by rw [hd]; simp [dns_message.DataRule.skip, dns_message.TailRule.skip])
    (fun i3 hi3 => by
      have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hmin])
      rw [this]; simpa only [hmin] using hm1)
  refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
    fun _ => ⟨by rw [ht1, hmin], hcomp⟩, fun h => absurd trivial h⟩

/- General bridge: any `TailRule` whose `run_length`/`skip` skips only bytes that
agree with `DnsTail.tstep` folding one byte at a time agrees in `runLoop` with
`List.foldlM DnsTail.tstep (.Ok tail) y`. -/

theorem caa_byte_0 (lf b : U8) :
    dns_message.Caa.byte ⟨0#u8, lf⟩ b = ok (.Ok (), ⟨1#u8, lf⟩) := by
  unfold dns_message.Caa.byte; dsimp only; split
  · rfl
  · rename_i h; exact absurd h (by decide)
  · rename_i h; exact absurd h (by decide)
  · rename_i h _ _; exact absurd rfl h

theorem caa_byte_1 (lf b : U8) :
    dns_message.Caa.byte ⟨1#u8, lf⟩ b =
      if b = 0#u8 then ok (.Err .Rdata, ⟨1#u8, lf⟩) else ok (.Ok (), ⟨2#u8, b⟩) := by
  unfold dns_message.Caa.byte; dsimp only; split
  · rename_i h; exact absurd h (by decide)
  · rfl
  · rename_i h; exact absurd h (by decide)
  · rename_i _ h _; exact absurd rfl h

theorem caa_byte_2 (lf b : U8) :
    dns_message.Caa.byte ⟨2#u8, lf⟩ b = (do
      let okb ← dns_message.ascii_alphanumeric b
      if okb then
        let i ← lift (core.num.U8.saturating_sub lf 1#u8)
        if i = 0#u8 then ok (.Ok (), ⟨3#u8, i⟩) else ok (.Ok (), ⟨2#u8, i⟩)
      else ok (.Err .Rdata, ⟨2#u8, lf⟩)) := by
  unfold dns_message.Caa.byte; dsimp only; split
  · rename_i h; exact absurd h (by decide)
  · rename_i h; exact absurd h (by decide)
  · rfl
  · rename_i _ _ h; exact absurd rfl h

theorem caa_byte_3 (ca : dns_message.Caa) (h3 : ca.head = 3#u8) (b : U8) :
    dns_message.Caa.byte ca b = ok (.Ok (), ca) := by
  unfold dns_message.Caa.byte; rw [h3]; split
  · rename_i h; exact absurd h (by decide)
  · rename_i h; exact absurd h (by decide)
  · rename_i h; exact absurd h (by decide)
  · rfl

/-- A `TailRule` skip matches `tstep` when skipping `sk < rl` bytes on `l` (of length `sk`)
leaves `.Ok tr_skip` identical to `List.foldlM DnsTail.tstep (.Ok tr) l`. -/
theorem tail_skip_matches (tr : dns_message.TailRule) (rl : Usize)
    (hrl : dns_message.TailRule.run_length tr = ok rl) (hrl0 : 0 < rl.val) :
    ∀ (l : List U8) (sk : Usize), l.length = sk.val → sk.val < rl.val →
      ∃ tr', dns_message.TailRule.skip tr sk = ok tr' ∧
        List.foldlM DnsTail.tstep (.Ok tr) l = ok (.Ok tr') := by
  intro l sk hlen hlt
  cases tr with
  | Fixed k =>
    by_cases hk0 : k = 0#u8
    · subst hk0; simp [dns_message.TailRule.run_length] at hrl; subst hrl
      have h0 : sk = 0#usize := UScalar.eq_of_val_eq (by simp at hlt; show sk.val = 0; omega)
      have hln : l = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, h0]; rfl)
      subst h0; subst hln
      have hss0 : core.num.U8.saturating_sub 0#u8 (UScalar.cast .U8 0#usize) = 0#u8 :=
        UScalar.eq_of_val_eq (by rw [DnsName.u8_sat_sub_val]; simp)
      exact ⟨.Fixed 0#u8, by simp [dns_message.TailRule.skip, lift, hss0], rfl⟩
    · simp [dns_message.TailRule.run_length, hk0] at hrl; subst hrl
      have hskk : sk.val < k.val := by rw [u8_to_usize_val] at hlt; exact hlt
      refine ⟨.Fixed (core.num.U8.saturating_sub k (UScalar.cast .U8 sk)),
        by simp [dns_message.TailRule.skip, lift], ?_⟩
      have hfix : ∀ (xs : List U8) (k0 : U8) (sk0 : Usize), xs.length = sk0.val → sk0.val < k0.val →
          List.foldlM DnsTail.tstep (.Ok (.Fixed k0)) xs =
            ok (.Ok (.Fixed (core.num.U8.saturating_sub k0 (UScalar.cast .U8 sk0)))) := by
        intro xs
        induction xs with
        | nil =>
          intro k0 sk0 h0 _
          have hs0 : sk0 = 0#usize := UScalar.eq_of_val_eq (by simp at h0; show sk0.val = 0; omega)
          subst hs0
          show ok (core.result.Result.Ok (dns_message.TailRule.Fixed k0)) =
            ok (core.result.Result.Ok (dns_message.TailRule.Fixed _))
          congr 3; apply UScalar.eq_of_val_eq
          rw [DnsName.u8_sat_sub_val]; simp
        | cons x xs ih =>
          intro k0 sk0 hl0 hlt0
          have hk0255 : k0.val < 256 := by scalar_tac
          have hknz : k0 ≠ 0#u8 := fun h => by rw [h] at hlt0; simp at hlt0
          obtain ⟨k', hk', hk'v⟩ := Library.ok_of_spec (U8.sub_spec (x := k0) (y := 1#u8) (by simp at hlt0 ⊢; omega))
          have hstep : dns_message.TailRule.byte (.Fixed k0) x = ok (.Ok (), .Fixed k') := by
            simp [dns_message.TailRule.byte, hknz, hk']
          rw [DnsTail.fold_step _ _ x xs hstep]
          obtain ⟨sk', hsk', hsk'v⟩ := DnsData.usize_sub_some sk0 1#usize (by simp at hl0 ⊢; omega)
          rw [ih k' sk' (by simp at hl0 hsk'v ⊢; omega) (by rw [hk'v.1, hsk'v]; simp at hl0 hlt0 ⊢; omega)]
          congr 3; apply UScalar.eq_of_val_eq
          simp only [List.length_cons] at hl0
          simp only [DnsName.u8_sat_sub_val, u8_cast_val sk0 (by omega),
            u8_cast_val sk' (by rw [hsk'v]; simp only [show (1#usize : Usize).val = 1 from rfl]; omega),
            hk'v.1, hsk'v, show (1#u8 : U8).val = 1 from rfl, show (1#usize : Usize).val = 1 from rfl]
          omega
      exact hfix l k sk hlen hskk
  | Rest =>
    refine ⟨.Rest, rfl, ?_⟩
    clear hlen hlt hrl hrl0
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [DnsTail.fold_step _ _ x xs rfl]; exact ih
  | Bitmaps bm =>
    by_cases h2 : bm.head = 2#u8 ∧ bm.left ≠ 0#u8
    · obtain ⟨hh2, hlnz⟩ := h2
      have hrl' : rl = UScalar.cast .Usize bm.left := by
        have : dns_message.TailRule.run_length (.Bitmaps bm) = ok (UScalar.cast .Usize bm.left) := by
          simp only [dns_message.TailRule.run_length, hh2]
          change (if bm.left != 0#u8 then ok (UScalar.cast .Usize bm.left) else ok 1#usize) = _
          simp [hlnz]
        rw [this, ok.injEq] at hrl; exact hrl.symm
      subst hrl'
      have hskl : sk.val < bm.left.val := by rw [u8_to_usize_val] at hlt; exact hlt
      refine ⟨.Bitmaps { bm with left := core.num.U8.saturating_sub bm.left (UScalar.cast .U8 sk) },
        by simp [dns_message.TailRule.skip, lift], ?_⟩
      have hbm : ∀ (xs : List U8) (bm0 : dns_message.Bitmaps) (sk0 : Usize),
          bm0.head = 2#u8 → xs.length = sk0.val → sk0.val < bm0.left.val →
          List.foldlM DnsTail.tstep (.Ok (.Bitmaps bm0)) xs =
            ok (.Ok (.Bitmaps { bm0 with left := core.num.U8.saturating_sub bm0.left (UScalar.cast .U8 sk0) })) := by
        intro xs
        induction xs with
        | nil =>
          intro bm0 sk0 _ h0 _
          have hs0 : sk0 = 0#usize := UScalar.eq_of_val_eq (by simp at h0; show sk0.val = 0; omega)
          subst hs0
          have heq : core.num.U8.saturating_sub bm0.left (UScalar.cast .U8 0#usize) = bm0.left := by
            apply UScalar.eq_of_val_eq; rw [DnsName.u8_sat_sub_val]; simp
          rw [heq]; cases bm0; rfl
        | cons x xs ih =>
          intro bm0 sk0 hh0 hl0 hlt0
          have hl255 : bm0.left.val < 256 := by scalar_tac
          have hgt1 : ¬ bm0.left.val ≤ 1 := by simp at hl0; omega
          have hb := DnsTail.bitmaps_byte_eq bm0 x
          rw [ite_eq_right (by rw [hh0]; decide), ite_eq_right (by rw [hh0]; decide),
            ite_eq_right hgt1] at hb
          rw [List.foldlM_cons, DnsTail.tstep_bm _ _ _ _ hb, bind_tc_ok]
          obtain ⟨sk', hsk', hsk'v⟩ := DnsData.usize_sub_some sk0 1#usize (by simp at hl0 ⊢; omega)
          have hsub : (core.num.U8.saturating_sub bm0.left 1#u8).val = bm0.left.val - 1 := by
            rw [DnsName.u8_sat_sub_val]; rfl
          rw [ih { bm0 with left := core.num.U8.saturating_sub bm0.left 1#u8 } sk' hh0
            (by simp at hl0 hsk'v ⊢; omega) (by simp only [hsub, hsk'v]; simp at hl0 hlt0 ⊢; omega)]
          congr 3; congr 1; apply UScalar.eq_of_val_eq
          simp only [List.length_cons] at hl0
          simp only [DnsName.u8_sat_sub_val, u8_cast_val sk0 (by omega),
            u8_cast_val sk' (by rw [hsk'v]; simp only [show (1#usize : Usize).val = 1 from rfl]; omega),
            hsub, hsk'v, show (1#usize : Usize).val = 1 from rfl]; omega
      exact hbm l bm sk hh2 hlen hskl
    · have hrl1 : rl = 1#usize := by
        simp only [dns_message.TailRule.run_length] at hrl
        split at hrl
        · rename_i hh2
          by_cases hlnz : bm.left = 0#u8
          · simp [hlnz] at hrl; exact hrl.symm
          · exact absurd ⟨hh2, hlnz⟩ h2
        · simp at hrl; exact hrl.symm
      subst hrl1
      have h0 : sk = 0#usize := UScalar.eq_of_val_eq (by simp at hlt; show sk.val = 0; omega)
      have hln : l = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, h0]; rfl)
      subst h0; subst hln
      refine ⟨.Bitmaps bm, ?_, rfl⟩
      have heq : core.num.U8.saturating_sub bm.left (UScalar.cast .U8 0#usize) = bm.left := by
        apply UScalar.eq_of_val_eq; rw [DnsName.u8_sat_sub_val]; simp
      simp [dns_message.TailRule.skip, lift, heq]
  | SvcParams sp =>
    by_cases h4 : sp.head = 4#u8 ∧ sp.left ≠ 0#u16
    · obtain ⟨hh4, hlnz⟩ := h4
      have hrl' : rl = UScalar.cast .Usize sp.left := by
        have : dns_message.TailRule.run_length (.SvcParams sp) = ok (UScalar.cast .Usize sp.left) := by
          simp only [dns_message.TailRule.run_length, hh4]
          change (if sp.left != 0#u16 then ok (UScalar.cast .Usize sp.left) else ok 1#usize) = _
          simp [hlnz]
        rw [this, ok.injEq] at hrl; exact hrl.symm
      subst hrl'
      have hskl : sk.val < sp.left.val := by rw [u16_to_usize_val] at hlt; exact hlt
      refine ⟨.SvcParams { sp with left := core.num.U16.saturating_sub sp.left (UScalar.cast .U16 sk) },
        by simp [dns_message.TailRule.skip, lift], ?_⟩
      have hsp : ∀ (xs : List U8) (sp0 : dns_message.SvcParams) (sk0 : Usize),
          sp0.head = 4#u8 → xs.length = sk0.val → sk0.val < sp0.left.val →
          List.foldlM DnsTail.tstep (.Ok (.SvcParams sp0)) xs =
            ok (.Ok (.SvcParams { sp0 with left := core.num.U16.saturating_sub sp0.left (UScalar.cast .U16 sk0) })) := by
        intro xs
        induction xs with
        | nil =>
          intro sp0 sk0 _ h0 _
          have hs0 : sk0 = 0#usize := UScalar.eq_of_val_eq (by simp at h0; show sk0.val = 0; omega)
          subst hs0
          have heq : core.num.U16.saturating_sub sp0.left (UScalar.cast .U16 0#usize) = sp0.left := by
            apply UScalar.eq_of_val_eq; rw [DnsTail.u16_sat_sub_val]; simp
          rw [heq]; cases sp0; rfl
        | cons x xs ih =>
          intro sp0 sk0 hh0 hl0 hlt0
          have hl65 : sp0.left.val < 65536 := by scalar_tac
          have hsub : (core.num.U16.saturating_sub sp0.left 1#u16).val = sp0.left.val - 1 := by
            rw [DnsTail.u16_sat_sub_val]; rfl
          have hsubnz : core.num.U16.saturating_sub sp0.left 1#u16 ≠ 0#u16 := fun h => by
            have := congrArg UScalar.val h; rw [hsub] at this; simp at this hl0; omega
          have hb := DnsTail.svc_byte_eq sp0 x
          rw [ite_eq_right (by rw [hh0]; decide), ite_eq_right (by rw [hh0]; decide),
            ite_eq_right (by rw [hh0]; decide), ite_eq_right (by rw [hh0]; decide),
            ite_eq_right hsubnz] at hb
          rw [List.foldlM_cons, DnsTail.tstep_svc _ _ _ _ hb, bind_tc_ok]
          obtain ⟨sk', hsk', hsk'v⟩ := DnsData.usize_sub_some sk0 1#usize (by simp at hl0 ⊢; omega)
          rw [ih { sp0 with left := core.num.U16.saturating_sub sp0.left 1#u16 } sk' hh0
            (by simp at hl0 hsk'v ⊢; omega) (by simp only [hsub, hsk'v]; simp at hl0 hlt0 ⊢; omega)]
          congr 3; congr 1; apply UScalar.eq_of_val_eq
          simp only [List.length_cons] at hl0
          simp only [DnsTail.u16_sat_sub_val, u16_cast_val sk0 (by omega),
            u16_cast_val sk' (by rw [hsk'v]; simp only [show (1#usize : Usize).val = 1 from rfl]; omega),
            hsub, hsk'v, show (1#usize : Usize).val = 1 from rfl]; omega
      exact hsp l sp sk hh4 hlen hskl
    · have hrl1 : rl = 1#usize := by
        simp only [dns_message.TailRule.run_length] at hrl
        split at hrl
        · rename_i hh4
          by_cases hlnz : sp.left = 0#u16
          · simp [hlnz] at hrl; exact hrl.symm
          · exact absurd ⟨hh4, hlnz⟩ h4
        · simp at hrl; exact hrl.symm
      subst hrl1
      have h0 : sk = 0#usize := UScalar.eq_of_val_eq (by simp at hlt; show sk.val = 0; omega)
      have hln : l = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, h0]; rfl)
      subst h0; subst hln
      refine ⟨.SvcParams sp, ?_, rfl⟩
      have heq : core.num.U16.saturating_sub sp.left (UScalar.cast .U16 0#usize) = sp.left := by
        apply UScalar.eq_of_val_eq; rw [DnsTail.u16_sat_sub_val]; simp
      simp [dns_message.TailRule.skip, lift, heq]
  | Tsig ts =>
    by_cases hmo : (ts.part = .Mac ∨ ts.part = .Other) ∧ ts.left ≠ 0#u16
    · obtain ⟨hpt, hlnz⟩ := hmo
      have hrl' : rl = UScalar.cast .Usize ts.left := by
        rcases hpt with hp | hp <;> (simp [dns_message.TailRule.run_length, hp, hlnz] at hrl; exact hrl.symm)
      subst hrl'
      have hskl : sk.val < ts.left.val := by rw [u16_to_usize_val] at hlt; exact hlt
      refine ⟨.Tsig { ts with left := core.num.U16.saturating_sub ts.left (UScalar.cast .U16 sk) },
        by simp [dns_message.TailRule.skip, lift], ?_⟩
      have hts : ∀ (xs : List U8) (ts0 : dns_message.Tsig) (sk0 : Usize),
          (ts0.part = .Mac ∨ ts0.part = .Other) → xs.length = sk0.val → sk0.val < ts0.left.val →
          List.foldlM DnsTail.tstep (.Ok (.Tsig ts0)) xs =
            ok (.Ok (.Tsig { ts0 with left := core.num.U16.saturating_sub ts0.left (UScalar.cast .U16 sk0) })) := by
        intro xs
        induction xs with
        | nil =>
          intro ts0 sk0 _ h0 _
          have hs0 : sk0 = 0#usize := UScalar.eq_of_val_eq (by simp at h0; show sk0.val = 0; omega)
          subst hs0
          have heq : core.num.U16.saturating_sub ts0.left (UScalar.cast .U16 0#usize) = ts0.left := by
            apply UScalar.eq_of_val_eq; rw [DnsTail.u16_sat_sub_val]; simp
          rw [heq]; cases ts0; rfl
        | cons x xs ih =>
          intro ts0 sk0 hp0 hl0 hlt0
          have hl65 : ts0.left.val < 65536 := by scalar_tac
          have hsub : (core.num.U16.saturating_sub ts0.left 1#u16).val = ts0.left.val - 1 := by
            rw [DnsTail.u16_sat_sub_val]; rfl
          have hsubnz : core.num.U16.saturating_sub ts0.left 1#u16 ≠ 0#u16 := fun h => by
            have := congrArg UScalar.val h; rw [hsub] at this; simp at this hl0; omega
          have hb : dns_message.TailRule.byte (.Tsig ts0) x =
              ok (.Ok (), .Tsig { ts0 with left := core.num.U16.saturating_sub ts0.left 1#u16 }) := by
            rcases hp0 with hp | hp <;>
              simp [dns_message.TailRule.byte, dns_message.Tsig.byte, hp, lift, hsubnz]
          rw [DnsTail.fold_step _ _ x xs hb]
          obtain ⟨sk', hsk', hsk'v⟩ := DnsData.usize_sub_some sk0 1#usize (by simp at hl0 ⊢; omega)
          rw [ih { ts0 with left := core.num.U16.saturating_sub ts0.left 1#u16 } sk' hp0
            (by simp at hl0 hsk'v ⊢; omega) (by simp only [hsub, hsk'v]; simp at hl0 hlt0 ⊢; omega)]
          congr 3; congr 1; apply UScalar.eq_of_val_eq
          simp only [List.length_cons] at hl0
          simp only [DnsTail.u16_sat_sub_val, u16_cast_val sk0 (by omega),
            u16_cast_val sk' (by rw [hsk'v]; simp only [show (1#usize : Usize).val = 1 from rfl]; omega),
            hsub, hsk'v, show (1#usize : Usize).val = 1 from rfl]; omega
      exact hts l ts sk hpt hlen hskl
    · have hrl1 : rl = 1#usize := by
        cases hp : ts.part with
        | Head | Trailer | Done => simp [dns_message.TailRule.run_length, hp] at hrl; exact hrl.symm
        | Mac =>
          have hz : ts.left = 0#u16 := by by_contra hn; exact hmo ⟨Or.inl hp, hn⟩
          simp [dns_message.TailRule.run_length, hp, hz] at hrl; exact hrl.symm
        | Other =>
          have hz : ts.left = 0#u16 := by by_contra hn; exact hmo ⟨Or.inr hp, hn⟩
          simp [dns_message.TailRule.run_length, hp, hz] at hrl; exact hrl.symm
      subst hrl1
      have h0 : sk = 0#usize := UScalar.eq_of_val_eq (by simp at hlt; show sk.val = 0; omega)
      have hln : l = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, h0]; rfl)
      subst h0; subst hln
      refine ⟨.Tsig ts, ?_, rfl⟩
      have heq : core.num.U16.saturating_sub ts.left (UScalar.cast .U16 0#usize) = ts.left := by
        apply UScalar.eq_of_val_eq; rw [DnsTail.u16_sat_sub_val]; simp
      simp [dns_message.TailRule.skip, lift, heq]
  | Nxt nx =>
    simp [dns_message.TailRule.run_length] at hrl; subst hrl
    have h0 : sk = 0#usize := UScalar.eq_of_val_eq (by simp at hlt; show sk.val = 0; omega)
    have hln : l = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, h0]; rfl)
    subst h0; subst hln
    exact ⟨.Nxt nx, rfl, rfl⟩
  | Caa ca =>
    by_cases h3 : ca.head = 3#u8
    · refine ⟨.Caa ca, rfl, ?_⟩
      clear hlen hlt hrl hrl0
      induction l with
      | nil => rfl
      | cons x xs ih =>
        have hb : dns_message.TailRule.byte (.Caa ca) x = ok (.Ok (), .Caa ca) := by
          simp [dns_message.TailRule.byte, caa_byte_3 ca h3]
        rw [DnsTail.fold_step _ _ x xs hb]; exact ih
    · have hrl1 : rl = 1#usize := by
        simp only [dns_message.TailRule.run_length] at hrl
        split at hrl
        · rename_i hh3; exact absurd hh3 h3
        · simp at hrl; exact hrl.symm
      subst hrl1
      have h0 : sk = 0#usize := UScalar.eq_of_val_eq (by simp at hlt; show sk.val = 0; omega)
      have hln : l = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, h0]; rfl)
      subst h0; subst hln
      exact ⟨.Caa ca, rfl, rfl⟩

theorem tail_run_length_pos (tr : dns_message.TailRule) :
    ∃ rl : Usize, dns_message.TailRule.run_length tr = ok rl ∧ 0 < rl.val := by
  cases tr with
  | Fixed k =>
    by_cases h : k = 0#u8
    · exact ⟨1#usize, by simp [dns_message.TailRule.run_length, h], by decide⟩
    · refine ⟨UScalar.cast .Usize k, by simp [dns_message.TailRule.run_length, h], ?_⟩
      rw [u8_to_usize_val]
      rcases Nat.eq_zero_or_pos k.val with hz | hp
      · exact absurd (UScalar.eq_of_val_eq (by simpa using hz)) h
      · exact hp
  | Rest => exact ⟨core.num.Usize.MAX, rfl, by simp [core.num.Usize.MAX]; scalar_tac⟩
  | Bitmaps bm =>
    by_cases h : bm.head = 2#u8 ∧ bm.left ≠ 0#u8
    · refine ⟨UScalar.cast .Usize bm.left, ?_, ?_⟩
      · simp only [dns_message.TailRule.run_length, h.1]
        change (if bm.left != 0#u8 then ok (UScalar.cast .Usize bm.left) else ok 1#usize) = _
        simp [h.2]
      · rw [u8_to_usize_val]
        rcases Nat.eq_zero_or_pos bm.left.val with hz | hp
        · exact absurd (UScalar.eq_of_val_eq (by simpa using hz)) h.2
        · exact hp
    · refine ⟨1#usize, ?_, by decide⟩
      simp only [dns_message.TailRule.run_length]
      split
      · rename_i hh2
        have hz : bm.left = 0#u8 := by by_contra hn; exact h ⟨hh2, hn⟩
        simp [hz]
      · rfl
  | SvcParams sp =>
    by_cases h : sp.head = 4#u8 ∧ sp.left ≠ 0#u16
    · refine ⟨UScalar.cast .Usize sp.left, ?_, ?_⟩
      · simp only [dns_message.TailRule.run_length, h.1]
        change (if sp.left != 0#u16 then ok (UScalar.cast .Usize sp.left) else ok 1#usize) = _
        simp [h.2]
      · rw [u16_to_usize_val]
        rcases Nat.eq_zero_or_pos sp.left.val with hz | hp
        · exact absurd (UScalar.eq_of_val_eq (by simpa using hz)) h.2
        · exact hp
    · refine ⟨1#usize, ?_, by decide⟩
      simp only [dns_message.TailRule.run_length]
      split
      · rename_i hh4
        have hz : sp.left = 0#u16 := by by_contra hn; exact h ⟨hh4, hn⟩
        simp [hz]
      · rfl
  | Tsig ts =>
    cases hp : ts.part with
    | Head | Trailer | Done => exact ⟨1#usize, by simp [dns_message.TailRule.run_length, hp], by decide⟩
    | Mac | Other =>
      by_cases hz : ts.left = 0#u16
      · exact ⟨1#usize, by simp [dns_message.TailRule.run_length, hp, hz], by decide⟩
      · refine ⟨UScalar.cast .Usize ts.left, by simp [dns_message.TailRule.run_length, hp, hz], ?_⟩
        rw [u16_to_usize_val]
        rcases Nat.eq_zero_or_pos ts.left.val with h0 | hpos
        · exact absurd (UScalar.eq_of_val_eq (by simpa using h0)) hz
        · exact hpos
  | Nxt _ => exact ⟨1#usize, rfl, by decide⟩
  | Caa ca =>
    by_cases h : ca.head = 3#u8
    · refine ⟨core.num.Usize.MAX, ?_, by simp [core.num.Usize.MAX]; scalar_tac⟩
      simp only [dns_message.TailRule.run_length, h]; rfl
    · refine ⟨1#usize, ?_, by decide⟩
      simp only [dns_message.TailRule.run_length]
      split
      · rename_i hh3; exact absurd hh3 h
      · rfl

theorem tail_finish_ok (tr : dns_message.TailRule) :
    ∃ fr, dns_message.TailRule.finish tr = ok fr := by
  have hwhole : ∀ b : Bool, ∃ fr, dns_message.whole b = ok fr := fun b => by cases b <;> exact ⟨_, rfl⟩
  have hnxt : ∀ nx : dns_message.Nxt, ∃ b, dns_message.Nxt.whole nx = ok b := by
    intro nx
    unfold dns_message.Nxt.whole
    split
    · split
      · exact ⟨_, rfl⟩
      · split
        · split
          · split
            · obtain ⟨z, hz, -⟩ := Library.ok_of_spec
                (U8.ShiftRight_IScalar_spec nx.fourth 1#i32 (by decide) (by decide))
              simp only [hz, bind_ok, lift]; exact ⟨_, rfl⟩
            · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  cases tr with
  | Fixed k => exact hwhole _
  | Rest => exact ⟨_, rfl⟩
  | Bitmaps bm =>
    simp only [dns_message.TailRule.finish, dns_message.Bitmaps.whole]
    split <;> (simp only [bind_ok]; exact hwhole _)
  | SvcParams sp => exact hwhole _
  | Tsig ts =>
    simp only [dns_message.TailRule.finish]
    cases ts.part <;> (simp only [bind_ok]; exact hwhole _)
  | Nxt nx =>
    obtain ⟨b, hb⟩ := hnxt nx
    simp only [dns_message.TailRule.finish, hb, bind_ok]
    exact hwhole b
  | Caa ca => exact hwhole _

/-- **Unified `TailRule` loop theorem!** Running `ReadMessage::run` from
`DataRule::Names 0 0 tr sc` over `y` produces the exact same acceptance result as
folding `y` through `DnsTail.tstep` (byte-by-byte `TailRule::byte`) and checking `DnsTail.Accepts`! -/
theorem loop_tail_fold (bytes : Slice U8) (rest : List U8) :
    ∀ (n : Nat) (m : RM) (taken : Usize) (y : List U8) (tr : dns_message.TailRule)
      (sc : dns_message.NameScan) (fin : core.result.Result dns_message.TailRule dns_message.Error),
      y.length = n → 0 < y.length →
      bytes.val.drop taken.val = y ++ rest →
      m.stage = .Data → m.out = none → m.data = .Names 0#u8 0#u8 tr sc →
      m.record.data.end.val = m.offset.val + y.length →
      m.offset.val + y.length + 1 ≤ Usize.max →
      1 ≤ m.section.val → m.section.val ≤ 3 → m.counts.val[m.section.val]! ≠ 0#u16 →
      List.foldlM DnsTail.tstep (.Ok tr) y = ok fin →
      ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
        DataOutcome m m' y t taken (DnsTail.Accepts fin) m.lengths := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m taken y tr sc fin hn hy hdrop hs ho hd hE hmax hs1 hs3 hcnt hfold
    obtain ⟨rl, hrl, hrl0⟩ := tail_run_length_pos tr
    let cnt := min rl.val y.length
    have hcnt0 : 0 < cnt := by simp only [cnt]; omega
    have hcnty : cnt ≤ y.length := by simp only [cnt]; omega
    have hsplit : y = y.take (cnt - 1) ++ (y[cnt - 1]'(by omega)) :: y.drop cnt := by
      have h1 := List.take_append_drop (cnt - 1) y
      have h2 := List.drop_eq_getElem_cons (l := y) (i := cnt - 1) (by omega)
      rw [h2, show cnt - 1 + 1 = cnt by omega] at h1
      exact h1.symm
    rw [hsplit, List.foldlM_append] at hfold
    obtain ⟨sk0, hsk0v⟩ : ∃ sk0 : Usize, sk0.val = cnt - 1 :=
      ⟨mkUsize (cnt - 1), mkUsize_val _ (by omega)⟩
    obtain ⟨tr1, hsk1, hfold1⟩ := tail_skip_matches tr rl hrl hrl0 (y.take (cnt - 1)) sk0
      (by simp; omega) (by rw [hsk0v]; simp only [cnt]; omega)
    rw [hfold1, bind_tc_ok, List.foldlM_cons] at hfold
    obtain ⟨st2, hstep2, hrest⟩ := DnsNameRun.bind_ok_inv hfold
    unfold DnsTail.tstep at hstep2
    obtain ⟨⟨rb, tr2⟩, htb, hst2⟩ := DnsNameRun.bind_ok_inv hstep2
    obtain ⟨i30, hi30⟩ : ∃ i30 : Usize, i30.val = m.offset.val + (cnt - 1) :=
      ⟨mkUsize (m.offset.val + (cnt - 1)), mkUsize_val _ (by omega)⟩
    have hsk_all : ∀ sk : Usize, sk.val = min rl.val y.length - 1 →
        dns_message.DataRule.skip (.Names 0#u8 0#u8 tr sc) sk = ok (.Names 0#u8 0#u8 tr1 sc) := by
      intro sk hsk
      have : sk = sk0 := UScalar.eq_of_val_eq (by rw [hsk, hsk0v])
      rw [this]; simp [dns_message.DataRule.skip, hsk1]
    rcases rb with u | e
    · change ok (.Ok tr2) = ok st2 at hst2; rw [ok.injEq] at hst2; subst hst2
      have hpb : dns_message.DataRule.plain_byte (.Names 0#u8 0#u8 tr1 sc) (y[cnt - 1]'(by omega)) i30 =
          ok (.Ok (), .Names 0#u8 0#u8 tr2 sc) := by
        simp [dns_message.DataRule.plain_byte, htb, Library.result_branch_ok]
      have hb := data_byte_of_plain _ _ _ i30 m.lengths m.labels (fun _ h => by cases h) rfl _ hpb
      by_cases hlast : cnt < y.length
      · obtain ⟨v, hvv, hm1⟩ := (rbyte_plain { m with offset := i30, data := .Names 0#u8 0#u8 tr1 sc }
          (y[cnt - 1]'(by omega)) (.Names 0#u8 0#u8 tr2 sc) hs ho (by simp only; rw [hi30]; omega) hb).2.1
          (fun _ h => by cases h) (by simp only; rw [hi30]; omega)
        simp only at hvv
        obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
          (.Names 0#u8 0#u8 tr1 sc) _ hs ho hdrop hy hE hmax (by rw [hd]; rfl)
          (by rw [hd]; exact hrl) hrl0 (by rw [hd]; exact hsk_all)
          (fun i3 hi3 => by
            have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30])
            rw [this]; exact hm1)
        obtain ⟨tf, mf, hloop, hout⟩ := ih (y.length - cnt) (by omega)
          { m with offset := v, data := .Names 0#u8 0#u8 tr2 sc } t1 (y.drop cnt) tr2 sc fin
          (by simp) (by simp; omega)
          (by rw [ht1, ← List.drop_drop, hdrop, List.drop_append_of_le_length hcnty])
          hs ho rfl (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega) hs1 hs3 hcnt hrest
        refine ⟨tf, mf, by rw [hstep, hloop], ?_, hout.2⟩
        intro hacc; obtain ⟨htf, hcomp⟩ := hout.1 hacc
        exact ⟨by simp at htf ⊢; omega, hcomp⟩
      · have hcy : cnt = y.length := by omega
        rw [hcy, List.drop_length, List.foldlM_nil] at hrest
        simp only [pure, ok.injEq] at hrest; subst hrest
        obtain ⟨fr, hfr⟩ := tail_finish_ok tr2
        have hfin : dns_message.DataRule.finish (.Names 0#u8 0#u8 tr2 sc) = ok fr := by
          simp [dns_message.DataRule.finish, hfr]
        obtain ⟨m1, hm1, hok1, herr1⟩ := (rbyte_plain { m with offset := i30, data := .Names 0#u8 0#u8 tr1 sc }
          (y[cnt - 1]'(by omega)) (.Names 0#u8 0#u8 tr2 sc) hs ho (by simp only; rw [hi30]; omega) hb).2.2
          (fun _ h => by cases h) (by simp only; rw [hi30, hcy]; omega) hs1 hs3 hcnt fr hfin
        obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
          (.Names 0#u8 0#u8 tr1 sc) m1 hs ho hdrop hy hE hmax (by rw [hd]; rfl)
          (by rw [hd]; exact hrl) hrl0 (by rw [hd]; exact hsk_all)
          (fun i3 hi3 => by
            have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30])
            rw [this]; exact hm1)
        rcases fr with u | e
        · have hcomp := hok1 rfl
          obtain ⟨_, hout1⟩ := hcomp.out_eq
          refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
            (fun _ => ⟨by rw [ht1, show min rl.val y.length = y.length from hcy], hcomp⟩),
            fun hno => absurd ⟨tr2, rfl, hfr⟩ hno⟩
        · obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr1 e rfl
          refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1],
            (fun hacc => by obtain ⟨t, ht, htf⟩ := hacc; cases ht; rw [hfr, ok.injEq] at htf; cases htf),
            fun _ => ⟨e, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩⟩
    · change ok (.Err e) = ok st2 at hst2; rw [ok.injEq] at hst2; subst hst2
      rw [DnsTail.fold_err, ok.injEq] at hrest; subst hrest
      have hpb : dns_message.DataRule.plain_byte (.Names 0#u8 0#u8 tr1 sc) (y[cnt - 1]'(by omega)) i30 =
          ok (.Err e, .Names 0#u8 0#u8 tr2 sc) := by
        simp [dns_message.DataRule.plain_byte, htb, Library.result_branch_err, Library.result_residual_same]
      have hb := data_byte_of_plain _ _ _ i30 m.lengths m.labels (fun _ h => by cases h) rfl _ hpb
      obtain ⟨mErr, hrb, hErrP⟩ : ∃ mErr : RM,
          rbyte { m with offset := i30, data := .Names 0#u8 0#u8 tr1 sc } (y[cnt - 1]'(by omega)) = ok mErr ∧
          (mErr.out = some (.Err e) ∧ mErr.stage = .Done ∧ mErr.opt_seen = m.opt_seen ∧
            mErr.section = m.section ∧ mErr.have = m.have ∧ mErr.fixed = m.fixed) :=
        ⟨_, (rbyte_plain { m with offset := i30, data := .Names 0#u8 0#u8 tr1 sc }
            (y[cnt - 1]'(by omega)) (.Failed e) hs ho (by simp only; rw [hi30]; omega) hb).1 e rfl,
          rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
        (.Names 0#u8 0#u8 tr1 sc) mErr hs ho hdrop hy hE hmax (by rw [hd]; rfl)
        (by rw [hd]; exact hrl) hrl0 (by rw [hd]; exact hsk_all)
        (fun i3 hi3 => by
          have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30])
          rw [this]; exact hrb)
      refine ⟨t1, mErr, by rw [hstep, DnsData.loop_out mErr bytes t1 _ hErrP.1],
        fun hacc => absurd hacc (DnsTail.not_accepts_err e),
        fun _ => ⟨e, hErrP⟩⟩


end DnsRData
