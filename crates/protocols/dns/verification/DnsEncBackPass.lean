import DnsEncWalkOctets
import DnsEncEmitDefs

/-! # `Walk::run` and `Walk::octets`, forward and backward

Sole spec module for `Walk::run`, `Walk::octets`, and `Walk::octets_loop`. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncWalk

theorem walk_run_ok (w : dns_message.Walk) (bytes : Slice U8) (e rl : Usize)
    (hrl : dns_message.DataRule.run_length w.rule = ok rl)
    (hat : w.at.val ≤ e.val) (m : Nat) (hm : m = min rl.val (e.val - w.at.val)) (hm1 : 1 ≤ m)
    (s : dns_message.DataRule)
    (hs : ∀ i2 : Usize, i2.val = m - 1 → dns_message.DataRule.skip w.rule i2 = ok s)
    (x : U8) (hx : bytes.val[w.at.val + (m - 1)]? = some x)
    (r3 : dns_message.DataRule)
    (hp : ∀ l : Usize, l.val = w.at.val + (m - 1) →
      dns_message.DataRule.plain_byte s x l = ok (.Ok (), r3))
    (hsz : w.size.val + m ≤ Usize.max) (hlen : w.at.val + m ≤ bytes.val.length)
    (hmax : bytes.val.length + 65600 ≤ Usize.max) :
    ∃ (at1 size1 : Usize), at1.val = w.at.val + m ∧ size1.val = w.size.val + m ∧
      dns_message.Walk.run w bytes e =
        ok (.Ok (), { w with size := size1, rule := r3, «at» := at1 }) := by
  have h1u : (1#usize : Usize).val = 1 := rfl
  obtain ⟨z, hz, hzv⟩ := usize_sub_ok e w.at hat
  have hrunv : (core.cmp.impls.OrdUsize.min rl z).val = m := by
    rw [DnsRData.ord_usize_min_val, hzv, hm]
  have hne0 : core.cmp.impls.OrdUsize.min rl z ≠ 0#usize := fun h0 => by
    have := congrArg UScalar.val h0; rw [hrunv] at this; simp at this; omega
  obtain ⟨i2, hi2, hi2v⟩ := usize_sub_ok (core.cmp.impls.OrdUsize.min rl z) 1#usize (by
    rw [hrunv]; show 1 ≤ m; omega)
  have hi2m : i2.val = m - 1 := by rw [hi2v, hrunv, h1u]
  obtain ⟨last, hlast', hlastv⟩ := usize_add_ok w.at i2 (by omega)
  have hlastm : last.val = w.at.val + (m - 1) := by rw [hlastv, hi2m]
  have hltb : last.val < bytes.val.length := by rw [hlastm]; omega
  have hbyte : bytes.val[last.val]'hltb = x := by
    have h1 : bytes.val[last.val]? = some x := by
      rw [← hx, hlastm]
    rw [List.getElem?_eq_getElem hltb] at h1
    exact Option.some.inj h1
  obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok last 1#usize (by omega)
  refine ⟨i4, core.num.Usize.saturating_add w.size (core.cmp.impls.OrdUsize.min rl z), ?_, ?_, ?_⟩
  · rw [hi4v, hlastm]; omega
  · rw [core.num.Usize.saturating_add_val_eq, hrunv]
    exact Nat.min_eq_right (by scalar_tac)
  · rw [dns_message.Walk.run, hrl]
    simp only [bind_ok]
    rw [hz]
    simp only [bind_ok, lift]
    rw [ite_eq_right hne0, hi2, bind_ok, hs i2 hi2m, bind_ok, hlast', bind_ok,
      DnsData.get_at bytes last hltb]
    simp only [bind_ok]
    rw [hbyte, hp last hlastm]
    simp [Library.result_branch_ok, hi4]

/-! ## Loops -/

theorem loop_stop (w : dns_message.Walk) (bytes : Slice U8) (e : Usize)
    (h : w.at.val = e.val ∨ dns_message.DataRule.at_name w.rule = ok true) :
    dns_message.Walk.octets_loop w bytes e none = ok (w.names, w.count, w.size, w.rule, w.at, none) := by
  rw [dns_message.Walk.octets_loop]
  rcases h with h | h
  · have hn : ¬ w.at < e := by
      intro hl; have := (UScalar.lt_equiv w.at e).mp hl; omega
    simp [hn]
  · by_cases hl : w.at < e
    · simp [hl, h]
    · simp [hl]

theorem loop_run (w : dns_message.Walk) (bytes : Slice U8) (e : Usize) (w1 : dns_message.Walk)
    (hlt : w.at.val < e.val) (hn : dns_message.DataRule.at_name w.rule = ok false)
    (hrun : dns_message.Walk.run w bytes e = ok (.Ok (), w1)) :
    dns_message.Walk.octets_loop w bytes e none = dns_message.Walk.octets_loop w1 bytes e none := by
  rw [dns_message.Walk.octets_loop]
  have hl' : w.at < e := (UScalar.lt_equiv w.at e).mpr hlt
  simp [hl', hn, hrun]

/-! ## The loop over a clean run -/

theorem loop_clean (n : Nat) : ∀ (w : dns_message.Walk) (bytes : Slice U8) (e : Usize)
    (r' : dns_message.DataRule),
    Clean w.rule w.at (octs bytes w.at.val n) r' →
    w.at.val + n ≤ e.val → e.val ≤ bytes.length → bytes.length + 65600 ≤ Usize.max →
    w.size.val + n ≤ Usize.max →
    (w.at.val + n = e.val ∨ dns_message.DataRule.at_name r' = ok true) →
    ∃ (at' size' : Usize), at'.val = w.at.val + n ∧ size'.val = w.size.val + n ∧
      dns_message.Walk.octets_loop w bytes e none =
        ok (w.names, w.count, size', r', at', none) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w bytes e r' hc hle he hmax hsz hstop
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    rw [octs_nil] at hc
    have hr := clean_nil_eq hc
    subst hr
    refine ⟨w.at, w.size, by simp, by simp, ?_⟩
    rcases hstop with h | h
    · exact loop_stop w bytes e (Or.inl (by simpa using h))
    · exact loop_stop w bytes e (Or.inr h)
  · have hL : bytes.length = bytes.val.length := rfl
    have hat_lt : w.at.val < bytes.val.length := by omega
    have hcons : octs bytes w.at.val n = bytes.val[w.at.val] :: octs bytes (w.at.val + 1) (n - 1) := by
      have := octs_cons bytes w.at.val (n - 1) hat_lt
      rwa [show n - 1 + 1 = n by omega] at this
    have hc1 := hc
    rw [hcons] at hc1
    obtain ⟨hn, hnf, -⟩ := clean_head hc1
    obtain ⟨rl, hrl, hrlpos⟩ := rl_pos w.rule hnf hn
    obtain ⟨m, hm⟩ : ∃ m, m = min rl.val (e.val - w.at.val) := ⟨_, rfl⟩
    by_cases hmn : m ≤ n
    · have hm1 : 1 ≤ m := by rw [hm]; omega
      have hmrl : m ≤ rl.val := by rw [hm]; exact Nat.min_le_left _ _
      have hdec : octs bytes w.at.val n = octs bytes w.at.val (m - 1) ++
          (octs bytes (w.at.val + (m - 1)) 1 ++ octs bytes (w.at.val + m) (n - m)) := by
        have e1 : n = (m - 1) + (1 + (n - m)) := by omega
        have e2 : w.at.val + (m - 1) + 1 = w.at.val + m := by omega
        conv_lhs => rw [e1]
        rw [octs_add bytes w.at.val (m - 1) (1 + (n - m)),
          octs_add bytes (w.at.val + (m - 1)) 1 (n - m), e2]
      rw [hdec] at hc
      obtain ⟨a2, ha2⟩ := exists_usize (w.at.val + (m - 1)) (by omega)
      obtain ⟨r2, hA, hBC⟩ := (clean_append (octs bytes w.at.val (m - 1)) _ a2 (by
        rw [octs_length bytes w.at.val (m - 1) (by omega)]; exact ha2)).mp hc
      obtain ⟨a3, ha3⟩ := exists_usize (w.at.val + m) (by omega)
      obtain ⟨r3, hB, hC⟩ := (clean_append (octs bytes (w.at.val + (m - 1)) 1)
        (octs bytes (w.at.val + m) (n - m)) a3 (by
          rw [octs_length bytes (w.at.val + (m - 1)) 1 (by omega)]; omega)).mp hBC
      obtain ⟨up, hup⟩ := exists_usize (m - 1) (by omega)
      obtain ⟨sp, hsp, hnsp, hfsp⟩ := inside_state w.rule hnf hn rl hrl up (by omega)
      have hAsp := clean_chain w.rule hnf hn rl hrl (m - 1) w.at (octs bytes w.at.val (m - 1)) up sp
        (octs_length bytes w.at.val (m - 1) (by omega)) hup (by omega) (by omega) hsp
      have hr2 : r2 = sp := clean_det hA hAsp
      subst hr2
      have hBone : octs bytes (w.at.val + (m - 1)) 1 = [bytes.val[w.at.val + (m - 1)]] :=
        octs_one bytes _ (by omega)
      rw [hBone] at hB
      obtain ⟨-, -, r1', a2', hp, -, h1'⟩ := clean_head hB
      have hr1 : r3 = r1' := clean_nil_eq h1'
      have hx : bytes.val[w.at.val + (m - 1)]? = some bytes.val[w.at.val + (m - 1)] :=
        List.getElem?_eq_getElem (by omega)
      obtain ⟨at1, size1, hat1, hsz1, hrun⟩ := walk_run_ok w bytes e rl hrl (by omega) m hm hm1 r2
        (fun i2 hi2 => by
          rw [show i2 = up from UScalar.eq_of_val_eq (by rw [hi2, hup])]; exact hsp)
        _ hx r3
        (fun l hl => by
          rw [show l = a2 from UScalar.eq_of_val_eq (by rw [hl, ha2])]
          rw [hp, hr1])
        (by omega) (by omega) (by omega)
      have hlt : w.at.val < e.val := by omega
      have hloop := loop_run w bytes e { w with size := size1, rule := r3, «at» := at1 } hlt hn hrun
      have hat3 : at1 = a3 := UScalar.eq_of_val_eq (by omega)
      subst hat3
      have hcC : Clean r3 at1 (octs bytes at1.val (n - m)) r' := by
        have hoct : octs bytes at1.val (n - m) = octs bytes (w.at.val + m) (n - m) := by rw [hat1]
        rw [hoct]; exact hC
      obtain ⟨at', size', h1, h2, hl⟩ := ih (n - m) (by omega)
        { w with size := size1, rule := r3, «at» := at1 } bytes e r' hcC
        (by show at1.val + (n - m) ≤ e.val; omega) he hmax
        (by show size1.val + (n - m) ≤ Usize.max; omega)
        (by
          rcases hstop with h | h
          · left; show at1.val + (n - m) = e.val; omega
          · right; exact h)
      have h1' : at'.val = at1.val + (n - m) := h1
      have h2' : size'.val = size1.val + (n - m) := h2
      exact ⟨at', size', by omega, by omega, by rw [hloop]; exact hl⟩
    · exfalso
      have hmn2 : n < m := by omega
      have hnrl : n < rl.val := by rw [hm] at hmn2; omega
      have hnE : w.at.val + n < e.val := by rw [hm] at hmn2; omega
      obtain ⟨un, hun⟩ := exists_usize n (by scalar_tac)
      obtain ⟨sn, hsn, hnn, hfn⟩ := inside_state w.rule hnf hn rl hrl un (by omega)
      have hcn := clean_chain w.rule hnf hn rl hrl n w.at (octs bytes w.at.val n) un sn
        (octs_length bytes w.at.val n (by omega)) hun hnrl (by omega) hsn
      have hrn := clean_det hc hcn
      subst hrn
      rcases hstop with h | h
      · omega
      · rw [hnn] at h; simp at h

theorem octets_clean (w : dns_message.Walk) (bytes : Slice U8) (e : Usize) (n : Nat)
    (r' : dns_message.DataRule)
    (hc : Clean w.rule w.at (octs bytes w.at.val n) r')
    (hle : w.at.val + n ≤ e.val) (he : e.val ≤ bytes.length)
    (hmax : bytes.length + 65600 ≤ Usize.max) (hsz : w.size.val + n ≤ Usize.max)
    (hstop : w.at.val + n = e.val ∨ dns_message.DataRule.at_name r' = ok true) :
    ∃ at' size' : Usize, at'.val = w.at.val + n ∧ size'.val = w.size.val + n ∧
      dns_message.Walk.octets w bytes e =
        ok (.Ok (), { w with rule := r', «at» := at', size := size' }) := by
  obtain ⟨at', size', h1, h2, hl⟩ := loop_clean n w bytes e r' hc hle he hmax hsz hstop
  refine ⟨at', size', h1, h2, ?_⟩
  rw [dns_message.Walk.octets, hl]
  simp only [bind_ok]
  rfl

end DnsEncWalk

namespace DnsEncBack

open DnsEncWalk DnsEncEmit

/-! ## Scalars -/

theorem usz_sub_inv {x y z : Usize} (h : x - y = ok z) : y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have := UScalar.sub_equiv x y
  rw [h] at this
  simp at this
  omega

theorem usz_add_inv {x y z : Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h] at this
  simp at this
  omega

theorem min_min (a b c M : Nat) : min (min (a + b) M + c) M = min (a + b + c) M := by
  omega

/-! ## `Walk::run`: one run of octets -/

theorem run_length_failed (e : dns_message.Error) :
    dns_message.DataRule.run_length (.Failed e) = ok 0#usize := by rw [DnsChars.dataRule_run_length_eq]

theorem run_inv (w : dns_message.Walk) (bytes : Slice U8) (e : Usize) (w1 : dns_message.Walk)
    (hn : dns_message.DataRule.at_name w.rule = ok false) (he : e.val ≤ bytes.length)
    (h : dns_message.Walk.run w bytes e = ok (.Ok (), w1)) :
    ∃ m, 1 ≤ m ∧ w.at.val + m ≤ e.val ∧ Clean w.rule w.at (octs bytes w.at.val m) w1.rule ∧
      w1.at.val = w.at.val + m ∧ w1.size.val = min (w.size.val + m) Usize.max ∧
      w1.names = w.names ∧ w1.count = w.count := by
  have hle : e.val ≤ bytes.val.length := he
  unfold dns_message.Walk.run at h
  obtain ⟨rl, hrl, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨hae, hi1v⟩ := usz_sub_inv hi1
  obtain ⟨run, hrun, h⟩ := DnsNameRun.bind_ok_inv h
  simp only [lift, ok.injEq] at hrun
  subst hrun
  split at h
  · simp at h
  rename_i hr0
  obtain ⟨i2, hi2, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨dr, hdr, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨last, hlast, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨o, ho, h⟩ := DnsNameRun.bind_ok_inv h
  have hmv : (core.cmp.impls.OrdUsize.min rl i1).val = min rl.val i1.val :=
    DnsRData.ord_usize_min_val rl i1
  have hm0 : (core.cmp.impls.OrdUsize.min rl i1).val ≠ 0 := fun hh => hr0 (UScalar.eq_of_val_eq hh)
  have hi2v := usz_sub_inv hi2
  have hlastv := usz_add_inv hlast
  have h1v : (1#usize : Usize).val = 1 := rfl
  set m := (core.cmp.impls.OrdUsize.min rl i1).val with hm
  have hlt : last.val < bytes.val.length := by omega
  have hm1 : 1 ≤ m := by omega
  have hme : w.at.val + m ≤ e.val := by have := Nat.min_le_right rl.val i1.val; omega
  have hlastm : last.val = w.at.val + (m - 1) := by omega
  rw [DnsData.get_at bytes last hlt] at ho
  simp only [ok.injEq] at ho
  subst ho
  obtain ⟨⟨r, dr1⟩, hp, h⟩ := DnsNameRun.bind_ok_inv h
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u =>
    obtain ⟨cf, hcf, h⟩ := DnsNameRun.bind_ok_inv h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    dsimp only at h
    obtain ⟨i3, hi3, h⟩ := DnsNameRun.bind_ok_inv h
    simp only [lift, ok.injEq] at hi3
    subst hi3
    obtain ⟨i4, hi4, h⟩ := DnsNameRun.bind_ok_inv h
    have hi4v := usz_add_inv hi4
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hnf : ∀ e, w.rule ≠ .Failed e := by
      intro e he'
      rw [he', run_length_failed, ok.injEq] at hrl
      subst hrl
      apply hm0
      rw [hmv]; simp
    have hrlm : m ≤ rl.val := by rw [hmv]; exact Nat.min_le_left _ _
    have hi2lt : i2.val < rl.val := by omega
    obtain ⟨sk, hsk, hnk, hfk⟩ := inside_state w.rule hnf hn rl hrl i2 hi2lt
    rw [hsk, ok.injEq] at hdr
    subst hdr
    have hc1 := clean_chain w.rule hnf hn rl hrl i2.val w.at (octs bytes w.at.val i2.val) i2 sk
      (octs_length bytes w.at.val i2.val (by omega)) rfl hi2lt (by scalar_tac) hsk
    have hc2 := clean_one sk last (bytes.val[last.val]'hlt) dr1 hfk hnk hp (by scalar_tac)
    have hc := (clean_append (octs bytes w.at.val i2.val) [bytes.val[last.val]'hlt] last
      (by rw [octs_length bytes w.at.val i2.val (by omega)]; omega)).mpr ⟨sk, hc1, hc2⟩
    have hai : w.at.val + i2.val = last.val := by omega
    have hoct : octs bytes w.at.val m = octs bytes w.at.val i2.val ++ [bytes.val[last.val]'hlt] := by
      rw [show m = i2.val + 1 by omega, octs_add bytes w.at.val i2.val 1, octs_one bytes _ (by omega)]
      simp only [hai]
    have hi4m : i4.val = w.at.val + m := by
      rw [hi4v, h1v]; omega
    refine ⟨m, hm1, hme, by rw [hoct]; exact hc, hi4m, ?_, rfl, rfl⟩
    rw [sat_val]

/-! ## `Walk::octets`: runs up to a name field or the end -/

theorem octets_loop_inv (bytes : Slice U8) (e : Usize) (he : e.val ≤ bytes.length) :
    ∀ (w : dns_message.Walk) (fl : Option dns_message.Error),
      Ok (dns_message.Walk.octets_loop w bytes e fl) (fun r =>
        (fl ≠ none → r.2.2.2.2.2 = fl) ∧
        (fl = none → r.2.2.2.2.2 = none → w.at.val ≤ e.val →
          r.1 = w.names ∧ r.2.1 = w.count ∧ w.at.val ≤ r.2.2.2.2.1.val ∧
          r.2.2.2.2.1.val ≤ e.val ∧
          r.2.2.1.val = min (w.size.val + (r.2.2.2.2.1.val - w.at.val)) Usize.max ∧
          Clean w.rule w.at (octs bytes w.at.val (r.2.2.2.2.1.val - w.at.val)) r.2.2.2.1 ∧
          (r.2.2.2.2.1.val = e.val ∨ dns_message.DataRule.at_name r.2.2.2.1 = ok true))) := by
  apply dns_message.Walk.octets_loop.fixpoint_induct bytes e
    (motive := fun f => ∀ w fl, Ok (f w fl) (fun r =>
        (fl ≠ none → r.2.2.2.2.2 = fl) ∧
        (fl = none → r.2.2.2.2.2 = none → w.at.val ≤ e.val →
          r.1 = w.names ∧ r.2.1 = w.count ∧ w.at.val ≤ r.2.2.2.2.1.val ∧
          r.2.2.2.2.1.val ≤ e.val ∧
          r.2.2.1.val = min (w.size.val + (r.2.2.2.2.1.val - w.at.val)) Usize.max ∧
          Clean w.rule w.at (octs bytes w.at.val (r.2.2.2.2.1.val - w.at.val)) r.2.2.2.1 ∧
          (r.2.2.2.2.1.val = e.val ∨ dns_message.DataRule.at_name r.2.2.2.1 = ok true))))
  · exact Ok.admissible2 _
  · intro f ih w fl r h
    have hzero : ∀ (r' : Usize × U8 × Usize × dns_message.DataRule × Usize × Option dns_message.Error),
        r' = (w.names, w.count, w.size, w.rule, w.at, fl) →
        ((w.at.val = e.val ∨ dns_message.DataRule.at_name w.rule = ok true) → w.at.val ≤ e.val →
          (fl ≠ none → r'.2.2.2.2.2 = fl) ∧
          (fl = none → r'.2.2.2.2.2 = none → w.at.val ≤ e.val →
            r'.1 = w.names ∧ r'.2.1 = w.count ∧ w.at.val ≤ r'.2.2.2.2.1.val ∧
            r'.2.2.2.2.1.val ≤ e.val ∧
            r'.2.2.1.val = min (w.size.val + (r'.2.2.2.2.1.val - w.at.val)) Usize.max ∧
            Clean w.rule w.at (octs bytes w.at.val (r'.2.2.2.2.1.val - w.at.val)) r'.2.2.2.1 ∧
            (r'.2.2.2.2.1.val = e.val ∨ dns_message.DataRule.at_name r'.2.2.2.1 = ok true))) := by
      intro r' hr' hstop hle
      subst hr'
      refine ⟨fun _ => rfl, fun _ _ _ => ⟨rfl, rfl, le_refl _, hle, ?_, ?_, hstop⟩⟩
      · simp only [Nat.sub_self, Nat.add_zero]
        exact (Nat.min_eq_left (by scalar_tac)).symm
      · simp only [Nat.sub_self, octs_nil]; exact Clean.nil _ _
    dsimp only at h
    split at h
    · rename_i hlt
      have hltv : w.at.val < e.val := (UScalar.lt_equiv w.at e).mp hlt
      obtain ⟨b, hb, h⟩ := DnsNameRun.bind_ok_inv h
      split at h
      · rename_i hbt
        rw [ok.injEq] at h
        subst hbt
        refine ⟨fun hh => by rw [← h], fun h1 h2 h3 => ?_⟩
        exact ((hzero r h.symm (Or.inr hb) (by omega)).2 h1 h2 h3)
      · rename_i hbf
        have hbfalse : b = false := by simpa using hbf
        subst hbfalse
        split at h
        · rename_i hnone
          have hfl : fl = none := by simpa [core.option.Option.is_none] using hnone
          subst hfl
          obtain ⟨⟨rr, w1⟩, hrun, h⟩ := DnsNameRun.bind_ok_inv h
          cases rr with
          | Ok u =>
            obtain ⟨-, hpost⟩ := ih w1 none r h
            refine ⟨fun hh => absurd rfl hh, fun _ hr3 _ => ?_⟩
            obtain ⟨m, hm1, hme, hc, hat1, hsz1, hnm1, hcnt1⟩ := run_inv w bytes e w1 hb he hrun
            obtain ⟨hn2, hc2, hle2, hlee, hsz2, hcl2, hstop2⟩ := hpost rfl hr3 (by omega)
            refine ⟨hn2.trans hnm1, hc2.trans hcnt1, by omega, hlee, ?_, ?_, hstop2⟩
            · rw [hsz2, hsz1]
              rw [show r.2.2.2.2.1.val - w.at.val = m + (r.2.2.2.2.1.val - w1.at.val) by omega,
                ← Nat.add_assoc, ← min_min]
            · have := (clean_append (octs bytes w.at.val m)
                (octs bytes w1.at.val (r.2.2.2.2.1.val - w1.at.val)) w1.at (by
                  rw [octs_length bytes w.at.val m (by have : e.val ≤ bytes.val.length := he; omega)]
                  omega)).mpr ⟨w1.rule, hc, hcl2⟩
              rw [hat1, ← octs_add] at this
              rw [show r.2.2.2.2.1.val - w.at.val = m + (r.2.2.2.2.1.val - (w.at.val + m)) by omega]
              exact this
          | Err err =>
            obtain ⟨hpost, -⟩ := ih w1 (some err) r h
            have := hpost (by simp)
            exact ⟨fun hh => absurd rfl hh, fun _ hr3 _ => by rw [this] at hr3; simp at hr3⟩
        · rw [ok.injEq] at h
          rename_i hsome
          refine ⟨fun hh => by rw [← h], fun h1 _ _ => ?_⟩
          subst h1
          simp [core.option.Option.is_none] at hsome
    · rename_i hge
      rw [ok.injEq] at h
      have hgev : e.val ≤ w.at.val := by
        rw [UScalar.lt_equiv] at hge; omega
      refine ⟨fun hh => by rw [← h], fun h1 h2 h3 => ?_⟩
      exact (hzero r h.symm (Or.inl (by omega)) h3).2 h1 h2 h3

theorem octets_inv (w w' : dns_message.Walk) (bytes : Slice U8) (e : Usize) (he : e.val ≤ bytes.length)
    (hle : w.at.val ≤ e.val) (h : dns_message.Walk.octets w bytes e = ok (.Ok (), w')) :
    w'.names = w.names ∧ w'.count = w.count ∧ w.at.val ≤ w'.at.val ∧ w'.at.val ≤ e.val ∧
      w'.size.val = min (w.size.val + (w'.at.val - w.at.val)) Usize.max ∧
      Clean w.rule w.at (octs bytes w.at.val (w'.at.val - w.at.val)) w'.rule ∧
      (w'.at.val = e.val ∨ dns_message.DataRule.at_name w'.rule = ok true) := by
  unfold dns_message.Walk.octets at h
  obtain ⟨⟨i, i1, i2, dr, i3, fl⟩, hl, h⟩ := DnsNameRun.bind_ok_inv h
  cases fl with
  | some err =>
    have h' : (ok (core.result.Result.Err err, (⟨i, i1, i2, dr, i3⟩ : dns_message.Walk)) :
      Result _) = ok (.Ok (), w') := h
    simp at h'
  | none =>
    have h' : (ok (core.result.Result.Ok (), (⟨i, i1, i2, dr, i3⟩ : dns_message.Walk)) :
      Result _) = ok (.Ok (), w') := h
    simp only [ok.injEq, Prod.mk.injEq] at h'
    obtain ⟨-, rfl⟩ := h'
    obtain ⟨-, hpost⟩ := octets_loop_inv bytes e he w none _ hl
    exact hpost rfl rfl hle

theorem octets_stuck (w w' : dns_message.Walk) (bytes : Slice U8) (e : Usize)
    (hgt : ¬ w.at.val ≤ e.val) (h : dns_message.Walk.octets w bytes e = ok (.Ok (), w')) :
    w' = w := by
  unfold dns_message.Walk.octets at h
  rw [dns_message.Walk.octets_loop] at h
  have hn : ¬ w.at < e := by rw [UScalar.lt_equiv]; omega
  simp only [hn, ↓reduceIte] at h
  obtain ⟨t, ht, h⟩ := DnsNameRun.bind_ok_inv h
  simp only [ok.injEq] at ht
  subst ht
  have h' : (ok (core.result.Result.Ok (), (⟨w.names, w.count, w.size, w.rule, w.at⟩ :
      dns_message.Walk)) : Result _) = ok (.Ok (), w') := h
  simp only [ok.injEq, Prod.mk.injEq] at h'
  rw [← h'.2]

end DnsEncBack
