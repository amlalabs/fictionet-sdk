import DnsEncRData

/-! # The encoder's pass over RDATA, read backwards: what a path says of the octets

`DnsEncRData.walkPath_all` goes from RDATA the RFC spec reads to the path
the encoder's pass takes over it. This module and `DnsEncBackFormats` go
the other way: a `WalkPath` under the rule `DataRule::new` gives for a
TYPE and CLASS says what the octets are.

Here, the shape of a path under a `Names` rule: the fixed octets, the name
fields, each written in full (the spec reads it with no table), one after
another, and the tail, which `TailRule::byte` takes octet by octet
(`DnsTail.tstep`) and `TailRule::finish` accepts. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncBack

open DnsEncWalk

/-- The tail octets `xs`, taken by `TailRule::byte` one at a time from `t`,
none refused, end at `t'`. -/
def TailFold (t : dns_message.TailRule) (xs : List U8) (t' : dns_message.TailRule) : Prop :=
  List.foldlM DnsTail.tstep (.Ok t) xs = ok (.Ok t')

/-- Name fields one after another from `p`, each written in full (the spec
reads it with no table) inside `[p, e)`, the last ending at `q`. -/
inductive NamesAt (bytes : Slice U8) (e : Nat) : Nat → Nat → List Dns.Name → Prop
  | nil (p : Nat) : NamesAt bytes e p p []
  | cons (p p1 q : Nat) (n : Dns.Name) (t : Dns.Table) (ns : List Dns.Name)
      (hd : Dns.decodeName (spec bytes) [] e p = .ok (n, p1, t))
      (h : NamesAt bytes e p1 q ns) : NamesAt bytes e p q (n :: ns)

theorem tailFold_nil (t : dns_message.TailRule) : TailFold t [] t := rfl

theorem names_at_name (sk lf : U8) (tl : dns_message.TailRule) (sc : dns_message.NameScan) :
    dns_message.DataRule.at_name (.Names sk lf tl sc) = ok (sk == 0#u8 && lf != 0#u8) :=
  DnsRData.at_name_names sk lf tl sc

/-- `plain_byte` on a `Names` rule with fixed octets left. -/
theorem names_plain_skip (sk lf : U8) (tl : dns_message.TailRule) (sc : dns_message.NameScan)
    (b : U8) (a : Usize) (hsk : sk ≠ 0#u8) :
    dns_message.DataRule.plain_byte (.Names sk lf tl sc) b a =
      ok (.Ok (), .Names (core.num.U8.saturating_sub sk 1#u8) lf tl sc) := by
  simp [dns_message.DataRule.plain_byte, hsk, lift]

/-- `plain_byte` on a `Names` rule in its tail. -/
theorem names_plain_tail (tl : dns_message.TailRule) (sc : dns_message.NameScan)
    (b : U8) (a : Usize) (r : dns_message.DataRule)
    (h : dns_message.DataRule.plain_byte (.Names 0#u8 0#u8 tl sc) b a = ok (.Ok (), r)) :
    ∃ tl', DnsTail.tstep (.Ok tl) b = ok (.Ok tl') ∧ r = .Names 0#u8 0#u8 tl' sc := by
  simp only [dns_message.DataRule.plain_byte, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte] at h
  obtain ⟨⟨r1, tl1⟩, hb, h⟩ := DnsNameRun.bind_ok_inv h
  cases r1 with
  | Ok u =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at h
    exact ⟨tl1, by simp [DnsTail.tstep, hb], h.symm⟩
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

/-- A clean run in the tail of a `Names` rule is a tail fold. -/
theorem clean_tail : ∀ (xs : List U8) (tl : dns_message.TailRule) (sc : dns_message.NameScan)
    (a : Usize) (r : dns_message.DataRule),
    Clean (.Names 0#u8 0#u8 tl sc) a xs r → ∃ tl', TailFold tl xs tl' ∧ r = .Names 0#u8 0#u8 tl' sc
  | [], tl, sc, a, r, h => ⟨tl, rfl, DnsEncWalk.clean_nil_eq h⟩
  | b :: xs, tl, sc, a, r, h => by
    obtain ⟨-, -, r1, a1, hp, -, h1⟩ := DnsEncWalk.clean_head h
    obtain ⟨tl1, ht1, rfl⟩ := names_plain_tail tl sc b a r1 hp
    obtain ⟨tl', hf, hr⟩ := clean_tail xs tl1 sc a1 r h1
    refine ⟨tl', ?_, hr⟩
    unfold TailFold at hf ⊢
    simp only [List.foldlM_cons, ht1, bind_tc_ok]
    exact hf

theorem u8_sat_one_val (x : U8) : (core.num.U8.saturating_sub x 1#u8).val = x.val - 1 := by
  rw [DnsEncWalk.u8_sat_val]; rfl

/-- A clean run from a `Names` rule: inside its fixed octets, or past them
into the tail of a rule with no name fields. -/
theorem clean_names : ∀ (xs : List U8) (sk lf : U8) (tl : dns_message.TailRule)
    (sc : dns_message.NameScan) (a : Usize) (r : dns_message.DataRule),
    Clean (.Names sk lf tl sc) a xs r →
    (xs.length ≤ sk.val ∧ ∃ sk' : U8, sk'.val = sk.val - xs.length ∧ r = .Names sk' lf tl sc) ∨
    (sk.val < xs.length ∧ lf = 0#u8 ∧ ∃ tl', TailFold tl (xs.drop sk.val) tl' ∧
      r = .Names 0#u8 0#u8 tl' sc)
  | [], sk, lf, tl, sc, a, r, h => by
    left
    exact ⟨by simp, sk, by simp, DnsEncWalk.clean_nil_eq h⟩
  | b :: xs, sk, lf, tl, sc, a, r, h => by
    obtain ⟨hn, -, r1, a1, hp, -, h1⟩ := DnsEncWalk.clean_head h
    by_cases hsk : sk = 0#u8
    · subst hsk
      rw [names_at_name] at hn
      have hlf : lf = 0#u8 := by
        by_contra hc
        simp [hc] at hn
      subst hlf
      right
      obtain ⟨tl1, ht1, rfl⟩ := names_plain_tail tl sc b a r1 hp
      obtain ⟨tl', hf, hr⟩ := clean_tail xs tl1 sc a1 r h1
      refine ⟨by simp, rfl, tl', ?_, hr⟩
      show TailFold tl (b :: xs) tl'
      unfold TailFold at hf ⊢
      simp only [List.foldlM_cons, ht1, bind_tc_ok]
      exact hf
    · rw [names_plain_skip sk lf tl sc b a hsk, ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨-, rfl⟩ := hp
      have hv : (core.num.U8.saturating_sub sk 1#u8).val = sk.val - 1 := u8_sat_one_val sk
      have hpos : 0 < sk.val := by
        rcases Nat.eq_zero_or_pos sk.val with h0 | h0
        · exact absurd (UScalar.eq_of_val_eq (by simp [h0])) hsk
        · exact h0
      rcases clean_names xs _ lf tl sc a1 r h1 with ⟨hl, sk', hsk', hr⟩ | ⟨hl, hlf, tl', hf, hr⟩
      · left
        refine ⟨by simp; omega, sk', by simp; omega, hr⟩
      · right
        refine ⟨by simp; omega, hlf, tl', ?_, hr⟩
        rw [hv] at hf
        have : (b :: xs).drop sk.val = xs.drop (sk.val - 1) := by
          rw [show sk.val = (sk.val - 1) + 1 by omega, List.drop_succ_cons]; rfl
        rw [this]; exact hf

/-- `name_taken` on a `Names` rule. -/
theorem names_name_taken (sk lf : U8) (tl : dns_message.TailRule) (sc : dns_message.NameScan)
    (q : Usize) (r : dns_message.DataRule)
    (h : dns_message.DataRule.name_taken (.Names sk lf tl sc) q = ok r) :
    ∃ sc', r = .Names sk (core.num.U8.saturating_sub lf 1#u8) tl sc' := by
  simp only [dns_message.DataRule.name_taken, lift, bind_ok] at h
  obtain ⟨sc', hsc, h⟩ := DnsNameRun.bind_ok_inv h
  rw [ok.injEq] at h
  exact ⟨sc', h.symm⟩

/-- The name fields of a path under a `Names` rule at its name fields. -/
theorem namesPath_names : ∀ (k : Nat) (bytes : Slice U8) (e : Nat) (lf : U8)
    (tl : dns_message.TailRule) (sc : dns_message.NameScan) (p q : Nat) (r : dns_message.DataRule),
    NamesPath bytes e k (.Names 0#u8 lf tl sc) p q r →
    k ≤ lf.val ∧ ∃ (ns : List Dns.Name) (lf' : U8) (sc' : dns_message.NameScan),
      ns.length = k ∧ NamesAt bytes e p q ns ∧ lf'.val = lf.val - k ∧ r = .Names 0#u8 lf' tl sc'
  | 0, bytes, e, lf, tl, sc, p, q, r, h => by
    cases h
    exact ⟨by simp, [], lf, sc, rfl, NamesAt.nil p, by simp, rfl⟩
  | k + 1, bytes, e, lf, tl, sc, p, q, r, h => by
    cases h with
    | cons _ _ r1 _ _ p1 _ n t hat hd hu htk h =>
      rw [names_at_name] at hat
      have hlf : lf ≠ 0#u8 := by
        intro hc; simp [hc] at hat
      have hlfv : 0 < lf.val := by
        rcases Nat.eq_zero_or_pos lf.val with h0 | h0
        · exact absurd (UScalar.eq_of_val_eq (by simp [h0])) hlf
        · exact h0
      obtain ⟨sc1, rfl⟩ := names_name_taken 0#u8 lf tl sc _ r1 htk
      obtain ⟨hk, ns, lf', sc', hl, hns, hlf', hr⟩ := namesPath_names k bytes e _ tl sc1 p1 q r h
      rw [u8_sat_one_val] at hk hlf'
      exact ⟨by omega, n :: ns, lf', sc', by simp [hl], NamesAt.cons p p1 q n t ns hd hns,
        by omega, hr⟩

theorem names_finish (sk lf : U8) (tl : dns_message.TailRule) (sc : dns_message.NameScan)
    (h : dns_message.DataRule.finish (.Names sk lf tl sc) = ok (.Ok ())) :
    sk = 0#u8 ∧ lf = 0#u8 ∧ dns_message.TailRule.finish tl = ok (.Ok ()) := by
  simp only [dns_message.DataRule.finish] at h
  by_cases hs : sk = 0#u8
  · by_cases hl : lf = 0#u8
    · subst hs hl; simp at h; exact ⟨rfl, rfl, h⟩
    · simp [hs, hl] at h
  · simp [hs] at h

theorem octs_len_le (bytes : Slice U8) (a n : Nat) (h : a + n ≤ bytes.val.length) :
    (octs bytes a n).length = n := DnsEncWalk.octs_length bytes a n h

/-- **A path under a `Names` rule** with at most two name fields: the fixed
octets fit, the name fields follow them, each written in full, and the
tail octets after them are a tail fold the tail's `finish` accepts. -/
theorem names_walk (bytes : Slice U8) (s e : Nat) (sk lf : U8) (tl : dns_message.TailRule)
    (sc : dns_message.NameScan) (hlf : lf.val ≤ 2) (he : e ≤ bytes.length)
    (hw : WalkPath bytes s e (.Names sk lf tl sc)) :
    s + sk.val ≤ e ∧ ∃ (q : Nat) (ns : List Dns.Name), ns.length = lf.val ∧
      NamesAt bytes e (s + sk.val) q ns ∧ q ≤ e ∧
      ∃ tl', TailFold tl (octs bytes q (e - q)) tl' ∧
        dns_message.TailRule.finish tl' = ok (.Ok ()) := by
  obtain ⟨p, q, k, r1, r2, r3, hk, hsp, hqe, hc1, hpe, hnp, hk2, hc2, hfin⟩ := hw
  have hle : e ≤ bytes.val.length := he
  have hpq : p ≤ q := by
    clear hc1 hc2 hfin hk2 hpe
    induction hnp with
    | nil => exact le_refl _
    | cons k r r1 r' p p1 q n t hat hd hu htk h ih =>
      have := DnsEncFlatRData.decodeName_le hd
      omega
  have hpe' : p ≤ e := le_trans hpq hqe
  have hlen1 : (octs bytes s (p - s)).length = p - s := octs_len_le bytes s (p - s) (by omega)
  rcases clean_names _ sk lf tl sc _ r1 hc1 with ⟨hl, sk', hsk', hr1⟩ | ⟨hl, hlf0, tl', hf, hr1⟩
  · subst hr1
    rw [hlen1] at hl hsk'
    by_cases hlf0 : lf = 0#u8
    · subst hlf0
      -- no name fields: the path takes none, the tail follows the fixed octets
      have hk0 : k = 0 := by
        cases hnp with
        | nil => rfl
        | cons _ _ _ _ _ _ _ _ _ hat =>
          rw [names_at_name] at hat; simp at hat
      subst hk0
      cases hnp
      rcases clean_names _ sk' 0#u8 tl sc _ r3 hc2 with ⟨hl2, sk'', hsk'', hr3⟩ |
          ⟨hl2, -, tl', hf, hr3⟩
      · subst hr3
        obtain ⟨hz, -, -⟩ := names_finish _ _ _ _ hfin
        subst hz
        have hlen2 : (octs bytes p (e - p)).length = e - p := octs_len_le bytes p (e - p) (by omega)
        rw [hlen2] at hl2 hsk''
        have hskv : sk.val = e - s := by simp at hsk''; omega
        refine ⟨by omega, e, [], rfl, ?_, le_refl _, tl, ?_, ?_⟩
        · rw [show s + sk.val = e by omega]; exact NamesAt.nil e
        · rw [Nat.sub_self, octs_nil]; exact tailFold_nil tl
        · exact (names_finish _ _ _ _ hfin).2.2
      · subst hr3
        have hlen2 : (octs bytes p (e - p)).length = e - p := octs_len_le bytes p (e - p) (by omega)
        rw [hlen2] at hl2
        have hpos : p = s + (sk.val - sk'.val) := by omega
        refine ⟨by omega, s + sk.val, [], rfl, NamesAt.nil _, by omega, tl', ?_,
          (names_finish _ _ _ _ hfin).2.2⟩
        have : (octs bytes p (e - p)).drop sk'.val = octs bytes (s + sk.val) (e - (s + sk.val)) := by
          simp only [octs, List.drop_take, List.drop_drop]
          rw [show p + sk'.val = s + sk.val by omega, show e - p - sk'.val = e - (s + sk.val) by omega]
        rw [← this]; exact hf
    · -- name fields: the fixed octets end at the first one
      have hk1 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0
          cases hnp
          rcases clean_names _ sk' lf tl sc _ r3 hc2 with ⟨-, sk'', -, hr3⟩ | ⟨-, hl0, -⟩
          · subst hr3
            exact absurd (names_finish _ _ _ _ hfin).2.1 hlf0
          · exact absurd hl0 hlf0
        · exact h0
      have hat1 : dns_message.DataRule.at_name (.Names sk' lf tl sc) = ok true := by
        cases hnp with
        | nil => omega
        | cons _ _ _ _ _ _ _ _ _ hat => exact hat
      rw [names_at_name] at hat1
      have hsk0 : sk' = 0#u8 := by
        by_contra hc; simp [hc] at hat1
      subst hsk0
      have hp : p = s + sk.val := by simp at hsk'; omega
      subst hp
      obtain ⟨hkl, ns, lf', sc', hnl, hns, hlf', hr2⟩ := namesPath_names k bytes e lf tl sc _ q r2 hnp
      subst hr2
      have hlf'0 : lf' = 0#u8 := by
        by_cases hk2' : k < 2
        · have := hk2 hk2'
          rw [names_at_name] at this
          by_contra hc; simp [hc] at this
        · exact UScalar.eq_of_val_eq (by simp; omega)
      subst hlf'0
      have hkv : k = lf.val := by simp at hlf'; omega
      obtain ⟨tl', hf, hr3⟩ := clean_tail _ tl sc' _ r3 hc2
      subst hr3
      exact ⟨by omega, q, ns, by omega, hns, hqe, tl', hf, (names_finish _ _ _ _ hfin).2.2⟩
  · -- no name fields, the tail began inside the first run
    subst hlf0 hr1
    rw [hlen1] at hl
    have hk0 : k = 0 := by
      cases hnp with
      | nil => rfl
      | cons _ _ _ _ _ _ _ _ _ hat =>
        rw [names_at_name] at hat; simp at hat
    subst hk0
    cases hnp
    obtain ⟨tl'', hf2, hr3⟩ := clean_tail _ tl' sc _ r3 hc2
    subst hr3
    refine ⟨by omega, s + sk.val, [], rfl, NamesAt.nil _, by omega, tl'', ?_,
      (names_finish _ _ _ _ hfin).2.2⟩
    have hsplit : octs bytes (s + sk.val) (e - (s + sk.val)) =
        (octs bytes s (p - s)).drop sk.val ++ octs bytes p (e - p) := by
      unfold octs
      rw [show e - (s + sk.val) = (p - s - sk.val) + (e - p) by omega, List.take_add,
        List.drop_take]
      simp only [List.drop_drop]
      rw [show s + sk.val + (p - s - sk.val) = p by omega]
    rw [hsplit]
    unfold TailFold at hf hf2 ⊢
    simp only [List.foldlM_append, hf, bind_tc_ok]
    exact hf2

end DnsEncBack
