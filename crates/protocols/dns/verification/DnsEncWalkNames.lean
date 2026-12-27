import DnsEncWalkDefs
import DnsRData
import Dns.Facts.Work

set_option linter.unusedSimpArgs false

/-! # The encoder's pass over RDATA written in full: Names

For the formats of fixed octets and name fields with nothing after them, or a fixed count of octets (RFC 1035 3.3: NS, MD, MF, CNAME, MB, MG, MR, PTR, SOA, MINFO, MX; RFC 1183 RP, AFSDB, RT; RFC 2163 PX; RFC 2782 SRV; RFC 2230 KX; RFC 6672 DNAME): RDATA the RFC spec reads (`Dns.decodeRData`, sender profile,
no table) whose octets are that RDATA written in full (`Dns.flatRData`)
takes a `WalkPath` under the rule `DataRule::new` gives for its TYPE and
CLASS. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncWalk

/-- A `Usize` with value `n`, as `WalkPath` writes its offsets. -/
abbrev uz (n : Nat) : Usize := ⟨BitVec.ofNat _ n⟩

theorem uz_val (n : Nat) (h : n ≤ Usize.max) : (uz n).val = n :=
  DnsRData.mkUsize_val n h

theorem octs_length_names (bytes : Slice U8) (a n : Nat) (h : a + n ≤ bytes.val.length) :
    (octs bytes a n).length = n := by
  unfold octs
  simp only [List.length_take, List.length_drop]
  omega

theorem at_name_names_one (tl : dns_message.TailRule) (sc : dns_message.NameScan) :
    dns_message.DataRule.at_name (.Names 0#u8 1#u8 tl sc) = ok true := by
  rw [DnsChars.dataRule_at_name_eq]; rfl

theorem at_name_names_zero (tl : dns_message.TailRule) (sc : dns_message.NameScan) :
    dns_message.DataRule.at_name (.Names 0#u8 0#u8 tl sc) = ok false := by
  rw [DnsChars.dataRule_at_name_eq]; rfl

theorem at_name_names_two (tl : dns_message.TailRule) (sc : dns_message.NameScan) :
    dns_message.DataRule.at_name (.Names 0#u8 2#u8 tl sc) = ok true := by
  rw [DnsChars.dataRule_at_name_eq]; rfl

theorem at_name_names_ne (sk lf : U8) (tl : dns_message.TailRule) (sc : dns_message.NameScan)
    (hne : sk ≠ 0#u8) : dns_message.DataRule.at_name (.Names sk lf tl sc) = ok false := by
  rw [DnsChars.dataRule_at_name_eq]
  simp [hne]

/-- The skip octets of a `Names` rule: `plain_byte` takes each one. -/
theorem clean_skip_names : ∀ (n : Nat) (sk lf : U8) (tl : dns_message.TailRule)
    (sc : dns_message.NameScan) (a : Nat) (xs : List U8),
    sk.val = n → xs.length = n → a + n ≤ Usize.max →
    Clean (.Names sk lf tl sc) (uz a) xs (.Names 0#u8 lf tl sc)
  | 0, sk, lf, tl, sc, a, xs, hsk, hxs, _ => by
    have h0 : sk = 0#u8 := UScalar.eq_of_val_eq (by simp [hsk])
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hxs
    subst h0
    subst hx
    exact Clean.nil _ _
  | n + 1, sk, lf, tl, sc, a, xs, hsk, hxs, hmax => by
    cases xs with
    | nil => simp at hxs
    | cons x xs' =>
      have hxs' : xs'.length = n := by simp at hxs; omega
      have hne : sk ≠ 0#u8 := by
        intro h
        rw [h] at hsk
        simp at hsk
      have hsub : (core.num.U8.saturating_sub sk 1#u8).val = n := by
        rw [DnsName.u8_sat_sub_val]
        simp [hsk]
      refine Clean.cons _ (uz a) (uz (a + 1)) x xs'
        (.Names (core.num.U8.saturating_sub sk 1#u8) lf tl sc) (.Names 0#u8 lf tl sc)
        (fun e h => by cases h) ?_ ?_ ?_ ?_
      · exact at_name_names_ne sk lf tl sc hne
      · simp [DnsChars.dataRule_plain_byte_eq, hne]
      · rw [uz_val (a + 1) (by omega), uz_val a (by omega)]
      · exact clean_skip_names n _ lf tl sc (a + 1) xs' hsub hxs' (by omega)

/-- The fixed tail of a `Names` rule with no names left: `TailRule::byte`. -/
theorem clean_tail_names : ∀ (n : Nat) (t : U8) (sc : dns_message.NameScan) (a : Nat)
    (xs : List U8), t.val = n → xs.length = n → a + n ≤ Usize.max →
    Clean (.Names 0#u8 0#u8 (.Fixed t) sc) (uz a) xs (.Names 0#u8 0#u8 (.Fixed 0#u8) sc)
  | 0, t, sc, a, xs, ht, hxs, _ => by
    have h0 : t = 0#u8 := UScalar.eq_of_val_eq (by simp [ht])
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hxs
    subst h0
    subst hx
    exact Clean.nil _ _
  | n + 1, t, sc, a, xs, ht, hxs, hmax => by
    cases xs with
    | nil => simp at hxs
    | cons x xs' =>
      have hxs' : xs'.length = n := by simp at hxs; omega
      have hne : t ≠ 0#u8 := by
        intro h
        rw [h] at ht
        simp at ht
      obtain ⟨t1, ht1, ht1v⟩ :=
        Library.ok_of_spec (U8.sub_spec (x := t) (y := 1#u8) (by simp; omega))
      have hv1 : t1.val = n := by
        have h1 := ht1v.1
        simp at h1
        omega
      refine Clean.cons _ (uz a) (uz (a + 1)) x xs'
        (.Names 0#u8 0#u8 (.Fixed t1) sc) (.Names 0#u8 0#u8 (.Fixed 0#u8) sc)
        (fun e h => by cases h) ?_ ?_ ?_ ?_
      · exact at_name_names_zero _ _
      · simp [DnsChars.dataRule_plain_byte_eq, DnsTail.tailRule_byte_eq, hne, ht1,
          Library.result_branch_ok]
      · rw [uz_val (a + 1) (by omega), uz_val a (by omega)]
      · exact clean_tail_names n t1 sc (a + 1) xs' hv1 hxs' (by omega)

/-- `name_taken` at the end of a single name. -/
theorem name_taken_one_names (tl : dns_message.TailRule) (sc : dns_message.NameScan) (q : Nat) :
    ∃ sc2, dns_message.DataRule.name_taken (.Names 0#u8 1#u8 tl sc) (uz q) =
      ok (.Names 0#u8 0#u8 tl sc2) := by
  obtain ⟨sc2, hsc⟩ : ∃ s, dns_message.NameScan.new (uz q) sc.compressed = ok s := ⟨_, DnsName.nameScan_new_eq _ _⟩
  refine ⟨sc2, ?_⟩
  have h10 : core.num.U8.saturating_sub 1#u8 1#u8 = 0#u8 := by decide
  simp [DnsChars.dataRule_name_taken_eq, hsc, h10]

/-- `name_taken` at the end of the first of two names. -/
theorem name_taken_two (tl : dns_message.TailRule) (sc : dns_message.NameScan) (q : Nat) :
    ∃ sc1, dns_message.DataRule.name_taken (.Names 0#u8 2#u8 tl sc) (uz q) =
      ok (.Names 0#u8 1#u8 tl sc1) := by
  obtain ⟨sc1, hsc⟩ : ∃ s, dns_message.NameScan.new (uz q) sc.compressed = ok s := ⟨_, DnsName.nameScan_new_eq _ _⟩
  refine ⟨sc1, ?_⟩
  have h21 : core.num.U8.saturating_sub 2#u8 1#u8 = 1#u8 := by decide
  simp [DnsChars.dataRule_name_taken_eq, hsc, h21]

theorem namesPath_one (bytes : Slice U8) (e p q : Nat) (tl : dns_message.TailRule)
    (sc sc2 : dns_message.NameScan) (n : Dns.Name) (t' : Dns.Table)
    (hd : Dns.decodeName (spec bytes) [] e p = .ok (n, q, t')) (hq : q ≤ Usize.max)
    (htk : dns_message.DataRule.name_taken (.Names 0#u8 1#u8 tl sc) (uz q) =
      ok (.Names 0#u8 0#u8 tl sc2)) :
    NamesPath bytes e 1 (.Names 0#u8 1#u8 tl sc) p q (.Names 0#u8 0#u8 tl sc2) :=
  NamesPath.cons 0 _ _ _ p q q n t' (at_name_names_one tl sc) hd hq htk
    (NamesPath.nil q _)

theorem namesPath_two (bytes : Slice U8) (e p p1 q : Nat) (tl : dns_message.TailRule)
    (sc sc1 sc2 : dns_message.NameScan) (n1 n2 : Dns.Name) (t1 t2 : Dns.Table)
    (hd1 : Dns.decodeName (spec bytes) [] e p = .ok (n1, p1, t1))
    (hd2 : Dns.decodeName (spec bytes) [] e p1 = .ok (n2, q, t2))
    (hp1 : p1 ≤ Usize.max) (hq : q ≤ Usize.max)
    (htk1 : dns_message.DataRule.name_taken (.Names 0#u8 2#u8 tl sc) (uz p1) =
      ok (.Names 0#u8 1#u8 tl sc1))
    (htk2 : dns_message.DataRule.name_taken (.Names 0#u8 1#u8 tl sc1) (uz q) =
      ok (.Names 0#u8 0#u8 tl sc2)) :
    NamesPath bytes e 2 (.Names 0#u8 2#u8 tl sc) p q (.Names 0#u8 0#u8 tl sc2) :=
  NamesPath.cons 1 (.Names 0#u8 2#u8 tl sc) (.Names 0#u8 1#u8 tl sc1) (.Names 0#u8 0#u8 tl sc2)
    p p1 q n1 t1 (at_name_names_two tl sc) hd1 hp1 htk1
    (NamesPath.cons 0 (.Names 0#u8 1#u8 tl sc1) (.Names 0#u8 0#u8 tl sc2)
      (.Names 0#u8 0#u8 tl sc2) p1 q q n2 t2 (at_name_names_one tl sc1) hd2 hq htk2
      (NamesPath.nil q _))

/-- A format with one name after `sk` octets and `t` octets after it. -/
theorem walk_one (bytes : Slice U8) (s e : Nat) (sk t : U8) (sc : dns_message.NameScan)
    (he : e ≤ bytes.val.length) (hsk : s + sk.val ≤ e)
    (n : Dns.Name) (t' : Dns.Table) (q : Nat)
    (hd : Dns.decodeName (spec bytes) [] e (s + sk.val) = .ok (n, q, t'))
    (hq : q + t.val = e) (hmax : bytes.val.length + 65600 ≤ Usize.max) :
    WalkPath bytes s e (.Names sk 1#u8 (.Fixed t) sc) := by
  obtain ⟨sc2, htk⟩ := name_taken_one_names (.Fixed t) sc q
  refine ⟨s + sk.val, q, 1, .Names 0#u8 1#u8 (.Fixed t) sc, .Names 0#u8 0#u8 (.Fixed t) sc2,
    .Names 0#u8 0#u8 (.Fixed 0#u8) sc2, by omega, by omega, by omega, ?_, Or.inr ?_,
    namesPath_one bytes e (s + sk.val) q (.Fixed t) sc sc2 n t' hd (by omega) htk,
    fun _ => at_name_names_zero _ _, ?_, ?_⟩
  · have hc := clean_skip_names sk.val sk 1#u8 (.Fixed t) sc s (octs bytes s (s + sk.val - s)) rfl
      (by rw [octs_length_names bytes s (s + sk.val - s) (by omega)]; omega) (by omega)
    exact hc
  · exact at_name_names_one _ _
  · have hlen : (octs bytes q (e - q)).length = t.val := by
      rw [octs_length_names bytes q (e - q) (by omega)]; omega
    exact clean_tail_names t.val t sc2 q (octs bytes q (e - q)) rfl hlen (by omega)
  · simp [DnsChars.dataRule_finish_eq, DnsTail.tailRule_finish_eq, DnsTail.whole_eq]

/-- A format with two names after `sk` octets and `t` octets after them. -/
theorem walk_two (bytes : Slice U8) (s e : Nat) (sk t : U8) (sc : dns_message.NameScan)
    (he : e ≤ bytes.val.length) (hsk : s + sk.val ≤ e)
    (n1 n2 : Dns.Name) (t1 t2 : Dns.Table) (p1 q : Nat)
    (hd1 : Dns.decodeName (spec bytes) [] e (s + sk.val) = .ok (n1, p1, t1))
    (hd2 : Dns.decodeName (spec bytes) [] e p1 = .ok (n2, q, t2))
    (hp1 : p1 ≤ q) (hq : q + t.val = e) (hmax : bytes.val.length + 65600 ≤ Usize.max) :
    WalkPath bytes s e (.Names sk 2#u8 (.Fixed t) sc) := by
  obtain ⟨sc1, htk1⟩ := name_taken_two (.Fixed t) sc p1
  obtain ⟨sc2, htk2⟩ := name_taken_one_names (.Fixed t) sc1 q
  refine ⟨s + sk.val, q, 2, .Names 0#u8 2#u8 (.Fixed t) sc, .Names 0#u8 0#u8 (.Fixed t) sc2,
    .Names 0#u8 0#u8 (.Fixed 0#u8) sc2, by omega, by omega, by omega, ?_, Or.inr ?_,
    namesPath_two bytes e (s + sk.val) p1 q (.Fixed t) sc sc1 sc2 n1 n2 t1 t2 hd1 hd2
      (by omega) (by omega) htk1 htk2,
    fun h => absurd h (by omega), ?_, ?_⟩
  · have hc := clean_skip_names sk.val sk 2#u8 (.Fixed t) sc s (octs bytes s (s + sk.val - s)) rfl
      (by rw [octs_length_names bytes s (s + sk.val - s) (by omega)]; omega) (by omega)
    exact hc
  · exact at_name_names_two _ _
  · have hlen : (octs bytes q (e - q)).length = t.val := by
      rw [octs_length_names bytes q (e - q) (by omega)]; omega
    exact clean_tail_names t.val t sc2 q (octs bytes q (e - q)) rfl hlen (by omega)
  · simp [DnsChars.dataRule_finish_eq, DnsTail.tailRule_finish_eq, DnsTail.whole_eq]


/-! ## The rule `DataRule::new` gives a names layout -/

theorem new_names (kind cls : U16) (len off : Usize) (sk lf t : U8)
    (comp : dns_message.Compressed)
    (hK : kind ∉ [41#u16, 13#u16, 16#u16, 1#u16, 28#u16, 11#u16, 38#u16, 35#u16])
    (hlay : dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, .Fixed t, comp⟩))
    (hoff : off.val + sk.val ≤ Usize.max) :
    ∃ sc, dns_message.DataRule.new kind cls len off =
      ok (.Ok (.Names sk lf (.Fixed t) sc)) := by
  have h41 : kind ≠ 41#u16 := fun h => hK (by simp [h])
  have h13 : kind ≠ 13#u16 := fun h => hK (by simp [h])
  have h16 : kind ≠ 16#u16 := fun h => hK (by simp [h])
  have h1 : kind ≠ 1#u16 := fun h => hK (by simp [h])
  have h28 : kind ≠ 28#u16 := fun h => hK (by simp [h])
  have h11 : kind ≠ 11#u16 := fun h => hK (by simp [h])
  have h38 : kind ≠ 38#u16 := fun h => hK (by simp [h])
  have h35 : kind ≠ 35#u16 := fun h => hK (by simp [h])
  have hc1 : ¬ (cls = 1#u16 ∧ ((kind = 1#u16 ∧ len ≠ 4#usize) ∨ (kind = 28#u16 ∧ len ≠ 16#usize) ∨
      (kind = 11#u16 ∧ len < 5#usize))) := by
    rintro ⟨-, h | h | h⟩
    · exact h1 h.1
    · exact h28 h.1
    · exact h11 h.1
  have hc2 : ¬ (cls = 1#u16 ∧ kind = 38#u16) := fun h => h38 h.2
  rw [DnsRData.dataRule_new_nonchars kind cls len off h41 h13 h16]
  simp only [hc1, hc2, h35, ↓reduceIte]
  rw [hlay]
  simp only [bind_ok]
  cases hca : Usize.checked_add off (core.convert.num.FromUsizeU8.from sk) with
  | none =>
    exfalso
    have hs := Usize.checked_add_bv_spec off (core.convert.num.FromUsizeU8.from sk)
    rw [hca] at hs
    have hs' : Usize.max < off.val + (core.convert.num.FromUsizeU8.from sk).val := hs
    rw [core.convert.num.FromUsizeU8.from_val_eq] at hs'
    omega
  | some v =>
    obtain ⟨sc, hsc⟩ : ∃ x, dns_message.NameScan.new v comp = ok x := ⟨_, DnsName.nameScan_new_eq _ _⟩
    refine ⟨sc, ?_⟩
    simp [hca, hsc, core.option.Option.ok_or, Library.result_branch_ok, lift,
      DnsTail.tailRule_new_eq, bind_ok]

/-! ## What the spec reads -/

theorem expectEnd_ok {p e : Nat} {u : Unit} (h : Dns.expectEnd p e = .ok u) : p = e := by
  unfold Dns.expectEnd at h
  split at h
  · assumption
  · cases h

/-- One name read from `s` that ends the RDATA. -/
theorem one_decode (M : Dns.Bytes) (s e : Nat) (mk : Dns.Name → Dns.RData)
    (F : Dns.RDataFormat) (rd : Dns.RData) (t : Dns.Table)
    (hdec : Dns.decodeRData M false [] F s e = (do
      let (n, p, tbl') ← Dns.decodeName M [] e s
      Dns.expectEnd p e
      pure (mk n, tbl')))
    (hd : Dns.decodeRData M false [] F s e = .ok (rd, t)) :
    ∃ n t', Dns.decodeName M [] e s = .ok (n, e, t') := by
  rw [hdec] at hd
  simp only [Bind.bind, Except.bind, pure, Except.pure] at hd
  split at hd
  · cases hd
  rename_i v1 h1
  obtain ⟨n, p, t'⟩ := v1
  split at hd
  · cases hd
  rename_i u h2
  have hp := expectEnd_ok h2
  subst hp
  exact ⟨n, t', h1⟩

/-- SOA: two names read from `s`, the second with the table the first left, then 20 octets. -/
theorem soa_decode (M : Dns.Bytes) (s e : Nat) (rd : Dns.RData) (t : Dns.Table)
    (hd : Dns.decodeRData M false [] .soa s e = .ok (rd, t)) :
    ∃ mn rn p1 p2 t1 t2, Dns.decodeName M [] e s = .ok (mn, p1, t1) ∧
      Dns.decodeName M t1 e p1 = .ok (rn, p2, t2) ∧ p2 + 20 = e ∧
      ∃ x1 x2 x3 x4 x5, rd = .soa mn rn x1 x2 x3 x4 x5 := by
  unfold Dns.decodeRData at hd
  simp only [Bind.bind, Except.bind, pure, Except.pure] at hd
  split at hd
  · cases hd
  rename_i v1 h1
  obtain ⟨mn, p1, t1⟩ := v1
  split at hd
  · cases hd
  rename_i v2 h2
  obtain ⟨rn, p2, t2⟩ := v2
  split at hd
  · cases hd
  rename_i u h3
  have hp := expectEnd_ok h3
  simp only [Except.ok.injEq, Prod.mk.injEq] at hd
  exact ⟨mn, rn, p1, p2, t1, t2, h1, h2, hp, _, _, _, _, _, hd.1.symm⟩

/-- MINFO: two names read from `s`, the second with the table the first left, ending the RDATA. -/
theorem minfo_decode (M : Dns.Bytes) (s e : Nat) (rd : Dns.RData) (t : Dns.Table)
    (hd : Dns.decodeRData M false [] .minfo s e = .ok (rd, t)) :
    ∃ rn en p1 p2 t1 t2, Dns.decodeName M [] e s = .ok (rn, p1, t1) ∧
      Dns.decodeName M t1 e p1 = .ok (en, p2, t2) ∧ p2 = e ∧ rd = .minfo rn en := by
  unfold Dns.decodeRData at hd
  simp only [Bind.bind, Except.bind, pure, Except.pure] at hd
  split at hd
  · cases hd
  rename_i v1 h1
  obtain ⟨rn, p1, t1⟩ := v1
  split at hd
  · cases hd
  rename_i v2 h2
  obtain ⟨en, p2, t2⟩ := v2
  split at hd
  · cases hd
  rename_i u h3
  have hp := expectEnd_ok h3
  simp only [Except.ok.injEq, Prod.mk.injEq] at hd
  exact ⟨rn, en, p1, p2, t1, t2, h1, h2, hp, hd.1.symm⟩

/-- MX: a 16-bit preference, then one name that ends the RDATA. -/
theorem mx_decode (M : Dns.Bytes) (s e : Nat) (rd : Dns.RData) (t : Dns.Table)
    (hd : Dns.decodeRData M false [] .mx s e = .ok (rd, t)) :
    s + 2 ≤ e ∧ ∃ x t', Dns.decodeName M [] e (s + 2) = .ok (x, e, t') := by
  unfold Dns.decodeRData at hd
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hd
  split at hd
  · cases hd
  rename_i hs
  split at hd
  · cases hd
  rename_i v1 h1
  obtain ⟨x, p, t1⟩ := v1
  split at hd
  · cases hd
  rename_i u h3
  have hp := expectEnd_ok h3
  subst hp
  exact ⟨by omega, x, t1, h1⟩

/-- The spec's name list of one name, read with no table (`compressed` is off). -/
theorem rdn1_of (M : Dns.Bytes) (e p0 : Nat) (tbl : Dns.Table) (ns : List Dns.Name) (p : Nat)
    (tbl' : Dns.Table) (h : Dns.decodeRDataNames M false e 1 p0 tbl = .ok (ns, p, tbl')) :
    ∃ n t, Dns.decodeName M [] e p0 = .ok (n, p, t) ∧ ns = [n] := by
  simp only [Dns.decodeRDataNames, Bind.bind, Except.bind, pure, Except.pure, Bool.false_eq_true,
    ↓reduceIte] at h
  split at h
  · cases h
  rename_i v hv
  obtain ⟨n, p1, t1⟩ := v
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2, -⟩ := h
  exact ⟨n, t1, by rw [← h2]; exact hv, h1.symm⟩

/-- The spec's name list of two names, read with no table (`compressed` is off). -/
theorem rdn2_of (M : Dns.Bytes) (e p0 : Nat) (tbl : Dns.Table) (ns : List Dns.Name) (p : Nat)
    (tbl' : Dns.Table) (h : Dns.decodeRDataNames M false e 2 p0 tbl = .ok (ns, p, tbl')) :
    ∃ n1 n2 p1 t1 t2, ns = [n1, n2] ∧ Dns.decodeName M [] e p0 = .ok (n1, p1, t1) ∧
      Dns.decodeName M [] e p1 = .ok (n2, p, t2) := by
  simp only [Dns.decodeRDataNames, Bind.bind, Except.bind, pure, Except.pure, Bool.false_eq_true,
    ↓reduceIte] at h
  split at h
  · cases h
  rename_i v1 hv1
  obtain ⟨n1, p1, t1⟩ := v1
  split at h
  · cases h
  rename_i v2 hv2
  obtain ⟨ns2, p2, t2⟩ := v2
  obtain ⟨n2, t2', hn2, rfl⟩ := rdn1_of M e _ _ ns2 p2 t2 hv2
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2, -⟩ := h
  exact ⟨n1, n2, p1, t1, t2', h1.symm, hv1, by rw [← h2]; exact hn2⟩

/-- Extension formats with one name: the spec reads it from `s + sk`, and it ends the RDATA. -/
theorem ext_one_names (M : Dns.Bytes) (s e sk : Nat) (F : Dns.RDataFormat)
    (hF : F = .afsdb ∨ F = .rt ∨ F = .kx ∨ F = .srv ∨ F = .dname) (rd : Dns.RData)
    (t : Dns.Table)
    (hd : Dns.decodeExtension M false [] F s e = .ok (rd, t))
    (hl : Dns.extensionLayout M F s e = .ok (sk, 1)) :
    s + sk ≤ e ∧ ∃ n t', Dns.decodeName M [] e (s + sk) = .ok (n, e, t') := by
  unfold Dns.decodeExtension at hd
  rw [hl] at hd
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hd
  split at hd
  · cases hd
  rename_i hs
  have hs' : s + sk ≤ e := by omega
  refine ⟨hs', ?_⟩
  rcases hF with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Bool.false_and] at hd <;>
    split at hd <;> (try cases hd) <;> rename_i v hv <;> obtain ⟨ns, p, tbl'⟩ := v <;>
    (obtain ⟨n, t1, hn, -⟩ := rdn1_of M e (s + sk) [] ns p tbl' hv) <;>
    split at hd <;> (try cases hd) <;> rename_i u hu <;>
    (have hp := expectEnd_ok hu; subst hp; exact ⟨n, t1, hn⟩)

theorem fmt_kind (k c : Nat) (F : Dns.RDataFormat) (hf : Dns.rdataFormat k c = F)
    (hL : [.ns, .md, .mf, .cname, .mb, .mg, .mr, .ptr, .soa, .minfo, .mx, .rp, .afsdb, .rt, .px,
      .srv, .kx, .dname].contains F = true) :
    k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 12 ∨ k = 14 ∨ k = 15 ∨
      k = 17 ∨ k = 18 ∨ k = 21 ∨ k = 26 ∨ k = 33 ∨ k = 36 ∨ k = 39 := by
  subst hf
  by_cases h1 : k = 1
  · subst h1; exfalso; by_cases hc : c = 1 <;> simp [hc, Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h2 : k = 2
  · subst h2; simp
  by_cases h3 : k = 3
  · subst h3; simp
  by_cases h4 : k = 4
  · subst h4; simp
  by_cases h5 : k = 5
  · subst h5; simp
  by_cases h6 : k = 6
  · subst h6; simp
  by_cases h7 : k = 7
  · subst h7; simp
  by_cases h8 : k = 8
  · subst h8; simp
  by_cases h9 : k = 9
  · subst h9; simp
  by_cases h10 : k = 10
  · subst h10; exfalso; simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h11 : k = 11
  · subst h11; exfalso; by_cases hc : c = 1 <;> simp [hc, Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h12 : k = 12
  · subst h12; simp
  by_cases h13 : k = 13
  · subst h13; exfalso; simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h14 : k = 14
  · subst h14; simp
  by_cases h15 : k = 15
  · subst h15; simp
  by_cases h16 : k = 16
  · subst h16; exfalso; simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h17 : k = 17
  · subst h17; simp
  by_cases h18 : k = 18
  · subst h18; simp
  by_cases h21 : k = 21
  · subst h21; simp
  by_cases h24 : k = 24
  · subst h24; exfalso; simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h25 : k = 25
  · subst h25; exfalso; simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h26 : k = 26
  · subst h26; simp
  by_cases h28 : k = 28
  · subst h28; exfalso; by_cases hc : c = 1 <;> simp [hc, Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h30 : k = 30
  · subst h30; exfalso; simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h33 : k = 33
  · subst h33; simp
  by_cases h35 : k = 35
  · subst h35; exfalso; simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h36 : k = 36
  · subst h36; simp
  by_cases h38 : k = 38
  · subst h38; exfalso; by_cases hc : c = 1 <;> simp [hc, Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h39 : k = 39
  · subst h39; simp
  by_cases h41 : k = 41
  · subst h41; exfalso; simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h43 : k = 43
  · subst h43; exfalso; simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h46 : k = 46
  · subst h46; exfalso; simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h47 : k = 47
  · subst h47; exfalso; simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h48 : k = 48
  · subst h48; exfalso; simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h59 : k = 59
  · subst h59; exfalso; simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h60 : k = 60
  · subst h60; exfalso; simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h64 : k = 64
  · subst h64; exfalso; by_cases hc : c = 1 <;> simp [hc, Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h65 : k = 65
  · subst h65; exfalso; by_cases hc : c = 1 <;> simp [hc, Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h250 : k = 250
  · subst h250; exfalso; simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  by_cases h257 : k = 257
  · subst h257; exfalso; simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at hL
  exfalso; simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h21, h24, h25, h26, h28, h30, h33, h35, h36, h38, h39, h41, h43, h46, h47, h48, h59, h60, h64, h65, h250, h257] at hL

/-! ## Helpers for the two-name formats -/

theorem at_of_slice (M : Dns.Bytes) (s e : Nat) (x : Dns.Bytes)
    (h : Dns.slice M s (e - s) = x) : Dns.Wire.At M s x := by
  refine ⟨(M.drop s).drop (e - s), ?_⟩
  rw [← h]
  unfold Dns.slice
  exact (List.take_append_drop (e - s) (M.drop s)).symm

theorem table_valid_nil : Dns.Wire.TableValid ([] : Dns.Table) := fun _ h => nomatch h

/-- The two names of SOA and MINFO, written in full at `s`, are read with no table. -/
theorem two_flat (M : Dns.Bytes) (s e : Nat) (hse : s ≤ e) (he : e ≤ M.length)
    (mn rn : Dns.Name) (p1 p2 : Nat) (t1 t2 : Dns.Table) (X : Dns.Bytes)
    (hd1 : Dns.decodeName M [] e s = .ok (mn, p1, t1))
    (hd2 : Dns.decodeName M t1 e p1 = .ok (rn, p2, t2))
    (hflat : Dns.slice M s (e - s) = mn.flat ++ rn.flat ++ X) :
    ∃ t, Dns.decodeName M [] e p1 = .ok (rn, p2, t) ∧ p1 ≤ p2 := by
  have hlen : (Dns.slice M s (e - s)).length = e - s := by
    simp only [Dns.slice, List.length_take, List.length_drop]
    omega
  rw [hflat] at hlen
  simp only [List.length_append] at hlen
  have hAt := at_of_slice M s e _ hflat
  obtain ⟨hA1, -⟩ := Dns.Wire.at_append.mp hAt
  obtain ⟨hAm, hAr⟩ := Dns.Wire.at_append.mp hA1
  obtain ⟨hmv, htv⟩ := Dns.Wire.decodeName_valid table_valid_nil he hd1
  obtain ⟨hrv, -⟩ := Dns.Wire.decodeName_valid htv he hd2
  obtain ⟨t', hm'⟩ := Dns.Wire.decodeName_flat M [] hmv hAm (limit := e) (by omega)
  have hp1 : p1 = s + mn.flat.length := by
    have h := hd1.symm.trans hm'
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.1
  subst hp1
  obtain ⟨t3, hn3⟩ := Dns.Wire.decodeName_flat M [] hrv hAr (limit := e) (by omega)
  obtain ⟨t4, hn4⟩ := Dns.Wire.decodeName_flat M t1 hrv hAr (limit := e) (by omega)
  have hp2 : p2 = s + mn.flat.length + rn.flat.length := by
    have h := hd2.symm.trans hn4
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [h.2.1]
  refine ⟨t3, ?_, by omega⟩
  rw [hp2]
  exact hn3

/-- Extension formats with two names: the spec reads both from `s + sk`, and they end the RDATA. -/
theorem ext_two_names (M : Dns.Bytes) (s e sk : Nat) (F : Dns.RDataFormat)
    (hF : F = .rp ∨ F = .px) (rd : Dns.RData)
    (t : Dns.Table)
    (hd : Dns.decodeExtension M false [] F s e = .ok (rd, t))
    (hl : Dns.extensionLayout M F s e = .ok (sk, 2)) :
    s + sk ≤ e ∧ ∃ n1 n2 p1 t1 t2, Dns.decodeName M [] e (s + sk) = .ok (n1, p1, t1) ∧
      Dns.decodeName M [] e p1 = .ok (n2, e, t2) := by
  unfold Dns.decodeExtension at hd
  rw [hl] at hd
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hd
  split at hd
  · cases hd
  rename_i hs
  have hs' : s + sk ≤ e := by omega
  refine ⟨hs', ?_⟩
  rcases hF with rfl | rfl <;>
    simp only [Bool.false_and] at hd <;>
    split at hd <;> (try cases hd) <;> rename_i v hv <;> obtain ⟨ns, p, tbl'⟩ := v <;>
    (obtain ⟨n1, n2, p1, t1, t2, hns, hn1, hn2⟩ := rdn2_of M e _ _ ns p tbl' hv) <;>
    split at hd <;> (try cases hd) <;> rename_i u hu <;>
    (have hp := expectEnd_ok hu; subst hp; exact ⟨n1, n2, p1, t1, t2, hn1, hn2⟩)

/-! ## The group proofs -/

/-- One name, `sk` octets before it, then the RDATA ends: a names rule with no fixed tail. -/
theorem grp_one_names (bytes : Slice U8) (s e : Nat) (kind cls : U16) (sk : U8)
    (comp : dns_message.Compressed)
    (hK : kind ∉ [41#u16, 13#u16, 16#u16, 1#u16, 28#u16, 11#u16, 38#u16, 35#u16])
    (hlay : dns_message.rdata_layout kind cls = ok (some ⟨sk, 1#u8, .Fixed 0#u8, comp⟩))
    (hsk : s + sk.val ≤ e) (he : e ≤ bytes.val.length)
    (hmax : bytes.val.length + 65600 ≤ Usize.max)
    (n : Dns.Name) (t' : Dns.Table)
    (hd : Dns.decodeName (spec bytes) [] e (s + sk.val) = .ok (n, e, t')) :
    ∃ r0, dns_message.DataRule.new kind cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ =
      ok (.Ok r0) ∧ WalkPath bytes s e r0 := by
  have hoff : (⟨BitVec.ofNat _ s⟩ : Usize).val + sk.val ≤ Usize.max := by
    rw [uz_val s (by omega)]
    omega
  obtain ⟨sc, hnew⟩ := new_names kind cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ sk 1#u8
    0#u8 comp hK hlay hoff
  refine ⟨_, hnew, ?_⟩
  exact walk_one bytes s e sk 0#u8 sc he hsk n t' e hd (by simp) hmax

/-- Two names, `sk` octets before them, then `t` fixed octets. -/
theorem grp_two_names (bytes : Slice U8) (s e : Nat) (kind cls : U16) (sk t : U8)
    (comp : dns_message.Compressed)
    (hK : kind ∉ [41#u16, 13#u16, 16#u16, 1#u16, 28#u16, 11#u16, 38#u16, 35#u16])
    (hlay : dns_message.rdata_layout kind cls = ok (some ⟨sk, 2#u8, .Fixed t, comp⟩))
    (hsk : s + sk.val ≤ e) (he : e ≤ bytes.val.length)
    (hmax : bytes.val.length + 65600 ≤ Usize.max)
    (n1 n2 : Dns.Name) (t1 t2 : Dns.Table) (p1 q : Nat)
    (hd1 : Dns.decodeName (spec bytes) [] e (s + sk.val) = .ok (n1, p1, t1))
    (hd2 : Dns.decodeName (spec bytes) [] e p1 = .ok (n2, q, t2))
    (hp1 : p1 ≤ q) (hq : q + t.val = e) :
    ∃ r0, dns_message.DataRule.new kind cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ =
      ok (.Ok r0) ∧ WalkPath bytes s e r0 := by
  have hoff : (⟨BitVec.ofNat _ s⟩ : Usize).val + sk.val ≤ Usize.max := by
    rw [uz_val s (by omega)]
    omega
  obtain ⟨sc, hnew⟩ := new_names kind cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ sk 2#u8
    t comp hK hlay hoff
  refine ⟨_, hnew, ?_⟩
  exact walk_two bytes s e sk t sc he hsk n1 n2 t1 t2 p1 q hd1 hd2 hp1 hq hmax


theorem walkPath_names (kind cls : U16) (bytes : Slice U8) (s e : Nat) {rd : Dns.RData}
    {t : Dns.Table}
    (hfmt : [.ns, .md, .mf, .cname, .mb, .mg, .mr, .ptr, .soa, .minfo, .mx, .rp, .afsdb, .rt, .px, .srv,
      .kx, .dname].contains (Dns.rdataFormat kind.val cls.val))
    (hd : Dns.decodeRData (spec bytes) false [] (Dns.rdataFormat kind.val cls.val) s e = .ok (rd, t))
    (hflat : Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd)
    (hse : s ≤ e) (he : e ≤ bytes.length) (hmax : bytes.length + 65600 ≤ Usize.max)
    (hk : kind.val ≠ 41) :
    ∃ r0, dns_message.DataRule.new kind cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ =
      ok (.Ok r0) ∧ WalkPath bytes s e r0 := by
  have hK := fmt_kind kind.val cls.val _ rfl hfmt
  rcases hK with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hk' : kind = 2#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hk'
    have hF : Dns.rdataFormat (2#u16).val cls.val = .ns := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    rw [hF] at hd
    have hlay : dns_message.rdata_layout 2#u16 cls = ok (some ⟨0#u8, 1#u8, .Fixed 0#u8, .Allowed⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]
    obtain ⟨n, t', hn⟩ := one_decode (spec bytes) s e Dns.RData.ns .ns rd t rfl hd
    exact grp_one_names bytes s e 2#u16 cls 0#u8 .Allowed (by decide) hlay (by simpa using hse) he hmax n t' (by simpa using hn)
  · have hk' : kind = 3#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hk'
    have hF : Dns.rdataFormat (3#u16).val cls.val = .md := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    rw [hF] at hd
    have hlay : dns_message.rdata_layout 3#u16 cls = ok (some ⟨0#u8, 1#u8, .Fixed 0#u8, .Allowed⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]
    obtain ⟨n, t', hn⟩ := one_decode (spec bytes) s e Dns.RData.md .md rd t rfl hd
    exact grp_one_names bytes s e 3#u16 cls 0#u8 .Allowed (by decide) hlay (by simpa using hse) he hmax n t' (by simpa using hn)
  · have hk' : kind = 4#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hk'
    have hF : Dns.rdataFormat (4#u16).val cls.val = .mf := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    rw [hF] at hd
    have hlay : dns_message.rdata_layout 4#u16 cls = ok (some ⟨0#u8, 1#u8, .Fixed 0#u8, .Allowed⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]
    obtain ⟨n, t', hn⟩ := one_decode (spec bytes) s e Dns.RData.mf .mf rd t rfl hd
    exact grp_one_names bytes s e 4#u16 cls 0#u8 .Allowed (by decide) hlay (by simpa using hse) he hmax n t' (by simpa using hn)
  · have hk' : kind = 5#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hk'
    have hF : Dns.rdataFormat (5#u16).val cls.val = .cname := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    rw [hF] at hd
    have hlay : dns_message.rdata_layout 5#u16 cls = ok (some ⟨0#u8, 1#u8, .Fixed 0#u8, .Allowed⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]
    obtain ⟨n, t', hn⟩ := one_decode (spec bytes) s e Dns.RData.cname .cname rd t rfl hd
    exact grp_one_names bytes s e 5#u16 cls 0#u8 .Allowed (by decide) hlay (by simpa using hse) he hmax n t' (by simpa using hn)
  · have hk' : kind = 6#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hk'
    have hF : Dns.rdataFormat (6#u16).val cls.val = .soa := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    rw [hF] at hd
    obtain ⟨mn, rn, p1, p2, t1, t2, h1, h2, hp2, x1, x2, x3, x4, x5, hrd⟩ :=
      soa_decode (spec bytes) s e rd t hd
    subst hrd
    simp only [Dns.flatRData] at hflat
    obtain ⟨t3, hn2, hp12⟩ := two_flat (spec bytes) s e hse (by simpa [spec] using he) mn rn p1 p2 t1 t2 _ h1 h2 hflat
    have hlay : dns_message.rdata_layout 6#u16 cls = ok (some ⟨0#u8, 2#u8, .Fixed 20#u8, .Allowed⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]
    exact grp_two_names bytes s e 6#u16 cls 0#u8 20#u8 .Allowed (by decide) hlay (by simpa using hse) he hmax mn rn t1 t3 p1 p2 (by simpa using h1) hn2 hp12 (by simpa using hp2)
  · have hk' : kind = 7#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hk'
    have hF : Dns.rdataFormat (7#u16).val cls.val = .mb := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    rw [hF] at hd
    have hlay : dns_message.rdata_layout 7#u16 cls = ok (some ⟨0#u8, 1#u8, .Fixed 0#u8, .Allowed⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]
    obtain ⟨n, t', hn⟩ := one_decode (spec bytes) s e Dns.RData.mb .mb rd t rfl hd
    exact grp_one_names bytes s e 7#u16 cls 0#u8 .Allowed (by decide) hlay (by simpa using hse) he hmax n t' (by simpa using hn)
  · have hk' : kind = 8#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hk'
    have hF : Dns.rdataFormat (8#u16).val cls.val = .mg := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    rw [hF] at hd
    have hlay : dns_message.rdata_layout 8#u16 cls = ok (some ⟨0#u8, 1#u8, .Fixed 0#u8, .Allowed⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]
    obtain ⟨n, t', hn⟩ := one_decode (spec bytes) s e Dns.RData.mg .mg rd t rfl hd
    exact grp_one_names bytes s e 8#u16 cls 0#u8 .Allowed (by decide) hlay (by simpa using hse) he hmax n t' (by simpa using hn)
  · have hk' : kind = 9#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hk'
    have hF : Dns.rdataFormat (9#u16).val cls.val = .mr := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    rw [hF] at hd
    have hlay : dns_message.rdata_layout 9#u16 cls = ok (some ⟨0#u8, 1#u8, .Fixed 0#u8, .Allowed⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]
    obtain ⟨n, t', hn⟩ := one_decode (spec bytes) s e Dns.RData.mr .mr rd t rfl hd
    exact grp_one_names bytes s e 9#u16 cls 0#u8 .Allowed (by decide) hlay (by simpa using hse) he hmax n t' (by simpa using hn)
  · have hk' : kind = 12#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hk'
    have hF : Dns.rdataFormat (12#u16).val cls.val = .ptr := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    rw [hF] at hd
    have hlay : dns_message.rdata_layout 12#u16 cls = ok (some ⟨0#u8, 1#u8, .Fixed 0#u8, .Allowed⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]
    obtain ⟨n, t', hn⟩ := one_decode (spec bytes) s e Dns.RData.ptr .ptr rd t rfl hd
    exact grp_one_names bytes s e 12#u16 cls 0#u8 .Allowed (by decide) hlay (by simpa using hse) he hmax n t' (by simpa using hn)
  · have hk' : kind = 14#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hk'
    have hF : Dns.rdataFormat (14#u16).val cls.val = .minfo := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    rw [hF] at hd
    obtain ⟨rn, en, p1, p2, t1, t2, h1, h2, hp2, hrd⟩ := minfo_decode (spec bytes) s e rd t hd
    subst hrd
    simp only [Dns.flatRData] at hflat
    obtain ⟨t3, hn2, hp12⟩ := two_flat (spec bytes) s e hse (by simpa [spec] using he) rn en p1 p2 t1 t2 [] h1 h2 (by simpa using hflat)
    have hlay : dns_message.rdata_layout 14#u16 cls = ok (some ⟨0#u8, 2#u8, .Fixed 0#u8, .Allowed⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]
    exact grp_two_names bytes s e 14#u16 cls 0#u8 0#u8 .Allowed (by decide) hlay (by simpa using hse) he hmax rn en t1 t3 p1 p2 (by simpa using h1) hn2 hp12 (by simpa using hp2)
  · have hk' : kind = 15#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hk'
    have hF : Dns.rdataFormat (15#u16).val cls.val = .mx := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    rw [hF] at hd
    obtain ⟨hs2, x, t', hx⟩ := mx_decode (spec bytes) s e rd t hd
    have hlay : dns_message.rdata_layout 15#u16 cls = ok (some ⟨2#u8, 1#u8, .Fixed 0#u8, .Allowed⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]
    exact grp_one_names bytes s e 15#u16 cls 2#u8 .Allowed (by decide) hlay (by simpa using hs2) he hmax x t' (by simpa using hx)
  · have hk' : kind = 17#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hk'
    have hF : Dns.rdataFormat (17#u16).val cls.val = .rp := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    rw [hF] at hd
    have hd' : Dns.decodeExtension (spec bytes) false [] Dns.RDataFormat.rp s e = .ok (rd, t) := hd
    obtain ⟨hs2, n1, n2, p1, t1, t2, h1, h2⟩ := ext_two_names (spec bytes) s e 0 .rp (Or.inl rfl) rd t hd' rfl
    have hlay : dns_message.rdata_layout 17#u16 cls = ok (some ⟨0#u8, 2#u8, .Fixed 0#u8, .Allowed⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]
    exact grp_two_names bytes s e 17#u16 cls 0#u8 0#u8 .Allowed (by decide) hlay (by simpa using hs2) he hmax n1 n2 t1 t2 p1 e (by simpa using h1) h2 (Dns.Work.decodeName_progress h1).2 (by simp)
  · have hk' : kind = 18#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hk'
    have hF : Dns.rdataFormat (18#u16).val cls.val = .afsdb := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    rw [hF] at hd
    have hd' : Dns.decodeExtension (spec bytes) false [] Dns.RDataFormat.afsdb s e = .ok (rd, t) := hd
    obtain ⟨hsk, n, t', hn⟩ := ext_one_names (spec bytes) s e 2 .afsdb (Or.inl rfl) rd t hd' rfl
    have hlay : dns_message.rdata_layout 18#u16 cls = ok (some ⟨2#u8, 1#u8, .Fixed 0#u8, .Allowed⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]
    exact grp_one_names bytes s e 18#u16 cls 2#u8 .Allowed (by decide) hlay (by simpa using hsk) he hmax n t' (by simpa using hn)
  · have hk' : kind = 21#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hk'
    have hF : Dns.rdataFormat (21#u16).val cls.val = .rt := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    rw [hF] at hd
    have hd' : Dns.decodeExtension (spec bytes) false [] Dns.RDataFormat.rt s e = .ok (rd, t) := hd
    obtain ⟨hsk, n, t', hn⟩ := ext_one_names (spec bytes) s e 2 .rt (Or.inr (Or.inl rfl)) rd t hd' rfl
    have hlay : dns_message.rdata_layout 21#u16 cls = ok (some ⟨2#u8, 1#u8, .Fixed 0#u8, .Allowed⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]
    exact grp_one_names bytes s e 21#u16 cls 2#u8 .Allowed (by decide) hlay (by simpa using hsk) he hmax n t' (by simpa using hn)
  · have hk' : kind = 26#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hk'
    have hc : cls = 1#u16 := by
      by_contra hc
      have hv : cls.val ≠ 1 := fun h => hc (UScalar.eq_of_val_eq h)
      have hu : Dns.rdataFormat (26#u16).val cls.val = .unknown := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet, hv]
      rw [hu] at hfmt
      simp at hfmt
    subst hc
    have hF : Dns.rdataFormat (26#u16).val (1#u16).val = .px := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    rw [hF] at hd
    have hd' : Dns.decodeExtension (spec bytes) false [] Dns.RDataFormat.px s e = .ok (rd, t) := hd
    obtain ⟨hs2, n1, n2, p1, t1, t2, h1, h2⟩ := ext_two_names (spec bytes) s e 2 .px (Or.inr rfl) rd t hd' rfl
    have hlay : dns_message.rdata_layout 26#u16 1#u16 = ok (some ⟨2#u8, 2#u8, .Fixed 0#u8, .Allowed⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]
    exact grp_two_names bytes s e 26#u16 1#u16 2#u8 0#u8 .Allowed (by decide) hlay (by simpa using hs2) he hmax n1 n2 t1 t2 p1 e (by simpa using h1) h2 (Dns.Work.decodeName_progress h1).2 (by simp)
  · have hk' : kind = 33#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hk'
    have hc : cls = 1#u16 := by
      by_contra hc
      have hv : cls.val ≠ 1 := fun h => hc (UScalar.eq_of_val_eq h)
      have hu : Dns.rdataFormat (33#u16).val cls.val = .unknown := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet, hv]
      rw [hu] at hfmt
      simp at hfmt
    subst hc
    have hF : Dns.rdataFormat (33#u16).val (1#u16).val = .srv := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    rw [hF] at hd
    have hd' : Dns.decodeExtension (spec bytes) false [] Dns.RDataFormat.srv s e = .ok (rd, t) := hd
    obtain ⟨hsk, n, t', hn⟩ := ext_one_names (spec bytes) s e 6 .srv (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) rd t hd' rfl
    have hlay : dns_message.rdata_layout 33#u16 1#u16 = ok (some ⟨6#u8, 1#u8, .Fixed 0#u8, .Allowed⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]
    exact grp_one_names bytes s e 33#u16 1#u16 6#u8 .Allowed (by decide) hlay (by simpa using hsk) he hmax n t' (by simpa using hn)
  · have hk' : kind = 36#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hk'
    have hc : cls = 1#u16 := by
      by_contra hc
      have hv : cls.val ≠ 1 := fun h => hc (UScalar.eq_of_val_eq h)
      have hu : Dns.rdataFormat (36#u16).val cls.val = .unknown := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet, hv]
      rw [hu] at hfmt
      simp at hfmt
    subst hc
    have hF : Dns.rdataFormat (36#u16).val (1#u16).val = .kx := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    rw [hF] at hd
    have hd' : Dns.decodeExtension (spec bytes) false [] Dns.RDataFormat.kx s e = .ok (rd, t) := hd
    obtain ⟨hsk, n, t', hn⟩ := ext_one_names (spec bytes) s e 2 .kx (Or.inr (Or.inr (Or.inl rfl))) rd t hd' rfl
    have hlay : dns_message.rdata_layout 36#u16 1#u16 = ok (some ⟨2#u8, 1#u8, .Fixed 0#u8, .Refused⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]
    exact grp_one_names bytes s e 36#u16 1#u16 2#u8 .Refused (by decide) hlay (by simpa using hsk) he hmax n t' (by simpa using hn)
  · have hk' : kind = 39#u16 := UScalar.eq_of_val_eq (by rw [h]; rfl)
    subst hk'
    have hF : Dns.rdataFormat (39#u16).val cls.val = .dname := by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet]
    rw [hF] at hd
    have hd' : Dns.decodeExtension (spec bytes) false [] Dns.RDataFormat.dname s e = .ok (rd, t) := hd
    obtain ⟨hsk, n, t', hn⟩ := ext_one_names (spec bytes) s e 0 .dname (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) rd t hd' rfl
    have hlay : dns_message.rdata_layout 39#u16 cls = ok (some ⟨0#u8, 1#u8, .Fixed 0#u8, .Refused⟩) := by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]
    exact grp_one_names bytes s e 39#u16 cls 0#u8 .Refused (by decide) hlay (by simpa using hsk) he hmax n t' (by simpa using hn)

end DnsEncWalk
