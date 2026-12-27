import DnsEncBackFormats

/-! # A path of the encoder's pass is RDATA the RFC spec reads

`walkPath_decode`: when the encoder's pass (`rdata_check`, `rdata_walk`)
takes a `WalkPath` over RDATA `[s, e)` under the rule `DataRule::new` gives
for the record's TYPE and CLASS, the RFC spec reads `[s, e)` as that TYPE
and CLASS (`Dns.decodeRData`, the sender profile, no table of prior
occurrences), and the octets are the RDATA it reads written in full
(`Dns.flatRData`). The converse of `DnsEncWalk.walkPath_all`. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncBack

open DnsEncWalk

/-- The format of a TYPE and CLASS, inverted. -/
macro "fmt_inv " h:ident : tactic => `(tactic| (
  unfold Dns.rdataFormat at $h:ident
  rw [ite_eq_iff] at $h:ident
  repeat' rw [ite_eq_iff] at $h:ident
  simp only [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
    Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null,
    Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx,
    Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet, reduceCtorEq, and_true, and_false,
    or_false, false_or] at $h:ident
  omega))

theorem fk_a (k c : Nat) (h : Dns.rdataFormat k c = .a) : k = 1 ∧ c = 1 := by fmt_inv h
theorem fk_ns (k c : Nat) (h : Dns.rdataFormat k c = .ns) : k = 2 := by fmt_inv h
theorem fk_md (k c : Nat) (h : Dns.rdataFormat k c = .md) : k = 3 := by fmt_inv h
theorem fk_mf (k c : Nat) (h : Dns.rdataFormat k c = .mf) : k = 4 := by fmt_inv h
theorem fk_cname (k c : Nat) (h : Dns.rdataFormat k c = .cname) : k = 5 := by fmt_inv h
theorem fk_soa (k c : Nat) (h : Dns.rdataFormat k c = .soa) : k = 6 := by fmt_inv h
theorem fk_mb (k c : Nat) (h : Dns.rdataFormat k c = .mb) : k = 7 := by fmt_inv h
theorem fk_mg (k c : Nat) (h : Dns.rdataFormat k c = .mg) : k = 8 := by fmt_inv h
theorem fk_mr (k c : Nat) (h : Dns.rdataFormat k c = .mr) : k = 9 := by fmt_inv h
theorem fk_wks (k c : Nat) (h : Dns.rdataFormat k c = .wks) : k = 11 ∧ c = 1 := by fmt_inv h
theorem fk_ptr (k c : Nat) (h : Dns.rdataFormat k c = .ptr) : k = 12 := by fmt_inv h
theorem fk_hinfo (k c : Nat) (h : Dns.rdataFormat k c = .hinfo) : k = 13 := by fmt_inv h
theorem fk_minfo (k c : Nat) (h : Dns.rdataFormat k c = .minfo) : k = 14 := by fmt_inv h
theorem fk_mx (k c : Nat) (h : Dns.rdataFormat k c = .mx) : k = 15 := by fmt_inv h
theorem fk_txt (k c : Nat) (h : Dns.rdataFormat k c = .txt) : k = 16 := by fmt_inv h
theorem fk_rp (k c : Nat) (h : Dns.rdataFormat k c = .rp) : k = 17 := by fmt_inv h
theorem fk_afsdb (k c : Nat) (h : Dns.rdataFormat k c = .afsdb) : k = 18 := by fmt_inv h
theorem fk_rt (k c : Nat) (h : Dns.rdataFormat k c = .rt) : k = 21 := by fmt_inv h
theorem fk_sig (k c : Nat) (h : Dns.rdataFormat k c = .sig) : k = 24 := by fmt_inv h
theorem fk_key (k c : Nat) (h : Dns.rdataFormat k c = .key) : k = 25 ∨ k = 48 ∨ k = 60 := by
  fmt_inv h
theorem fk_px (k c : Nat) (h : Dns.rdataFormat k c = .px) : k = 26 ∧ c = 1 := by fmt_inv h
theorem fk_aaaa (k c : Nat) (h : Dns.rdataFormat k c = .aaaa) : k = 28 ∧ c = 1 := by fmt_inv h
theorem fk_nxt (k c : Nat) (h : Dns.rdataFormat k c = .nxt) : k = 30 := by fmt_inv h
theorem fk_srv (k c : Nat) (h : Dns.rdataFormat k c = .srv) : k = 33 ∧ c = 1 := by fmt_inv h
theorem fk_naptr (k c : Nat) (h : Dns.rdataFormat k c = .naptr) : k = 35 := by fmt_inv h
theorem fk_kx (k c : Nat) (h : Dns.rdataFormat k c = .kx) : k = 36 ∧ c = 1 := by fmt_inv h
theorem fk_a6 (k c : Nat) (h : Dns.rdataFormat k c = .a6) : k = 38 ∧ c = 1 := by fmt_inv h
theorem fk_dname (k c : Nat) (h : Dns.rdataFormat k c = .dname) : k = 39 := by fmt_inv h
theorem fk_ds (k c : Nat) (h : Dns.rdataFormat k c = .ds) : k = 43 ∨ k = 59 := by fmt_inv h
theorem fk_rrsig (k c : Nat) (h : Dns.rdataFormat k c = .rrsig) : k = 46 := by fmt_inv h
theorem fk_nsec (k c : Nat) (h : Dns.rdataFormat k c = .nsec) : k = 47 := by fmt_inv h
theorem fk_svcb (k c : Nat) (h : Dns.rdataFormat k c = .svcb) : (k = 64 ∨ k = 65) ∧ c = 1 := by
  fmt_inv h
theorem fk_tsig (k c : Nat) (h : Dns.rdataFormat k c = .tsig) : k = 250 := by fmt_inv h
theorem fk_caa (k c : Nat) (h : Dns.rdataFormat k c = .caa) : k = 257 := by fmt_inv h

theorem u16_of (k : U16) (n : Nat) (h : k.val = n) (hn : n < 65536) :
    k = ⟨BitVec.ofNat 16 n⟩ := UScalar.eq_of_val_eq (by
  rw [h]; show n = (BitVec.ofNat 16 n).toNat; rw [BitVec.toNat_ofNat]; omega)

/-! ## A fixed tail of `k` octets -/

theorem fixed_end (bytes : Slice U8) (q e : Nat) (k : U8) (tr tl' : dns_message.TailRule)
    (htr : dns_message.TailRule.new (.Fixed k) = ok tr)
    (hf : TailFold tr (octs bytes q (e - q)) tl')
    (hfin : dns_message.TailRule.finish tl' = ok (.Ok ())) (hq : q ≤ e) (he : e ≤ bytes.length) :
    e - q = k.val := by
  have ht : tr = .Fixed k := by simpa [DnsTail.tailRule_new_eq] using htr.symm
  have := fixed_tail _ tr tl' k ht hf hfin
  rwa [octs_len_le bytes q (e - q) (by have : e ≤ bytes.val.length := he; omega)] at this

/-! ## Formats with no rule of their own -/

theorem spec_null (bytes : Slice U8) (s e : Nat) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] .null s e = .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd :=
  ⟨_, _, rfl, rfl⟩

theorem spec_unknown (bytes : Slice U8) (s e : Nat) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] .unknown s e = .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd :=
  ⟨_, _, rfl, rfl⟩

/-- A (class IN, RFC 1035 3.4.1): four octets. -/
theorem spec_a (bytes : Slice U8) (s e : Nat) (r0 : dns_message.DataRule)
    (hnew : dns_message.DataRule.new 1#u16 1#u16 ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ =
      ok (.Ok r0)) (hse : s ≤ e) (he : e ≤ bytes.length) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] .a s e = .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd := by
  rw [DnsRData.dataRule_new_a] at hnew
  have hl : e - s = 4 := by
    split at hnew
    · rename_i h
      have := congrArg UScalar.val h
      rw [mk_val _ (by scalar_tac)] at this
      simpa using this
    · simp at hnew
  have hM : e ≤ (spec bytes).length := by rw [spec_length]; exact he
  refine ⟨.a (Dns.bits 32 (Dns.be32 (spec bytes) s)), [], ?_, ?_⟩
  · simp only [Dns.decodeRData, show s + 4 = e by omega, expectEnd_self, Bind.bind, Except.bind,
      pure, Except.pure]
  · rw [hl]
    simp only [Dns.flatRData, Dns.be32]
    exact (beBytes_bits _ s 4 (by omega)).symm

/-- AAAA (class IN, RFC 3596 2.2): sixteen octets. -/
theorem spec_aaaa (bytes : Slice U8) (s e : Nat) (r0 : dns_message.DataRule)
    (hnew : dns_message.DataRule.new 28#u16 1#u16 ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ =
      ok (.Ok r0)) (hse : s ≤ e) (he : e ≤ bytes.length) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] .aaaa s e = .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd := by
  rw [DnsRData.dataRule_new_aaaa] at hnew
  have hl : e - s = 16 := by
    split at hnew
    · rename_i h
      have := congrArg UScalar.val h
      rw [mk_val _ (by scalar_tac)] at this
      simpa using this
    · simp at hnew
  have hM : e ≤ (spec bytes).length := by rw [spec_length]; exact he
  refine ⟨.aaaa (Dns.bits 128 (Dns.beNat (Dns.slice (spec bytes) s 16))), [], ?_, ?_⟩
  · simp only [Dns.decodeRData, show s + 16 = e by omega, expectEnd_self, Bind.bind, Except.bind,
      pure, Except.pure]
  · rw [hl]
    simp only [Dns.flatRData]
    exact (beBytes_bits _ s 16 (by omega)).symm

/-- WKS (class IN, RFC 1035 3.4.2): address, protocol, then the bit map. -/
theorem spec_wks (bytes : Slice U8) (s e : Nat) (r0 : dns_message.DataRule)
    (hnew : dns_message.DataRule.new 11#u16 1#u16 ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ =
      ok (.Ok r0)) (hse : s ≤ e) (he : e ≤ bytes.length) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] .wks s e = .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd := by
  rw [DnsRData.dataRule_new_wks] at hnew
  have hl : 5 ≤ e - s := by
    split at hnew
    · simp at hnew
    · rename_i h
      rw [UScalar.lt_equiv, mk_val (e - s) (by scalar_tac)] at h
      have h5 : (5#usize : Usize).val = 5 := rfl
      omega
  have hM : e ≤ (spec bytes).length := by rw [spec_length]; exact he
  refine ⟨.wks (Dns.bits 32 (Dns.be32 (spec bytes) s)) (Dns.bits 8 (Dns.octet (spec bytes) (s + 4)))
    (Dns.slice (spec bytes) (s + 5) (e - (s + 5))), [], ?_, ?_⟩
  · have hc : ¬ (s + 5 > e) := by omega
    simp only [Dns.decodeRData, hc, ↓reduceIte, pure, Except.pure]
  · simp only [Dns.flatRData, Dns.be32]
    rw [slice_split _ (q := s + 4) (by omega) (by omega),
      slice_split _ (p := s + 4) (q := s + 5) (by omega) (by omega),
      show s + 4 - s = 4 by omega, show s + 5 - (s + 4) = 1 by omega,
      DnsEncFlatRData.slice_one _ (by omega), beBytes_bits _ s 4 (by omega)]
    have h8 : (Dns.bits 8 (Dns.octet (spec bytes) (s + 4))).val = Dns.octet (spec bytes) (s + 4) := by
      simp only [Dns.bits]; exact Nat.mod_eq_of_lt (DnsEncFlatRData.octet_lt _ _)
    rw [h8, DnsEncFlatRData.octet_toUInt8]
    simp

/-! ## NAPTR (RFC 3403 4.1): four octets, three character-strings, one name -/

/-- `k` character-strings filling `xs`. -/
inductive CS : List U8 → Nat → Prop
  | nil : CS [] 0
  | cons (b : U8) (ys : List U8) (k : Nat) (hb : b.val ≤ ys.length) (h : CS (ys.drop b.val) k) :
      CS (b :: ys) (k + 1)

theorem mk_self (a : Usize) : a = DnsRData.mkUsize a.val :=
  UScalar.eq_of_val_eq (by rw [DnsRData.mkUsize_val _ (by scalar_tac)])

theorem names_one_ends {a : Usize} {xs : List U8} {sc : dns_message.NameScan}
    {r : dns_message.DataRule} (h : Clean (.Names 0#u8 1#u8 (.Fixed 0#u8) sc) a xs r) :
    xs = [] ∧ r = .Names 0#u8 1#u8 (.Fixed 0#u8) sc := by
  cases xs with
  | nil => exact ⟨rfl, DnsEncWalk.clean_nil_eq h⟩
  | cons b xs =>
    obtain ⟨hn, -⟩ := DnsEncWalk.clean_head h
    rw [DnsEncWalk.at_name_one] at hn; simp at hn

/-- The fixed octets of NAPTR's rule. -/
theorem naptr_skip : ∀ (n : Nat) (xs : List U8) (k : U8) (a : Usize) (r : dns_message.DataRule),
    k.val = n → Clean (.Naptr k 0#u8 0#u8) a xs r →
    (xs.length < n ∧ ∃ k', r = .Naptr k' 0#u8 0#u8) ∨
    (n ≤ xs.length ∧ ∃ a' : Usize, a'.val = a.val + n ∧ Clean (.Naptr 0#u8 0#u8 0#u8) a' (xs.drop n) r)
  | 0, xs, k, a, r, hk, h => by
    have : k = 0#u8 := UScalar.eq_of_val_eq (by simp [hk])
    subst this
    exact Or.inr ⟨by omega, a, by simp, by simpa using h⟩
  | n + 1, [], k, a, r, hk, h => Or.inl ⟨by simp, k, DnsEncWalk.clean_nil_eq h⟩
  | n + 1, b :: xs, k, a, r, hk, h => by
    obtain ⟨-, -, r1, a1, hp, ha1, h1⟩ := DnsEncWalk.clean_head h
    have hk0 : k ≠ 0#u8 := fun h0 => by subst h0; simp at hk
    rw [mk_self a, DnsEncWalk.step_fixed k b a.val hk0, ok.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    have hk1 : (core.num.U8.saturating_sub k 1#u8).val = n := by
      rw [DnsEncWalk.sat_sub_val_eq k n (by omega)]
    rcases naptr_skip n xs _ a1 r hk1 h1 with ⟨hl, k', hr⟩ | ⟨hl, a', ha', hc⟩
    · exact Or.inl ⟨by simp; omega, k', hr⟩
    · exact Or.inr ⟨by simp; omega, a', by omega, by simpa using hc⟩

/-- The character-strings of NAPTR's rule. -/
theorem naptr_strs : ∀ (xs : List U8) (l st : U8) (a : Usize) (r : dns_message.DataRule),
    Clean (.Naptr 0#u8 l st) a xs r → st.val ≤ 3 → ¬ (l = 0#u8 ∧ st = 3#u8) →
    (st = 0#u8 → l = 0#u8) →
    (∃ x y z, r = .Naptr x y z) ∨
    ((∃ sc, r = .Names 0#u8 1#u8 (.Fixed 0#u8) sc) ∧ l.val ≤ xs.length ∧
      CS (xs.drop l.val) (3 - st.val))
  | [], l, st, a, r, h, _, _, _ => Or.inl ⟨_, _, _, DnsEncWalk.clean_nil_eq h⟩
  | b :: xs, l, st, a, r, h, h3, hne, h0 => by
    obtain ⟨-, -, r1, a1, hp, ha1, h1⟩ := DnsEncWalk.clean_head h
    have ham : a.val + 1 ≤ Usize.max := by have := a1.hBounds; scalar_tac
    rw [mk_self a] at hp
    by_cases hl : l = 0#u8
    · subst hl
      have hst3 : st ≠ 3#u8 := fun hh => hne ⟨rfl, hh⟩
      have hcases : st = 0#u8 ∨ st = 1#u8 ∨ st = 2#u8 := by
        have : st.val ≠ 3 := fun hh => hst3 (UScalar.eq_of_val_eq (by simp [hh]))
        have hv : st.val = 0 ∨ st.val = 1 ∨ st.val = 2 := by omega
        rcases hv with hv | hv | hv
        · exact Or.inl (UScalar.eq_of_val_eq (by simp [hv]))
        · exact Or.inr (Or.inl (UScalar.eq_of_val_eq (by simp [hv])))
        · exact Or.inr (Or.inr (UScalar.eq_of_val_eq (by simp [hv])))
      rcases hcases with rfl | rfl | rfl
      · rw [DnsEncWalk.step_zero_len, ok.injEq, Prod.mk.injEq] at hp
        obtain ⟨-, rfl⟩ := hp
        rcases naptr_strs xs b 1#u8 a1 r h1 (by decide) (by simp) (by simp) with hr | ⟨hr, hb, hc⟩
        · exact Or.inl hr
        · exact Or.inr ⟨hr, by simp, by simpa using CS.cons b xs 2 hb hc⟩
      · rw [DnsEncWalk.step_one_len, ok.injEq, Prod.mk.injEq] at hp
        obtain ⟨-, rfl⟩ := hp
        rcases naptr_strs xs b 2#u8 a1 r h1 (by decide) (by simp) (by simp) with hr | ⟨hr, hb, hc⟩
        · exact Or.inl hr
        · exact Or.inr ⟨hr, by simp, by simpa using CS.cons b xs 1 hb hc⟩
      · by_cases hb0 : b = 0#u8
        · subst hb0
          obtain ⟨sc, hs⟩ := DnsEncWalk.step_two_zero a.val ham
          rw [hs, ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨-, rfl⟩ := hp
          obtain ⟨rfl, rfl⟩ := names_one_ends h1
          exact Or.inr ⟨⟨sc, rfl⟩, by simp, by simpa using CS.cons 0#u8 [] 0 (by simp) CS.nil⟩
        · rw [DnsEncWalk.step_two_pos b a.val hb0, ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨-, rfl⟩ := hp
          rcases naptr_strs xs b 3#u8 a1 r h1 (by decide) (fun hh => hb0 hh.1) (by simp) with
            hr | ⟨hr, hb, hc⟩
          · exact Or.inl hr
          · exact Or.inr ⟨hr, by simp, by simpa using CS.cons b xs 0 hb hc⟩
    · by_cases hst : st = 3#u8
      · subst hst
        by_cases hl1 : l = 1#u8
        · subst hl1
          obtain ⟨sc, hs⟩ := DnsEncWalk.step_body_last_one b a.val ham
          rw [hs, ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨-, rfl⟩ := hp
          obtain ⟨rfl, rfl⟩ := names_one_ends h1
          exact Or.inr ⟨⟨sc, rfl⟩, by simp, by simpa using CS.nil⟩
        · have hl2 : 2 ≤ l.val := by
            have h1' : l.val ≠ 1 := fun hh => hl1 (UScalar.eq_of_val_eq (by simp [hh]))
            have h0' : l.val ≠ 0 := fun hh => hl (UScalar.eq_of_val_eq (by simp [hh]))
            omega
          rw [DnsEncWalk.step_body_last_mid l b a.val hl2, ok.injEq, Prod.mk.injEq] at hp
          obtain ⟨-, rfl⟩ := hp
          have hv := DnsEncWalk.sat_sub_val_eq l (l.val - 1) (by omega)
          rcases naptr_strs xs _ 3#u8 a1 r h1 (by decide) (fun hh => by
              have := congrArg UScalar.val hh.1; rw [hv] at this; simp at this; omega)
              (by simp) with hr | ⟨hr, hb, hc⟩
          · exact Or.inl hr
          · rw [hv] at hb hc
            refine Or.inr ⟨hr, by simp; omega, ?_⟩
            rw [show l.val = (l.val - 1) + 1 by omega, List.drop_succ_cons]
            exact hc
      · rw [DnsEncWalk.step_body_mid l b st a.val hl hst, ok.injEq, Prod.mk.injEq] at hp
        obtain ⟨-, rfl⟩ := hp
        have hl0 : l.val ≠ 0 := fun hh => hl (UScalar.eq_of_val_eq (by simp [hh]))
        have hv := DnsEncWalk.sat_sub_val_eq l (l.val - 1) (by omega)
        rcases naptr_strs xs _ st a1 r h1 h3 (fun hh => hst hh.2) (fun hh => absurd (h0 hh) hl) with
          hr | ⟨hr, hb, hc⟩
        · exact Or.inl hr
        · rw [hv] at hb hc
          refine Or.inr ⟨hr, by simp; omega, ?_⟩
          rw [show l.val = (l.val - 1) + 1 by omega, List.drop_succ_cons]
          exact hc

/-- `k` character-strings from `p`, read by the spec, ending at `p'`. -/
def StrsAt (M : Dns.Bytes) (e : Nat) : Nat → Nat → Nat → Prop
  | 0, p, p' => p' = p
  | k + 1, p, p' => ∃ x p1, Dns.decodeCharString M e p = .ok (x, p1) ∧ StrsAt M e k p1 p'

theorem octs_drop (bytes : Slice U8) (a n k : Nat) :
    (octs bytes a n).drop k = octs bytes (a + k) (n - k) := by
  simp only [octs, List.drop_take, List.drop_drop]

theorem cs_strs (bytes : Slice U8) (e : Nat) (he : e ≤ bytes.length) :
    ∀ (k p n : Nat), CS (octs bytes p n) k → p + n ≤ e → StrsAt (spec bytes) e k p (p + n) := by
  intro k
  induction k with
  | zero =>
    intro p n h hpn
    have hnil : octs bytes p n = [] := by
      generalize octs bytes p n = l at h
      cases h; rfl
    have : n = 0 := by
      have := congrArg List.length hnil
      rw [octs_len_le bytes p n (by have : e ≤ bytes.val.length := he; omega)] at this
      simpa using this
    subst this; rfl
  | succ k ih =>
    intro p n h hpn
    have hle : e ≤ bytes.val.length := he
    cases hn : n with
    | zero => subst hn; rw [octs_nil] at h; cases h
    | succ n' =>
      subst hn
      rw [DnsEncWalk.octs_cons bytes p n' (by omega)] at h
      cases h with
      | cons _ _ _ hb hc =>
        rw [octs_len_le bytes (p + 1) n' (by omega)] at hb
        rw [octs_drop] at hc
        have hoct : Dns.octet (spec bytes) p = (bytes.val[p]'(by omega)).val := by
          rw [DnsEncWalk.octet_spec bytes p (by omega)]
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show p < bytes.val.length by omega)]
        have h2 := ih (p + 1 + (bytes.val[p]'(by omega)).val) (n' - (bytes.val[p]'(by omega)).val) hc
          (by omega)
        refine ⟨Dns.slice (spec bytes) (p + 1) (Dns.octet (spec bytes) p), _, ?_,
          by rw [show p + (n' + 1) = p + 1 + (bytes.val[p]'(by omega)).val +
          (n' - (bytes.val[p]'(by omega)).val) by omega]; exact h2⟩
        unfold Dns.decodeCharString
        rw [ite_eq_left (by rw [hoct]; omega), hoct]

theorem namesPath_le {bytes : Slice U8} {e k : Nat} {r r' : dns_message.DataRule} {p q : Nat}
    (h : NamesPath bytes e k r p q r') : p ≤ q := by
  induction h with
  | nil => exact le_refl _
  | cons k r r1 r' p p1 q n t hat hd hu htk h ih =>
    have := DnsEncFlatRData.decodeName_le hd
    omega

/-- A path whose first clean run ends at a rule of a kind that is never at a
name field and never accepts RDATA cannot be. -/
theorem stuck_walk (bytes : Slice U8) (e : Nat) (r1 : dns_message.DataRule) (p : Nat)
    (hn : dns_message.DataRule.at_name r1 = ok false)
    (hf : dns_message.DataRule.finish r1 ≠ ok (.Ok ()))
    (hpe : p = e ∨ dns_message.DataRule.at_name r1 = ok true) (k q : Nat) (r2 r3 : dns_message.DataRule)
    (hnp : NamesPath bytes e k r1 p q r2)
    (hc2 : Clean r2 ⟨BitVec.ofNat _ q⟩ (octs bytes q (e - q)) r3)
    (hfin : dns_message.DataRule.finish r3 = ok (.Ok ())) : False := by
  have hp : p = e := by
    rcases hpe with h | h
    · exact h
    · rw [hn] at h; simp at h
  subst hp
  cases hnp with
  | nil =>
    simp only [Nat.sub_self, octs_nil] at hc2
    rw [DnsEncWalk.clean_nil_eq hc2] at hfin
    exact hf hfin
  | cons _ _ _ _ _ _ _ _ _ hat => rw [hn] at hat; simp at hat

theorem naptr_finish (x y z : U8) : dns_message.DataRule.finish (.Naptr x y z) ≠ ok (.Ok ()) := by
  simp [DnsChars.dataRule_finish_eq]

/-- NAPTR's path: four octets, three character-strings, one name filling the
RDATA. -/
theorem naptr_walk (bytes : Slice U8) (s e : Nat) (hw : WalkPath bytes s e (.Naptr 4#u8 0#u8 0#u8))
    (he : e ≤ bytes.length) :
    ∃ p, s + 4 ≤ p ∧ p ≤ e ∧ StrsAt (spec bytes) e 3 (s + 4) p ∧
      ∃ ns : List Dns.Name, ns.length = 1 ∧ NamesAt bytes e p e ns := by
  obtain ⟨p, q, k, r1, r2, r3, hk, hsp, hqe, hc1, hpe, hnp, hk2, hc2, hfin⟩ := hw
  have hle : e ≤ bytes.val.length := he
  have hpq := namesPath_le hnp
  have hlen : (octs bytes s (p - s)).length = p - s := octs_len_le bytes s (p - s) (by omega)
  rcases naptr_skip 4 _ 4#u8 _ r1 rfl hc1 with ⟨-, k', hr1⟩ | ⟨hl, a', -, hc'⟩
  · subst hr1
    exact (stuck_walk bytes e _ p (by rw [DnsChars.dataRule_at_name_eq]) (naptr_finish _ _ _) hpe k q r2 r3 hnp hc2 hfin).elim
  · rcases naptr_strs _ 0#u8 0#u8 a' r1 hc' (by decide) (by decide) (by simp) with
      ⟨x, y, z, hr1⟩ | ⟨⟨sc, hr1⟩, -, hcs⟩
    · subst hr1
      exact (stuck_walk bytes e _ p (by rw [DnsChars.dataRule_at_name_eq]) (naptr_finish _ _ _) hpe k q r2 r3 hnp hc2 hfin).elim
    · subst hr1
      rw [hlen] at hl
      rw [octs_drop, octs_drop] at hcs
      have hcs' : CS (octs bytes (s + 4) (p - s - 4)) 3 := by simpa using hcs
      have hstr := cs_strs bytes e he 3 (s + 4) (p - s - 4) hcs' (by omega)
      rw [show s + 4 + (p - s - 4) = p by omega] at hstr
      obtain ⟨hkl, ns, lf', sc', hnl, hns, hlf', rfl⟩ := namesPath_names k bytes e 1#u8 _ sc p q r2 hnp
      have hk1 : k = 1 := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0
          have hlfv : lf'.val = 1 := by simp at hlf'; omega
          have hne : lf' ≠ 0#u8 := fun h => by rw [h] at hlfv; simp at hlfv
          have := hk2 (by omega)
          simp [names_at_name, hne] at this
        · simp at hkl; omega
      subst hk1
      have hlf0 : lf' = 0#u8 := UScalar.eq_of_val_eq (by simp at hlf' ⊢; omega)
      subst hlf0
      obtain ⟨tl', htf, rfl⟩ := clean_tail _ _ sc' _ r3 hc2
      obtain ⟨-, -, hfin'⟩ := names_finish _ _ _ _ hfin
      have hq := fixed_tail _ (.Fixed 0#u8) tl' 0#u8 rfl htf hfin'
      rw [octs_len_le bytes q (e - q) (by omega)] at hq
      have hqe' : q = e := by simp at hq; omega
      subst hqe'
      exact ⟨p, by omega, hpq, hstr, ns, hnl, hns⟩

theorem spec_naptr (bytes : Slice U8) (s e p : Nat) {ns : List Dns.Name}
    (hsp : s + 4 ≤ p) (hpe : p ≤ e) (hstr : StrsAt (spec bytes) e 3 (s + 4) p)
    (hl : ns.length = 1) (hns : NamesAt bytes e p e ns) (he : e ≤ bytes.length) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] .naptr s e = .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd := by
  obtain ⟨x1, p1, h1, x2, p2, h2, x3, p3, h3, rfl⟩ := hstr
  have hlay : Dns.extensionLayout (spec bytes) .naptr s e = .ok (p - s, ns.length) := by
    have hc : ¬ (s + 4 > e) := by omega
    simp only [Dns.extensionLayout, hc, ↓reduceIte, h1, h2, h3, Bind.bind, Except.bind, pure,
      Except.pure, hl]
  exact spec_ext_end bytes .naptr s e (p - s) (by simp) hlay (by omega)
    (by rw [show s + (p - s) = p by omega]; exact hns) he

/-- A6's path (class IN, RFC 2874 3.1.1): the prefix length, then the
address suffix, then the prefix name unless the prefix length is 0. -/
theorem a6_walk (bytes : Slice U8) (s e : Nat) (hw : WalkPath bytes s e .A6)
    (he : e ≤ bytes.length) (hmax : bytes.length + 32 ≤ Usize.max) :
    s < e ∧ Dns.octet (spec bytes) s ≤ 128 ∧
      s + 1 + (16 - Dns.octet (spec bytes) s / 8) ≤ e ∧
      ∃ ns : List Dns.Name, ns.length = (if Dns.octet (spec bytes) s = 0 then 0 else 1) ∧
        NamesAt bytes e (s + 1 + (16 - Dns.octet (spec bytes) s / 8)) e ns := by
  obtain ⟨p, q, k, r1, r2, r3, hk, hsp, hqe, hc1, hpe, hnp, hk2, hc2, hfin⟩ := hw
  have hle : e ≤ bytes.val.length := he
  have hpq := namesPath_le hnp
  have ha6f : dns_message.DataRule.finish .A6 ≠ ok (.Ok ()) := by simp [DnsChars.dataRule_finish_eq]
  by_cases hps : p = s
  · subst hps
    simp only [Nat.sub_self, octs_nil] at hc1
    rw [DnsEncWalk.clean_nil_eq hc1] at hpe hnp
    exact (stuck_walk bytes e _ p (by rw [DnsChars.dataRule_at_name_eq]) ha6f hpe k q r2 r3 hnp hc2 hfin).elim
  have hsl : s < bytes.val.length := by omega
  rw [show p - s = (p - s - 1) + 1 by omega, DnsEncWalk.octs_cons bytes s _ hsl] at hc1
  obtain ⟨-, -, r', a1, hp, ha1, hc1'⟩ := DnsEncWalk.clean_head hc1
  set b0 := bytes.val[s]'hsl with hb0
  have hoct : Dns.octet (spec bytes) s = b0.val := by
    rw [DnsEncWalk.octet_spec bytes s hsl]
    simp [hb0, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hsl]
  have hsv : (⟨BitVec.ofNat _ s⟩ : Usize).val = s := mk_val s (by scalar_tac)
  have hb128 : b0.val ≤ 128 := by
    by_contra hc
    have hgt : b0 > 128#u8 := by
      simp only [GT.gt, UScalar.lt_equiv, show (128#u8 : U8).val = 128 from rfl]; omega
    simp [DnsChars.dataRule_plain_byte_eq, DnsChars.dataRule_a6_byte_eq, hgt] at hp
  obtain ⟨sf, hsf, sc, hst⟩ := DnsEncWalk.step_a6 b0 s hb128 (by scalar_tac)
  rw [show (⟨BitVec.ofNat _ s⟩ : Usize) = DnsRData.mkUsize s from rfl, hst, ok.injEq,
    Prod.mk.injEq] at hp
  obtain ⟨-, rfl⟩ := hp
  have ha1' : a1 = ⟨BitVec.ofNat _ (s + 1)⟩ := DnsEncWalk.rd_usize_eq (by scalar_tac) (by omega)
  subst ha1'
  have hw' : WalkPath bytes (s + 1) e (.Names sf (if b0 = 0#u8 then 0#u8 else 1#u8) (.Fixed 0#u8) sc) :=
    ⟨p, q, k, r1, r2, r3, hk, by omega, hqe,
      by rw [show p - (s + 1) = p - s - 1 by omega]; exact hc1', hpe, hnp, hk2, hc2, hfin⟩
  obtain ⟨hsk, q', ns, hl, hns, hq'e, tl', htf, hfin'⟩ := names_walk bytes (s + 1) e sf _ _ sc
    (by split <;> simp) he hw'
  have hq := fixed_tail _ (.Fixed 0#u8) tl' 0#u8 rfl htf hfin'
  rw [octs_len_le bytes q' (e - q') (by omega)] at hq
  have hq'' : q' = e := by simp at hq; omega
  subst hq''
  refine ⟨by omega, by omega, by rw [hoct, ← hsf]; omega, ns, ?_, by rw [hoct, ← hsf]; exact hns⟩
  rw [hl, hoct]
  by_cases h0 : b0 = 0#u8
  · simp [h0]
  · have : b0.val ≠ 0 := fun hh => h0 (UScalar.eq_of_val_eq (by simp [hh]))
    simp [h0, this]

theorem spec_a6 (bytes : Slice U8) (s e : Nat) (hw : WalkPath bytes s e .A6)
    (he : e ≤ bytes.length) (hmax : bytes.length + 32 ≤ Usize.max) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] .a6 s e = .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd := by
  obtain ⟨hse, h128, hsk, ns, hl, hns⟩ := a6_walk bytes s e hw he hmax
  have hlay : Dns.extensionLayout (spec bytes) .a6 s e =
      .ok (1 + (16 - Dns.octet (spec bytes) s / 8), ns.length) := by
    have hc : ¬ (s = e ∨ Dns.octet (spec bytes) s > 128) := by omega
    simp only [Dns.extensionLayout, hc, ↓reduceIte, pure, Except.pure, hl]
    congr 3
    omega
  exact spec_ext_end bytes .a6 s e (1 + (16 - Dns.octet (spec bytes) s / 8)) (by simp) hlay
    (by omega) (by
      rw [show s + (1 + (16 - Dns.octet (spec bytes) s / 8)) =
        s + 1 + (16 - Dns.octet (spec bytes) s / 8) by omega]
      exact hns) he

theorem u16_eq {k : U16} {n : Nat} (h : k.val = n) (m : U16) (hm : m.val = n) : k = m :=
  UScalar.eq_of_val_eq (h.trans hm.symm)

/-- **The encoder's pass, read backwards.** When the pass over RDATA `[s, e)`
(`rdata_check`, `rdata_walk`) takes a `WalkPath` under the rule
`DataRule::new` gives for TYPE `kind` and CLASS `cls`, the RFC spec reads
the RDATA (`Dns.decodeRData`, the sender profile, no table) and its octets
are what it reads written in full (`Dns.flatRData`). -/
theorem walkPath_decode (kind cls : U16) (bytes : Slice U8) (s e : Nat) (r0 : dns_message.DataRule)
    (hnew : dns_message.DataRule.new kind cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ =
      ok (.Ok r0))
    (hw : WalkPath bytes s e r0) (hse : s ≤ e) (he : e ≤ bytes.length)
    (hmax : bytes.length + 32 ≤ Usize.max) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] (Dns.rdataFormat kind.val cls.val) s e =
        .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd := by
  cases hf : Dns.rdataFormat kind.val cls.val with
  | null => exact spec_null bytes s e
  | unknown => exact spec_unknown bytes s e
  | a =>
    have hk := fk_a _ _ hf
    obtain rfl : kind = 1#u16 := u16_eq hk.1 _ rfl
    obtain rfl : cls = 1#u16 := u16_eq hk.2 _ rfl
    exact spec_a bytes s e r0 hnew hse he
  | aaaa =>
    have hk := fk_aaaa _ _ hf
    obtain rfl : kind = 28#u16 := u16_eq hk.1 _ rfl
    obtain rfl : cls = 1#u16 := u16_eq hk.2 _ rfl
    exact spec_aaaa bytes s e r0 hnew hse he
  | wks =>
    have hk := fk_wks _ _ hf
    obtain rfl : kind = 11#u16 := u16_eq hk.1 _ rfl
    obtain rfl : cls = 1#u16 := u16_eq hk.2 _ rfl
    exact spec_wks bytes s e r0 hnew hse he
  | txt =>
    have hk := fk_txt _ _ hf
    obtain rfl : kind = 16#u16 := u16_eq hk _ rfl
    have := spec_chars 16#u16 cls bytes s e r0 (Or.inl rfl) hnew hw hse he hmax
    rwa [hf] at this
  | hinfo =>
    have hk := fk_hinfo _ _ hf
    obtain rfl : kind = 13#u16 := u16_eq hk _ rfl
    have := spec_chars 13#u16 cls bytes s e r0 (Or.inr rfl) hnew hw hse he hmax
    rwa [hf] at this
  | naptr =>
    have hk := fk_naptr _ _ hf
    obtain rfl : kind = 35#u16 := u16_eq hk _ rfl
    rw [DnsRData.dataRule_new_naptr, ok.injEq, core.result.Result.Ok.injEq] at hnew
    subst hnew
    obtain ⟨p, hsp, hpe, hstr, ns, hl, hns⟩ := naptr_walk bytes s e hw he
    exact spec_naptr bytes s e p hsp hpe hstr hl hns he
  | a6 =>
    have hk := fk_a6 _ _ hf
    obtain rfl : kind = 38#u16 := u16_eq hk.1 _ rfl
    obtain rfl : cls = 1#u16 := u16_eq hk.2 _ rfl
    rw [DnsRData.dataRule_new_a6, ok.injEq, core.result.Result.Ok.injEq] at hnew
    subst hnew
    exact spec_a6 bytes s e hw he hmax
  | ns =>
    have hk := fk_ns _ _ hf
    obtain rfl : kind = 2#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      0#u8 1#u8 (.Fixed 0#u8) .Allowed (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    have hq := fixed_end bytes q e 0#u8 tr tl' htr htf hfin hqe he
    have hqe' : q = e := by simp at hq; omega
    rw [hqe'] at hns
    exact spec_oneName bytes s e .ns .ns (fun _ _ => rfl) (fun _ => rfl) (by simpa using hns)
      (by simpa using hl) he hse
  | md =>
    have hk := fk_md _ _ hf
    obtain rfl : kind = 3#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      0#u8 1#u8 (.Fixed 0#u8) .Allowed (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    have hq := fixed_end bytes q e 0#u8 tr tl' htr htf hfin hqe he
    have hqe' : q = e := by simp at hq; omega
    rw [hqe'] at hns
    exact spec_oneName bytes s e .md .md (fun _ _ => rfl) (fun _ => rfl) (by simpa using hns)
      (by simpa using hl) he hse
  | mf =>
    have hk := fk_mf _ _ hf
    obtain rfl : kind = 4#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      0#u8 1#u8 (.Fixed 0#u8) .Allowed (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    have hq := fixed_end bytes q e 0#u8 tr tl' htr htf hfin hqe he
    have hqe' : q = e := by simp at hq; omega
    rw [hqe'] at hns
    exact spec_oneName bytes s e .mf .mf (fun _ _ => rfl) (fun _ => rfl) (by simpa using hns)
      (by simpa using hl) he hse
  | cname =>
    have hk := fk_cname _ _ hf
    obtain rfl : kind = 5#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      0#u8 1#u8 (.Fixed 0#u8) .Allowed (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    have hq := fixed_end bytes q e 0#u8 tr tl' htr htf hfin hqe he
    have hqe' : q = e := by simp at hq; omega
    rw [hqe'] at hns
    exact spec_oneName bytes s e .cname .cname (fun _ _ => rfl) (fun _ => rfl) (by simpa using hns)
      (by simpa using hl) he hse
  | mb =>
    have hk := fk_mb _ _ hf
    obtain rfl : kind = 7#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      0#u8 1#u8 (.Fixed 0#u8) .Allowed (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    have hq := fixed_end bytes q e 0#u8 tr tl' htr htf hfin hqe he
    have hqe' : q = e := by simp at hq; omega
    rw [hqe'] at hns
    exact spec_oneName bytes s e .mb .mb (fun _ _ => rfl) (fun _ => rfl) (by simpa using hns)
      (by simpa using hl) he hse
  | mg =>
    have hk := fk_mg _ _ hf
    obtain rfl : kind = 8#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      0#u8 1#u8 (.Fixed 0#u8) .Allowed (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    have hq := fixed_end bytes q e 0#u8 tr tl' htr htf hfin hqe he
    have hqe' : q = e := by simp at hq; omega
    rw [hqe'] at hns
    exact spec_oneName bytes s e .mg .mg (fun _ _ => rfl) (fun _ => rfl) (by simpa using hns)
      (by simpa using hl) he hse
  | mr =>
    have hk := fk_mr _ _ hf
    obtain rfl : kind = 9#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      0#u8 1#u8 (.Fixed 0#u8) .Allowed (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    have hq := fixed_end bytes q e 0#u8 tr tl' htr htf hfin hqe he
    have hqe' : q = e := by simp at hq; omega
    rw [hqe'] at hns
    exact spec_oneName bytes s e .mr .mr (fun _ _ => rfl) (fun _ => rfl) (by simpa using hns)
      (by simpa using hl) he hse
  | ptr =>
    have hk := fk_ptr _ _ hf
    obtain rfl : kind = 12#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      0#u8 1#u8 (.Fixed 0#u8) .Allowed (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    have hq := fixed_end bytes q e 0#u8 tr tl' htr htf hfin hqe he
    have hqe' : q = e := by simp at hq; omega
    rw [hqe'] at hns
    exact spec_oneName bytes s e .ptr .ptr (fun _ _ => rfl) (fun _ => rfl) (by simpa using hns)
      (by simpa using hl) he hse
  | soa =>
    have hk := fk_soa _ _ hf
    obtain rfl : kind = 6#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      0#u8 2#u8 (.Fixed 20#u8) .Allowed (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    have hq := fixed_end bytes q e 20#u8 tr tl' htr htf hfin hqe he
    exact spec_soa bytes s e q (by simpa using hns) (by simpa using hl) (by simpa using hq) he hse
  | minfo =>
    have hk := fk_minfo _ _ hf
    obtain rfl : kind = 14#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      0#u8 2#u8 (.Fixed 0#u8) .Allowed (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    have hq := fixed_end bytes q e 0#u8 tr tl' htr htf hfin hqe he
    have hqe' : q = e := by simp at hq; omega
    rw [hqe'] at hns
    exact spec_minfo bytes s e (by simpa using hns) (by simpa using hl) he hse
  | mx =>
    have hk := fk_mx _ _ hf
    obtain rfl : kind = 15#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      2#u8 1#u8 (.Fixed 0#u8) .Allowed (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    have hq := fixed_end bytes q e 0#u8 tr tl' htr htf hfin hqe he
    have hqe' : q = e := by simp at hq; omega
    rw [hqe'] at hns
    exact spec_mx bytes s e (by simpa using hns) (by simpa using hl) he (by simpa using hsk)
  | rp =>
    have hk := fk_rp _ _ hf
    obtain rfl : kind = 17#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      0#u8 2#u8 (.Fixed 0#u8) .Allowed (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    have hq := fixed_end bytes q e 0#u8 tr tl' htr htf hfin hqe he
    have hqe' : q = e := by simp at hq; omega
    rw [hqe'] at hns
    exact spec_ext_end bytes .rp s e 0 (by simp) (by rw [hl]; rfl) (by simpa using hsk)
      (by simpa using hns) he
  | afsdb =>
    have hk := fk_afsdb _ _ hf
    obtain rfl : kind = 18#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      2#u8 1#u8 (.Fixed 0#u8) .Allowed (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    have hq := fixed_end bytes q e 0#u8 tr tl' htr htf hfin hqe he
    have hqe' : q = e := by simp at hq; omega
    rw [hqe'] at hns
    exact spec_ext_end bytes .afsdb s e 2 (by simp) (by rw [hl]; rfl) (by simpa using hsk)
      (by simpa using hns) he
  | rt =>
    have hk := fk_rt _ _ hf
    obtain rfl : kind = 21#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      2#u8 1#u8 (.Fixed 0#u8) .Allowed (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    have hq := fixed_end bytes q e 0#u8 tr tl' htr htf hfin hqe he
    have hqe' : q = e := by simp at hq; omega
    rw [hqe'] at hns
    exact spec_ext_end bytes .rt s e 2 (by simp) (by rw [hl]; rfl) (by simpa using hsk)
      (by simpa using hns) he
  | px =>
    have hk := fk_px _ _ hf
    obtain rfl : kind = 26#u16 := u16_eq hk.1 _ rfl
    obtain rfl : cls = 1#u16 := u16_eq hk.2 _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ _ bytes s e r0
      2#u8 2#u8 (.Fixed 0#u8) .Allowed (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    have hq := fixed_end bytes q e 0#u8 tr tl' htr htf hfin hqe he
    have hqe' : q = e := by simp at hq; omega
    rw [hqe'] at hns
    exact spec_ext_end bytes .px s e 2 (by simp) (by rw [hl]; rfl) (by simpa using hsk)
      (by simpa using hns) he
  | srv =>
    have hk := fk_srv _ _ hf
    obtain rfl : kind = 33#u16 := u16_eq hk.1 _ rfl
    obtain rfl : cls = 1#u16 := u16_eq hk.2 _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ _ bytes s e r0
      6#u8 1#u8 (.Fixed 0#u8) .Allowed (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    have hq := fixed_end bytes q e 0#u8 tr tl' htr htf hfin hqe he
    have hqe' : q = e := by simp at hq; omega
    rw [hqe'] at hns
    exact spec_ext_end bytes .srv s e 6 (by simp) (by rw [hl]; rfl) (by simpa using hsk)
      (by simpa using hns) he
  | kx =>
    have hk := fk_kx _ _ hf
    obtain rfl : kind = 36#u16 := u16_eq hk.1 _ rfl
    obtain rfl : cls = 1#u16 := u16_eq hk.2 _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ _ bytes s e r0
      2#u8 1#u8 (.Fixed 0#u8) .Refused (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    have hq := fixed_end bytes q e 0#u8 tr tl' htr htf hfin hqe he
    have hqe' : q = e := by simp at hq; omega
    rw [hqe'] at hns
    exact spec_ext_end bytes .kx s e 2 (by simp) (by rw [hl]; rfl) (by simpa using hsk)
      (by simpa using hns) he
  | dname =>
    have hk := fk_dname _ _ hf
    obtain rfl : kind = 39#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      0#u8 1#u8 (.Fixed 0#u8) .Refused (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    have hq := fixed_end bytes q e 0#u8 tr tl' htr htf hfin hqe he
    have hqe' : q = e := by simp at hq; omega
    rw [hqe'] at hns
    exact spec_ext_end bytes .dname s e 0 (by simp) (by rw [hl]; rfl) (by simpa using hsk)
      (by simpa using hns) he
  | sig =>
    have hk := fk_sig _ _ hf
    obtain rfl : kind = 24#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      18#u8 1#u8 .Rest .Allowed (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    exact spec_ext_rest bytes .sig s e 18 q (by simp) (by rw [hl]; rfl) (by simpa using hsk)
      (by simpa using hns) he
  | rrsig =>
    have hk := fk_rrsig _ _ hf
    obtain rfl : kind = 46#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      18#u8 1#u8 .Rest .Refused (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    exact spec_ext_rest bytes .rrsig s e 18 q (by simp) (by rw [hl]; rfl) (by simpa using hsk)
      (by simpa using hns) he
  | key =>
    rcases fk_key _ _ hf with hk | hk | hk
    · obtain rfl : kind = 25#u16 := u16_eq hk _ rfl
      obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
        4#u8 0#u8 .Rest .Refused (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
      exact spec_ext_rest bytes .key s e 4 q (by simp) (by rw [hl]; rfl) (by simpa using hsk)
        (by simpa using hns) he
    · obtain rfl : kind = 48#u16 := u16_eq hk _ rfl
      obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
        4#u8 0#u8 .Rest .Refused (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
      exact spec_ext_rest bytes .key s e 4 q (by simp) (by rw [hl]; rfl) (by simpa using hsk)
        (by simpa using hns) he
    · obtain rfl : kind = 60#u16 := u16_eq hk _ rfl
      obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
        4#u8 0#u8 .Rest .Refused (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
      exact spec_ext_rest bytes .key s e 4 q (by simp) (by rw [hl]; rfl) (by simpa using hsk)
        (by simpa using hns) he
  | ds =>
    rcases fk_ds _ _ hf with hk | hk
    · obtain rfl : kind = 43#u16 := u16_eq hk _ rfl
      obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
        4#u8 0#u8 .Rest .Refused (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
      exact spec_ext_rest bytes .ds s e 4 q (by simp) (by rw [hl]; rfl) (by simpa using hsk)
        (by simpa using hns) he
    · obtain rfl : kind = 59#u16 := u16_eq hk _ rfl
      obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
        4#u8 0#u8 .Rest .Refused (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
      exact spec_ext_rest bytes .ds s e 4 q (by simp) (by rw [hl]; rfl) (by simpa using hsk)
        (by simpa using hns) he
  | nxt =>
    have hk := fk_nxt _ _ hf
    obtain rfl : kind = 30#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      0#u8 1#u8 .Nxt .Allowed (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    obtain rfl : tr = .Nxt ⟨0#u16, 0#u8, 0#u8, 0#u8⟩ := by
      simpa [DnsTail.tailRule_new_eq] using htr.symm
    obtain ⟨hne, hbits⟩ := tail_nxt bytes q e tl' htf hfin hqe he
    exact spec_ext_nxt bytes s e q (by rw [hl]; rfl) hse (by simpa using hns) he hne hbits
  | nsec =>
    have hk := fk_nsec _ _ hf
    obtain rfl : kind = 47#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      0#u8 1#u8 .Bitmaps .Refused (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
    obtain ⟨hne, hbm⟩ := tail_nsec bytes q e tl' tr htr htf hfin hqe he
    exact spec_ext_nsec bytes s e q (by rw [hl]; rfl) hse (by simpa using hns) he hne hbm
  | svcb =>
    have hk := fk_svcb _ _ hf
    obtain rfl : cls = 1#u16 := u16_eq hk.2 _ rfl
    rcases hk.1 with hk1 | hk1
    · obtain rfl : kind = 64#u16 := u16_eq hk1 _ rfl
      obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ _ bytes s e r0
        2#u8 1#u8 .SvcParams .Refused (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
      have hsv := tail_svcb bytes q e tl' tr htr htf hfin hqe he
      exact spec_ext_svcb bytes s e q (by rw [hl]; rfl) (by simpa using hsk) (by simpa using hns) he hsv
    · obtain rfl : kind = 65#u16 := u16_eq hk1 _ rfl
      obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ _ bytes s e r0
        2#u8 1#u8 .SvcParams .Refused (by decide) (by rw [DnsChars.rdata_layout_eq]; simp (config := { decide := true }) [DnsChars.rdataLayoutSpec]) hnew hw (by decide) he
      have hsv := tail_svcb bytes q e tl' tr htr htf hfin hqe he
      exact spec_ext_svcb bytes s e q (by rw [hl]; rfl) (by simpa using hsk) (by simpa using hns) he hsv
  | tsig =>
    have hk := fk_tsig _ _ hf
    obtain rfl : kind = 250#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      0#u8 1#u8 .Tsig .Refused (by decide) (DnsRData.rdata_layout_250 cls) hnew hw (by decide) he
    obtain rfl : tr = .Tsig ⟨.Head, 0#u8, 0#u16⟩ := by
      simpa [DnsTail.tailRule_new_eq] using htr.symm
    obtain ⟨h1, h2, h3⟩ := tail_tsig bytes q e tl' htf hfin hqe he
    exact spec_ext_tsig bytes s e q (by rw [hl]; rfl) hse (by simpa using hns) he h1 h2 h3
  | caa =>
    have hk := fk_caa _ _ hf
    obtain rfl : kind = 257#u16 := u16_eq hk _ rfl
    obtain ⟨tr, htr, hsk, q, ns, hl, hns, hqe, tl', htf, hfin⟩ := names_case _ cls bytes s e r0
      0#u8 0#u8 .Caa .Refused (by decide) (DnsRData.rdata_layout_257 cls) hnew hw (by decide) he
    obtain rfl : tr = .Caa ⟨0#u8, 0#u8⟩ := by
      simpa [DnsTail.tailRule_new_eq] using htr.symm
    have hns0 : ns = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst hns0
    have hqs : q = s := by simpa using namesAt_nil hns
    rw [hqs] at htf
    exact spec_caa bytes s e tl' htf hfin hse he

end DnsEncBack
