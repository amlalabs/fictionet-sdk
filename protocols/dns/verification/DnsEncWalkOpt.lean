import DnsEncWalkDefs
import DnsRData
import DnsTail
import DnsFraming

/-! # The encoder's pass over OPT RDATA

OPT RDATA is a run of EDNS options, each a code, a length and that many
octets (RFC 6891 6.1.2), as the RFC spec reads it with `Dns.decodeOptions`.
`DataRule::new` gives the `Options` rule for TYPE 41, which takes such a
run as clean octets and accepts at its end. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncWalk

/-- The offset `n` as `WalkPath` builds it. -/
theorem off_val (n : Nat) (h : n ≤ Usize.max) : (⟨BitVec.ofNat _ n⟩ : Usize).val = n :=
  DnsRData.mkUsize_val n h

theorem off_succ (p : Nat) (h : p + 1 ≤ Usize.max) :
    (⟨BitVec.ofNat _ (p + 1)⟩ : Usize).val = (⟨BitVec.ofNat _ p⟩ : Usize).val + 1 := by
  rw [off_val (p + 1) h, off_val p (by omega)]

theorem at_name_opt (h : U8) (l lft : U16) :
    dns_message.DataRule.at_name (.Options h l lft) = ok false := by
  simp [dns_message.DataRule.at_name]

/-- Clean runs concatenate, the second starting where the first ends. -/
theorem clean_append_opt {r : dns_message.DataRule} {a : Usize} {xs : List U8}
    {r1 : dns_message.DataRule} (h1 : Clean r a xs r1) :
    ∀ {b : Usize} {ys : List U8} {r2 : dns_message.DataRule}, Clean r1 b ys r2 →
      b.val = a.val + xs.length → Clean r a (xs ++ ys) r2 := by
  induction h1 with
  | nil r a =>
    intro b ys r2 h2 hb
    have hab : b = a := UScalar.eq_of_val_eq (by simpa using hb)
    subst hab
    simpa using h2
  | cons r a a1 c xs r1 r' hnf hn hp ha h ih =>
    intro b ys r2 h2 hb
    exact Clean.cons r a a1 c (xs ++ ys) r1 r2 hnf hn hp ha (ih h2 (by simp at hb; omega))

/-- The octets of `bytes` from `p`, `n` of them. -/
theorem octs_zero_opt (bytes : Slice U8) (p : Nat) : octs bytes p 0 = [] := by
  simp [octs]

theorem octs_add_opt (bytes : Slice U8) (p n m : Nat) :
    octs bytes p (n + m) = octs bytes p n ++ octs bytes (p + n) m := by
  simp [octs, List.take_add, List.drop_drop, Nat.add_comm]

theorem octs_succ (bytes : Slice U8) (p m n : Nat) (hm : m = n + 1) (h : p < bytes.val.length) :
    octs bytes p m = bytes.val[p]! :: octs bytes (p + 1) n := by
  subst hm
  have hx : bytes.val[p]! = bytes.val[p] := getElem!_pos bytes.val p h
  rw [hx]
  unfold octs
  rw [List.drop_eq_getElem_cons h, List.take_succ_cons]

theorem octs_length_opt (bytes : Slice U8) (p n : Nat) (h : p + n ≤ bytes.val.length) :
    (octs bytes p n).length = n := by
  unfold octs
  simp only [List.length_take, List.length_drop]
  omega

/-! ## Per-octet steps of `DataRule::plain_byte` on `Options` -/

theorem byte_code_high (l lft : U16) (o : Usize) (x : U8) :
    dns_message.DataRule.plain_byte (.Options 0#u8 l lft) x o =
      ok (.Ok (), .Options 1#u8 l lft) := by
  have h01 : (0#u8 : U8) + 1#u8 = ok 1#u8 := DnsRData.u8_add_ok 0#u8 1#u8 1#u8 rfl
  simp [dns_message.DataRule.plain_byte, h01]

theorem byte_code_low (l lft : U16) (o : Usize) (x : U8) :
    dns_message.DataRule.plain_byte (.Options 1#u8 l lft) x o =
      ok (.Ok (), .Options 2#u8 l lft) := by
  have h12 : (1#u8 : U8) + 1#u8 = ok 2#u8 := DnsRData.u8_add_ok 1#u8 1#u8 2#u8 rfl
  simp [dns_message.DataRule.plain_byte, h12]

theorem byte_length_high (l lft : U16) (o : Usize) (x : U8) (z : U16)
    (hz : (core.convert.num.FromU16U8.from x) <<< 8#i32 = ok z) :
    dns_message.DataRule.plain_byte (.Options 2#u8 l lft) x o =
      ok (.Ok (), .Options 3#u8 z lft) := by
  have h23 : (2#u8 : U8) + 1#u8 = ok 3#u8 := DnsRData.u8_add_ok 2#u8 1#u8 3#u8 rfl
  simp [dns_message.DataRule.plain_byte, lift, hz, h23]

theorem byte_length_low (z lft : U16) (o : Usize) (x : U8) (olen : U16)
    (ho : z ||| core.convert.num.FromU16U8.from x = olen) :
    dns_message.DataRule.plain_byte (.Options 3#u8 z lft) x o =
      ok (.Ok (), .Options (if olen = 0#u16 then 0#u8 else 4#u8) olen olen) := by
  have h34 : (3#u8 : U8) + 1#u8 = ok 4#u8 := DnsRData.u8_add_ok 3#u8 1#u8 4#u8 rfl
  subst ho
  by_cases h0 : z ||| core.convert.num.FromU16U8.from x = 0#u16
  · simp [dns_message.DataRule.plain_byte, lift, h34, h0]
  · simp [dns_message.DataRule.plain_byte, lift, h34, h0]

theorem byte_data_end (L m : U16) (o : Usize) (b : U8) (hm : m.val = 1) :
    dns_message.DataRule.plain_byte (.Options 4#u8 L m) b o =
      ok (.Ok (), .Options 0#u8 L (core.num.U16.saturating_sub m 1#u16)) := by
  have hz : core.num.U16.saturating_sub m 1#u16 = 0#u16 :=
    UScalar.eq_of_val_eq (by rw [DnsTail.u16_sat_sub_val]; simp [hm])
  simp [dns_message.DataRule.plain_byte, lift, hz]

theorem byte_data_mid (L m : U16) (o : Usize) (b : U8) (hm : 2 ≤ m.val) :
    dns_message.DataRule.plain_byte (.Options 4#u8 L m) b o =
      ok (.Ok (), .Options 4#u8 L (core.num.U16.saturating_sub m 1#u16)) := by
  have hne : core.num.U16.saturating_sub m 1#u16 ≠ 0#u16 := by
    intro h
    have hv := congrArg UScalar.val h
    rw [DnsTail.u16_sat_sub_val] at hv
    simp at hv
    omega
  simp [dns_message.DataRule.plain_byte, lift, hne]

/-! ## The option data run and the option header -/

/-- A run of option data: `m` octets left in an option of length `L`. -/
theorem data_clean (L : U16) : ∀ (D : List U8) (m : U16) (p : Nat),
    D.length = m.val → 0 < D.length → p + D.length ≤ Usize.max →
    ∃ lft' : U16, Clean (.Options 4#u8 L m) (⟨BitVec.ofNat _ p⟩ : Usize) D
      (.Options 0#u8 L lft') := by
  intro D
  induction D with
  | nil => intro m p hm h0 _; simp at h0
  | cons b D ih =>
    intro m p hm hpos hmax
    cases D with
    | nil =>
      have hm1 : m.val = 1 := by simpa using hm.symm
      refine ⟨core.num.U16.saturating_sub m 1#u16, ?_⟩
      exact Clean.cons _ _ _ b [] _ _ (fun e h => by cases h) (at_name_opt _ _ _)
        (byte_data_end L m _ b hm1) (off_succ p (by simp at hmax; omega)) (Clean.nil _ _)
    | cons c D' =>
      have hm2 : 2 ≤ m.val := by simp at hm; omega
      obtain ⟨lft', h'⟩ := ih (core.num.U16.saturating_sub m 1#u16) (p + 1)
        (by rw [DnsTail.u16_sat_sub_val]; simp at hm ⊢; omega) (by simp)
        (by simp at hmax ⊢; omega)
      exact ⟨lft', Clean.cons _ _ _ b (c :: D') _ _ (fun e h => by cases h)
        (at_name_opt _ _ _) (byte_data_mid L m _ b hm2) (off_succ p (by simp at hmax; omega)) h'⟩

/-- The four header octets of an option and its data: the code, the length
(high octet `x2`, low `x3`) and `D`, the data, which is that long. -/
theorem hdr_clean (l lft : U16) (p : Nat) (x0 x1 x2 x3 : U8) (D : List U8)
    (hD : D.length = 256 * x2.val + x3.val) (hmax : p + 4 + D.length ≤ Usize.max) :
    ∃ olen : U16, olen.val = 256 * x2.val + x3.val ∧ ∃ lft' : U16,
      Clean (.Options 0#u8 l lft) (⟨BitVec.ofNat _ p⟩ : Usize) (x0 :: x1 :: x2 :: x3 :: D)
        (.Options 0#u8 olen lft') := by
  obtain ⟨z, hz, hzv⟩ := DnsRData.u8_shift8 x2
  obtain ⟨olen, ho⟩ : ∃ olen : U16, z ||| core.convert.num.FromU16U8.from x3 = olen :=
    ⟨_, rfl⟩
  have hol : olen.val = 256 * x2.val + x3.val := by
    rw [← ho, DnsTail.or_low z x3 x2.val hzv]
    omega
  refine ⟨olen, hol, ?_⟩
  have c0 := byte_code_high l lft (⟨BitVec.ofNat _ p⟩ : Usize) x0
  have c1 := byte_code_low l lft (⟨BitVec.ofNat _ (p + 1)⟩ : Usize) x1
  have c2 := byte_length_high l lft (⟨BitVec.ofNat _ (p + 2)⟩ : Usize) x2 z hz
  have c3 := byte_length_low z lft (⟨BitVec.ofNat _ (p + 3)⟩ : Usize) x3 olen ho
  have ha1 := off_succ p (by omega)
  have ha2 := off_succ (p + 1) (by omega)
  have ha3 := off_succ (p + 2) (by omega)
  have ha4 := off_succ (p + 3) (by omega)
  by_cases h0 : olen = 0#u16
  · have c3' : dns_message.DataRule.plain_byte (.Options 3#u8 z lft) x3
        (⟨BitVec.ofNat _ (p + 3)⟩ : Usize) = ok (.Ok (), .Options 0#u8 olen olen) := by
      rw [c3]; simp [h0]
    have h00 : olen.val = 0 := by rw [h0]; rfl
    have hD0 : D = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hD0
    exact ⟨olen, Clean.cons _ _ _ x0 _ _ _ (fun e h => by cases h) (at_name_opt _ _ _) c0 ha1
      (Clean.cons _ _ _ x1 _ _ _ (fun e h => by cases h) (at_name_opt _ _ _) c1 ha2
        (Clean.cons _ _ _ x2 _ _ _ (fun e h => by cases h) (at_name_opt _ _ _) c2 ha3
          (Clean.cons _ _ _ x3 _ _ _ (fun e h => by cases h) (at_name_opt _ _ _) c3' ha4
            (Clean.nil _ _))))⟩
  · have c3' : dns_message.DataRule.plain_byte (.Options 3#u8 z lft) x3
        (⟨BitVec.ofNat _ (p + 3)⟩ : Usize) = ok (.Ok (), .Options 4#u8 olen olen) := by
      rw [c3]; simp [h0]
    have hpos : 0 < D.length := by
      have hne : olen.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      omega
    obtain ⟨lft', hdat⟩ := data_clean olen D olen (p + 4) (by omega) hpos (by omega)
    exact ⟨lft', Clean.cons _ _ _ x0 _ _ _ (fun e h => by cases h) (at_name_opt _ _ _) c0 ha1
      (Clean.cons _ _ _ x1 _ _ _ (fun e h => by cases h) (at_name_opt _ _ _) c1 ha2
        (Clean.cons _ _ _ x2 _ _ _ (fun e h => by cases h) (at_name_opt _ _ _) c2 ha3
          (Clean.cons _ _ _ x3 _ _ _ (fun e h => by cases h) (at_name_opt _ _ _) c3' ha4
            hdat)))⟩

/-! ## The options run -/

/-- An option run from `p` to `e` (`e = p + n`), read by `decodeOptions`, is
clean from any state at the head of an option, and ends at the head of one. -/
theorem opts_clean (bytes : Slice U8) (hlen : bytes.val.length + 65600 ≤ Usize.max) (n : Nat) :
    ∀ (p e : Nat) (os : List Dns.EdnsOption), e = p + n → e ≤ bytes.val.length →
      Dns.decodeOptions (spec bytes) e p = .ok os → ∀ l lft : U16, ∃ x y : U16,
      Clean (.Options 0#u8 l lft) (⟨BitVec.ofNat _ p⟩ : Usize) (octs bytes p n)
        (.Options 0#u8 x y) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p e os he hle hd l lft
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨l, lft, by rw [octs_zero_opt]; exact Clean.nil _ _⟩
  · have hpe : p < e := by omega
    rw [Dns.decodeOptions] at hd
    simp only [hpe, ↓reduceDIte] at hd
    split at hd
    · rename_i hcond
      split at hd
      · rename_i rest hrest
        obtain ⟨L, hL⟩ : ∃ L, Dns.be16 (spec bytes) (p + 2) = L := ⟨_, rfl⟩
        rw [hL] at hcond hrest
        have hbe : L = (bytes.val[p + 2]!).val * 256 + (bytes.val[p + 3]!).val := by
          have h : Dns.be16 (spec bytes) (p + 2) =
              (bytes.val[p + 2]!).val * 256 + (bytes.val[p + 3]!).val :=
            DnsFraming.be16_at bytes.val (p + 2) (by omega)
          rw [hL] at h
          exact h
        have hD : (octs bytes (p + 4) L).length = L := octs_length_opt bytes (p + 4) L (by omega)
        have h4 : octs bytes p (4 + L) = bytes.val[p]! :: octs bytes (p + 1) (3 + L) :=
          octs_succ bytes p (4 + L) (3 + L) (by omega) (by omega)
        have h3 : octs bytes (p + 1) (3 + L) = bytes.val[p + 1]! :: octs bytes (p + 2) (2 + L) :=
          octs_succ bytes (p + 1) (3 + L) (2 + L) (by omega) (by omega)
        have h2 : octs bytes (p + 2) (2 + L) = bytes.val[p + 2]! :: octs bytes (p + 3) (1 + L) :=
          octs_succ bytes (p + 2) (2 + L) (1 + L) (by omega) (by omega)
        have h1 : octs bytes (p + 3) (1 + L) = bytes.val[p + 3]! :: octs bytes (p + 4) L :=
          octs_succ bytes (p + 3) (1 + L) L (by omega) (by omega)
        obtain ⟨olen, holen, lft', hc⟩ := hdr_clean l lft p (bytes.val[p]!) (bytes.val[p + 1]!)
          (bytes.val[p + 2]!) (bytes.val[p + 3]!) (octs bytes (p + 4) L)
          (by rw [hD, hbe]; omega) (by omega)
        have hcl1 : Clean (.Options 0#u8 l lft) (⟨BitVec.ofNat _ p⟩ : Usize)
            (octs bytes p (4 + L)) (.Options 0#u8 olen lft') := by
          rw [h4, h3, h2, h1]
          exact hc
        have hrest' : Dns.decodeOptions (spec bytes) e (p + (4 + L)) = .ok rest := by
          rw [← Nat.add_assoc]
          exact hrest
        obtain ⟨x, y, hcl2⟩ := ih (n - (4 + L)) (by omega) (p + (4 + L)) e rest (by omega)
          hle hrest' olen lft'
        refine ⟨x, y, ?_⟩
        have hn' : n = (4 + L) + (n - (4 + L)) := by omega
        rw [hn', octs_add_opt]
        exact clean_append_opt hcl1 hcl2
          (by rw [off_val (p + (4 + L)) (by omega), off_val p (by omega),
            octs_length_opt bytes p (4 + L) (by omega)])
      · cases hd
    · cases hd

/-- The encoder's pass over OPT RDATA (RFC 6891 6.1.2): `DataRule::new` gives
the `Options` rule, and the options written in full take a whole pass. -/
theorem walkPath_opt (cls : U16) (bytes : Slice U8) (s e : Nat) {os : List Dns.EdnsOption}
    (hd : Dns.decodeOptions (spec bytes) e s = .ok os)
    (hse : s ≤ e) (he : e ≤ bytes.length) (hmax : bytes.length + 65600 ≤ Usize.max) :
    ∃ r0, dns_message.DataRule.new 41#u16 cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ =
      ok (.Ok r0) ∧ WalkPath bytes s e r0 := by
  obtain ⟨x, y, hcl⟩ := opts_clean bytes hmax (e - s) s e os (by omega) he hd 0#u16 0#u16
  refine ⟨.Options 0#u8 0#u16 0#u16, ?_, ?_⟩
  · simp [dns_message.DataRule.new]
  · unfold WalkPath
    refine ⟨e, e, 0, .Options 0#u8 x y, .Options 0#u8 x y, .Options 0#u8 x y, by norm_num,
      hse, le_refl e, hcl, Or.inl rfl, NamesPath.nil e _, fun _ => at_name_opt _ _ _, ?_,
      ?_⟩
    · rw [Nat.sub_self, octs_zero_opt]
      exact Clean.nil _ _
    · simp [dns_message.DataRule.finish]

end DnsEncWalk
