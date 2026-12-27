import SshProofs.Effect.Codec.Names

/-! # UTF-8 check effects (`utf8_lead`, `utf8_octet`, `ascii8`, `check_utf8_loop`, `check_utf8`) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshCodec

open Ssh Ssh.WireProps SshPacket SshNameFacts SshTextFacts

/-! ## UTF-8 -/

theorem oct_lt_oct (a b : U8) : oct a < oct b ↔ a < b := by
  rw [UInt8.lt_iff_toNat_lt, oct_toNat, oct_toNat, UScalar.lt_equiv]

theorem oct_le_oct (a b : U8) : oct a ≤ oct b ↔ a ≤ b := by
  rw [UInt8.le_iff_toNat_le, oct_toNat, oct_toNat, UScalar.le_equiv]

/-- The model's reading of the UTF-8 check's state. -/
def ust (st : ssh.Utf8State) : USt := ⟨st.left.val, oct st.low, oct st.high⟩

theorem utf8_lead_spec (c : U8) :
    ssh.utf8_lead c ⦃ r => match r with
      | .Ok st => ulead (oct c) = some (ust st)
      | .Err e => e = .Utf8 ∧ ulead (oct c) = none ⦄ := by
  unfold ssh.utf8_lead ulead
  simp only [ssh.utf8_due, bind_ok]
  split
  · rename_i h
    rw [ite_pos' (show oct c < 0xc2 from (oct_lt_oct c 194#u8).mpr h)]
    simp
  rename_i h
  rw [ite_neg' (show ¬ oct c < 0xc2 from fun e => h ((oct_lt_oct c 194#u8).mp e))]
  split
  · rename_i h1
    rw [ite_pos' (show oct c ≤ 0xdf from (oct_le_oct c 223#u8).mpr h1)]
    simp only [WP.spec_ok]; rfl
  rename_i h1
  rw [ite_neg' (show ¬ oct c ≤ 0xdf from fun e => h1 ((oct_le_oct c 223#u8).mp e))]
  split
  · rename_i h2
    rw [ite_pos' (show oct c = 0xe0 from by rw [h2]; rfl)]
    simp only [WP.spec_ok]; rfl
  rename_i h2
  rw [ite_neg' (show ¬ oct c = 0xe0 from fun e => h2 ((oct_eq_iff c 224#u8).mp e))]
  split
  · rename_i h3
    rw [ite_pos' (show oct c = 0xed from by rw [h3]; rfl)]
    simp only [WP.spec_ok]; rfl
  rename_i h3
  rw [ite_neg' (show ¬ oct c = 0xed from fun e => h3 ((oct_eq_iff c 237#u8).mp e))]
  split
  · rename_i h4
    rw [ite_pos' (show oct c ≤ 0xef from (oct_le_oct c 239#u8).mpr h4)]
    simp only [WP.spec_ok]; rfl
  rename_i h4
  rw [ite_neg' (show ¬ oct c ≤ 0xef from fun e => h4 ((oct_le_oct c 239#u8).mp e))]
  split
  · rename_i h5
    rw [ite_pos' (show oct c = 0xf0 from by rw [h5]; rfl)]
    simp only [WP.spec_ok]; rfl
  rename_i h5
  rw [ite_neg' (show ¬ oct c = 0xf0 from fun e => h5 ((oct_eq_iff c 240#u8).mp e))]
  split
  · rename_i h6
    rw [ite_pos' (show oct c ≤ 0xf3 from (oct_le_oct c 243#u8).mpr h6)]
    simp only [WP.spec_ok]; rfl
  rename_i h6
  rw [ite_neg' (show ¬ oct c ≤ 0xf3 from fun e => h6 ((oct_le_oct c 243#u8).mp e))]
  split
  · rename_i h7
    rw [ite_pos' (show oct c = 0xf4 from by rw [h7]; rfl)]
    simp only [WP.spec_ok]; rfl
  rename_i h7
  rw [ite_neg' (show ¬ oct c = 0xf4 from fun e => h7 ((oct_eq_iff c 244#u8).mp e))]
  simp

theorem utf8_octet_spec (st : ssh.Utf8State) (c : U8) :
    ssh.utf8_octet st c ⦃ r => match r with
      | .Ok st' => ustep (ust st) (oct c) = some (ust st')
      | .Err e => e = .Utf8 ∧ ustep (ust st) (oct c) = none ⦄ := by
  unfold ssh.utf8_octet ustep
  split
  · rename_i hpos
    have hpos' : 0 < (ust st).left := by simp only [ust]; scalar_tac
    rw [ite_pos' hpos']
    split
    · rename_i hbad
      have hbad' : oct c < (ust st).low ∨ (ust st).high < oct c := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
        rcases hbad with h | h
        · exact Or.inl ((oct_lt_oct c st.low).mpr h)
        · exact Or.inr ((oct_lt_oct st.high c).mpr h)
      rw [ite_pos' hbad']
      simp
    · rename_i hgood
      have hgood' : ¬ (oct c < (ust st).low ∨ (ust st).high < oct c) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hgood
        rintro (h | h)
        · exact hgood.1 ((oct_lt_oct c st.low).mp h)
        · exact hgood.2 ((oct_lt_oct st.high c).mp h)
      rw [ite_neg' hgood']
      step as ⟨i, hi⟩
      simp only [Option.some.injEq, ust, USt.mk.injEq]
      refine ⟨by rw [hi], rfl, rfl⟩
  · rename_i hz
    have hz' : ¬ 0 < (ust st).left := by simp only [ust]; scalar_tac
    rw [ite_neg' hz']
    split
    · rename_i hlt
      rw [ite_pos' (show oct c < 0x80 from (oct_lt_oct c 128#u8).mpr hlt)]
      simp
    · rename_i hge
      rw [ite_neg' (show ¬ oct c < 0x80 from fun e => hge ((oct_lt_oct c 128#u8).mp e))]
      exact utf8_lead_spec c

theorem testBit7 : ∀ n < 256, Nat.testBit n 7 = false → n < 128 := by decide +kernel

theorem mask_bits : ∀ k < 8, (9259542123273814144#64 : BitVec 64)[8 * k + 7]! = true := by
  decide +kernel

/-- Eight octets whose little-endian word has no top bit set are ASCII. -/
theorem ascii_of_word (l : List U8) (w : BitVec 64)
    (hw : ∀ i : Nat, w[i]! = (BitVec.fromLEBytes (l.map U8.bv))[i]!)
    (h : (w &&& 9259542123273814144#64) = 0#64) (hl : l.length = 8) : ∀ c ∈ l, c.val < 128 := by
  intro c hc
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  have hb := congrArg (fun v : BitVec 64 => v[8 * k + 7]!) h
  simp only [BitVec.getElem!_and, BitVec.getElem!_zero, hw, BitVec.fromLEBytes_getElem!,
    mask_bits k (by omega), Bool.and_true] at hb
  have e1 : (8 * k + 7) / 8 = k := by omega
  have e2 : (8 * k + 7) % 8 = 7 := by omega
  rw [e1, e2] at hb
  have hk' : k < (l.map U8.bv).length := by simp; omega
  have : (l.map U8.bv)[k]! = l[k].bv := by
    rw [getElem!_pos (l.map U8.bv) k hk']; simp
  rw [this] at hb
  apply testBit7 _ l[k].hBounds
  simpa [Byte.testBit] using hb

theorem take8 (l : List U8) (a : Nat) (h : a + 8 ≤ l.length) :
    (l.drop a).take 8 = [l[a], l[a + 1], l[a + 2], l[a + 3], l[a + 4], l[a + 5], l[a + 6],
      l[a + 7]] := by
  have h0 : a < l.length := by omega
  have h1 : a + 1 < l.length := by omega
  have h2 : a + 1 + 1 < l.length := by omega
  have h3 : a + 1 + 1 + 1 < l.length := by omega
  have h4 : a + 1 + 1 + 1 + 1 < l.length := by omega
  have h5 : a + 1 + 1 + 1 + 1 + 1 < l.length := by omega
  have h6 : a + 1 + 1 + 1 + 1 + 1 + 1 < l.length := by omega
  have h7 : a + 1 + 1 + 1 + 1 + 1 + 1 + 1 < l.length := by omega
  rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2,
    List.drop_eq_getElem_cons h3, List.drop_eq_getElem_cons h4, List.drop_eq_getElem_cons h5,
    List.drop_eq_getElem_cons h6, List.drop_eq_getElem_cons h7]
  simp only [List.take_succ_cons, List.take_zero, Nat.add_assoc]

theorem ascii8_spec (data : Slice U8) (a : Usize) (ha : a.val < data.length) :
    ssh.ascii8 data a ⦃ b => b = true →
      a.val + 8 ≤ data.length ∧ ∀ c ∈ ((octs data.val).drop a.val).take 8, c < 0x80 ⦄ := by
  unfold ssh.ascii8
  step as ⟨d, hd⟩
  split
  · simp
  · rename_i h8
    have h8' : a.val + 8 ≤ data.length := by scalar_tac
    have hdl : data.val.length = data.length := rfl
    step*
    intro hz
    refine ⟨h8', ?_⟩
    have hall := ascii_of_word [i2, i4, i6, i8, i10, i12, i14, i16] word.bv
      (fun i => by rw [word_post, BitVec.getElem!_cast]; rfl)
      (by
        have hz' : i17 = 0#u64 := by simpa using hz
        have := congrArg UScalar.bv hz'
        rw [i17_post1] at this
        simpa using this)
      rfl
    have hlist : ((octs data.val).drop a.val).take 8 =
        octs [i2, i4, i6, i8, i10, i12, i14, i16] := by
      rw [← octs_drop, ← octs_take, take8 data.val a.val (by omega)]
      simp only [i2_post, i4_post, i6_post, i8_post, i10_post, i12_post, i14_post, i16_post,
        i3_post, i5_post, i7_post, i9_post, i11_post, i13_post, i15_post]
    intro c hc
    rw [hlist] at hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    have := hall x hx
    rw [UInt8.lt_iff_toNat_lt, oct_toNat]
    simpa using this

/-- The loop of `check_utf8` decides `uok` on the octets from `at`. -/
theorem check_utf8_loop_spec (data : Slice U8) (st : ssh.Utf8State) (a : Usize)
    (ha : a.val ≤ data.length) :
    ssh.check_utf8_loop data st a ⦃ r =>
      r = if uok (ust st) ((octs data.val).drop a.val) then .Ok () else .Err .Utf8 ⦄ := by
  have hdl : data.val.length = data.length := rfl
  generalize hk : data.length - a.val = k
  induction k using Nat.strong_induction_on generalizing a st with
  | _ k ih =>
  rw [ssh.check_utf8_loop]
  split
  · rename_i hlt
    have hlt' : a.val < data.length := by scalar_tac
    -- the fast path, or one octet
    have hfast : (if st.left = 0#u8 then ssh.ascii8 data a else ok false) ⦃ b => b = true →
        st.left.val = 0 ∧ a.val + 8 ≤ data.length ∧
          ∀ c ∈ ((octs data.val).drop a.val).take 8, c < 0x80 ⦄ := by
      split
      · rename_i h0
        apply WP.spec_mono (ascii8_spec data a hlt')
        intro b hb hbt
        obtain ⟨h1, h2⟩ := hb hbt
        exact ⟨by simpa [UScalar.eq_equiv] using h0, h1, h2⟩
      · simp
    apply WP.spec_bind hfast
    intro b hb
    split
    · rename_i hbt
      obtain ⟨h0, h8, hasc⟩ := hb hbt
      step as ⟨a1, ha1⟩
      apply WP.spec_mono (ih (data.length - a1.val) (by omega) st a1 (by omega) rfl)
      intro r hr
      rw [hr]
      have hsplit : (octs data.val).drop a.val =
          ((octs data.val).drop a.val).take 8 ++ (octs data.val).drop a1.val := by
        rw [show a1.val = a.val + 8 by omega, ← List.drop_drop, List.take_append_drop]
      have hrun : uok (ust st) ((octs data.val).drop a.val) = uok (ust st) ((octs data.val).drop a1.val) := by
        rw [hsplit]
        unfold uok
        rw [urun_append, urun_ascii (ust st) _ (by simp [ust, h0]) hasc, Option.bind_some]
      rw [hrun]
    · rename_i hbf
      step as ⟨octet, hoct⟩
      have hstep := utf8_octet_spec st octet
      apply WP.spec_bind hstep
      rintro (st' | e) hr
      · simp only
        step as ⟨a1, ha1⟩
        apply WP.spec_mono (ih (data.length - a1.val) (by omega) st' a1 (by omega) rfl)
        intro r hr'
        rw [hr', drop_index data.val a.val (by omega), ← hoct, uok_cons, hr,
          show a1.val = a.val + 1 by omega]
      · obtain ⟨rfl, hnone⟩ := hr
        simp only [WP.spec_ok]
        rw [drop_index data.val a.val (by omega), ← hoct, uok_cons, hnone]
        rfl
  · rename_i hge
    have ha' : a.val = data.length := by scalar_tac
    rw [ha', ← hdl, drop_length]
    split
    · rename_i hpos
      simp only [WP.spec_ok]
      have : uok (ust st) [] = false := by
        simp [uok, urun, ust]; scalar_tac
      rw [this]; rfl
    · rename_i hz
      simp only [WP.spec_ok]
      have : uok (ust st) [] = true := by
        simp [uok, urun, ust]; scalar_tac
      rw [this]; rfl

theorem check_utf8_spec (data : Slice U8) :
    ssh.check_utf8 data ⦃ r => r = if validUtf8 (octs data.val) then .Ok () else .Err .Utf8 ⦄ := by
  unfold ssh.check_utf8
  apply WP.spec_mono (check_utf8_loop_spec data ssh.UTF8_WHOLE 0#usize (by simp))
  intro r hr
  rw [hr]
  have h0 : (0#usize : Usize).val = 0 := rfl
  have hw : ust ssh.UTF8_WHOLE = uwhole := by
    simp only [ust, uwhole, ssh.UTF8_WHOLE, USt.mk.injEq]
    exact ⟨rfl, rfl, rfl⟩
  rw [h0, List.drop_zero, hw, utf8Ok_eq]


end SshCodec
