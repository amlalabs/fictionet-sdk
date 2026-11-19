import DhcpClientRead

/-! # Which option values are configuration parameters

`valid_spec`: the translated `values::valid` of a configuration code and a
joined value is whether the protocol spec's `Kind.decode` reads the value
for that code (`Dhcp.kindOf`, RFC 2132 sections 3 to 9). This is what
makes a received option one of the message's configuration parameters
(`parametersOfWire`), and so what the client's offer test reads
(`acceptableOffer`, RFC 2131 section 4.4.1).

The loops are proved first, each over the octets it reads:
`ascii_loop_spec` (NVT ASCII, RFC 2132 section 2), `host_chars_loop_spec`
(RFC 1035 section 2.3.1 characters), `stripped_loop_spec` (trailing NULs,
RFC 2132 section 2), `netbios_loop_spec` (labels, RFC 1001 section 14.1),
`routes_loop_spec` (RFC 2132 section 5.8) and `plateau_loop_spec`
(section 4.7). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

namespace Valid

open DhcpRead (ofW)

/-- `octet_cases n => tac`: split an octet's value `n` (with a hypothesis
`n < 256` in context) into its 256 values and close each case with `tac`. -/
macro "octet_cases " n:ident " => " t:tacticSeq : tactic =>
  `(tactic| set_option maxRecDepth 8192 in
    (iterate 256 (rcases $n:ident with _ | $n:ident; · $t)); omega)

/-- The octets of `l` from `i` up to `n`. -/
def seg (l : List U8) (i n : Nat) : List U8 := (l.drop i).take (n - i)

theorem seg_step (l : List U8) (i n : Nat) (hi : i < n) (hn : n ≤ l.length) :
    seg l i n = l[i]'(by omega) :: seg l (i + 1) n := by
  unfold seg
  rw [DhcpArea.drop_cons l i (by omega)]
  rw [show n - i = (n - (i + 1)) + 1 by omega, List.take_succ_cons]

theorem seg_done (l : List U8) (i n : Nat) (h : n ≤ i) : seg l i n = [] := by
  simp [seg, show n - i = 0 by omega]

theorem seg_zero (l : List U8) (n : Nat) : seg l 0 n = l.take n := by
  simp [seg]

theorem u8_lt_dec (x y : U8) : decide (x < y) = decide (x.val < y.val) := by
  simp [UScalar.lt_equiv]

theorem u8_le_dec (x y : U8) : decide (x ≤ y) = decide (x.val ≤ y.val) := by
  simp [UScalar.le_equiv]

/-! ## NVT ASCII -/

theorem ascii_loop_spec (v : Slice U8) (n : Usize) (hn : n.val ≤ v.val.length) :
    ∀ (k : Nat) (i : Usize) (acc : Bool), n.val - i.val ≤ k →
      values.ascii_loop v n acc i =
        ok (acc && (seg v.val i.val n.val).all (fun x => decide (x.val < 128))) := by
  intro k
  induction k with
  | zero =>
    intro i acc hk
    have hge : ¬ i < n := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    rw [values.ascii_loop]
    simp [hge, seg_done _ _ _ (show n.val ≤ i.val by omega)]
  | succ k ih =>
    intro i acc hk
    by_cases hi : i.val < n.val
    · have hlt : i < n := (UScalar.lt_equiv _ _).mpr hi
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi1' : i1.val = i.val + 1 := by rw [hi1v]; rfl
      rw [values.ascii_loop]
      simp only [hlt, ↓reduceIte, DhcpArea.idx v i (by omega), bind_ok, hi1]
      rw [ih i1 _ (by omega), seg_step v.val i.val n.val hi hn, hi1']
      simp [Bool.and_assoc]
    · have hge : ¬ i < n := fun h => hi ((UScalar.lt_equiv _ _).mp h)
      rw [values.ascii_loop]
      simp [hge, seg_done _ _ _ (show n.val ≤ i.val by omega)]

/-! ## Host name characters -/

/-- RFC 1035 section 2.3.1 preferred-syntax characters, as `hostNameCharsOk`
reads them. -/
def hostOk (x : UInt8) : Bool := Dhcp.isLetter x || Dhcp.isDigit x || x == 45 || x == 46

theorem host_char_spec (x : U8) : values.host_char x = ok (hostOk (ofW x)) := by
  obtain ⟨⟨⟨n, hn⟩⟩⟩ := x
  simp only [UScalarTy.numBits] at hn
  octet_cases n => rfl

theorem host_chars_loop_spec (v : Slice U8) (n : Usize) (hn : n.val ≤ v.val.length) :
    ∀ (k : Nat) (i : Usize) (acc : Bool), n.val - i.val ≤ k →
      values.host_chars_loop v n acc i =
        ok (acc && (seg v.val i.val n.val).all (fun x => hostOk (ofW x))) := by
  intro k
  induction k with
  | zero =>
    intro i acc hk
    have hge : ¬ i < n := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    rw [values.host_chars_loop]
    simp [hge, seg_done _ _ _ (show n.val ≤ i.val by omega)]
  | succ k ih =>
    intro i acc hk
    by_cases hi : i.val < n.val
    · have hlt : i < n := (UScalar.lt_equiv _ _).mpr hi
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi1' : i1.val = i.val + 1 := by rw [hi1v]; rfl
      rw [values.host_chars_loop]
      simp only [hlt, ↓reduceIte, DhcpArea.idx v i (by omega), bind_ok, hi1, host_char_spec]
      rw [ih i1 _ (by omega), seg_step v.val i.val n.val hi hn, hi1']
      simp [Bool.and_assoc]
    · have hge : ¬ i < n := fun h => hi ((UScalar.lt_equiv _ _).mp h)
      rw [values.host_chars_loop]
      simp [hge, seg_done _ _ _ (show n.val ≤ i.val by omega)]

/-! ## Trailing NULs -/

theorem strip_snoc (xs : Dhcp.Bytes) (x : UInt8) :
    Dhcp.stripTrailingNul (xs ++ [x]) =
      if x == 0 then Dhcp.stripTrailingNul xs else xs ++ [x] := by
  unfold Dhcp.stripTrailingNul
  cases h : x == 0 <;> simp [h]

/-- `stripped` from `i`, having found `acc` octets up to the last non-NUL
before `i`: the spec's stripped value of the whole is the first `r`
octets. -/
theorem stripped_loop_spec (v : Slice U8) :
    ∀ (k : Nat) (i acc : Usize), v.val.length - i.val ≤ k → i.val ≤ v.val.length →
      acc.val ≤ i.val →
      Dhcp.stripTrailingNul ((v.val.take i.val).map ofW) = (v.val.take acc.val).map ofW →
      ∃ r, values.stripped_loop v acc i = ok r ∧ r.val ≤ v.val.length ∧
        Dhcp.stripTrailingNul (v.val.map ofW) = (v.val.take r.val).map ofW := by
  intro k
  induction k with
  | zero =>
    intro i acc hk hi ha h
    have hge : ¬ i < Slice.len v := fun h' => by
      have := (UScalar.lt_equiv _ _).mp h'; simp at this; omega
    refine ⟨acc, by rw [values.stripped_loop]; simp [hge], by omega, ?_⟩
    rwa [show i.val = v.val.length by omega, List.take_length] at h
  | succ k ih =>
    intro i acc hk hi ha h
    by_cases hlt : i.val < v.val.length
    · have hlt' : i < Slice.len v := (UScalar.lt_equiv _ _).mpr (by simpa using hlt)
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi1' : i1.val = i.val + 1 := by rw [hi1v]; rfl
      have htake : (v.val.take i1.val).map ofW = (v.val.take i.val).map ofW ++ [ofW v.val[i.val]] := by
        rw [hi1', List.take_add_one, List.getElem?_eq_getElem hlt, List.map_append]
        rfl
      by_cases hz : v.val[i.val] = 0#u8
      · have hne : ¬ (v.val[i.val] != 0#u8) = true := by simp [hz]
        obtain ⟨r, hr, hrl, hrv⟩ := ih i1 acc (by omega) (by omega) (by omega) (by
          rw [htake, strip_snoc, hz, show (ofW 0#u8 == 0) = true from rfl]
          simpa using h)
        refine ⟨r, ?_, hrl, hrv⟩
        rw [values.stripped_loop]
        simp only [hlt', ↓reduceIte, DhcpArea.idx v i hlt, bind_ok, hi1]
        split
        · next hc => exact absurd hc hne
        · simpa using hr
      · have hne : (v.val[i.val] != 0#u8) = true := by simp [hz]
        have hz' : (ofW v.val[i.val] == 0) = false := by
          cases h0 : ofW v.val[i.val] == 0
          · rfl
          · exfalso; apply hz
            have := (DhcpRead.ofW_zero _).mp (by simpa using h0)
            exact this
        obtain ⟨r, hr, hrl, hrv⟩ := ih i1 i1 (by omega) (by omega) (le_refl _) (by
          rw [htake, strip_snoc, hz']
          simp)
        refine ⟨r, ?_, hrl, hrv⟩
        rw [values.stripped_loop]
        simp only [hlt', ↓reduceIte, DhcpArea.idx v i hlt, bind_ok, hi1]
        split
        · simpa using hr
        · next hc => exact absurd hne hc
    · have hge : ¬ i < Slice.len v := fun h' => by
        have := (UScalar.lt_equiv _ _).mp h'; simp at this; omega
      refine ⟨acc, by rw [values.stripped_loop]; simp [hge], by omega, ?_⟩
      rwa [show i.val = v.val.length by omega, List.take_length] at h

theorem stripped_spec (v : Slice U8) :
    ∃ r, values.stripped v = ok r ∧ r.val ≤ v.val.length ∧
      Dhcp.stripTrailingNul (v.val.map ofW) = (v.val.take r.val).map ofW :=
  stripped_loop_spec v v.val.length 0#usize 0#usize (by simp) (by simp) (le_refl _)
    (by simp [Dhcp.stripTrailingNul])

/-! ## NetBIOS scope labels -/

/-- One octet of `netbiosScopeOk`'s label scan: the current label's length
and whether every finished label had 1 to 63 octets. -/
def nbStep (st : Nat × Bool) (c : UInt8) : Nat × Bool :=
  if c == 46 then (0, st.2 && 0 < st.1 && st.1 ≤ 63) else (st.1 + 1, st.2)

theorem ofW_beq (x : U8) (y : U8) : (ofW x == ofW y) = decide (x = y) := by
  by_cases h : x = y
  · simp [h]
  · have : ofW x ≠ ofW y := fun e => h ((DhcpValues.ofW_inj x y).mp e)
    simp [h, this]

theorem netbios_loop_spec (v : Slice U8) (n : Usize) (hn : n.val ≤ v.val.length) :
    ∀ (k : Nat) (i label : Usize) (acc : Bool), n.val - i.val ≤ k → label.val ≤ i.val →
      ∃ lab ok', values.netbios_loop v n label acc i = ok (lab, ok') ∧
        (lab.val, ok') = ((seg v.val i.val n.val).map ofW).foldl nbStep (label.val, acc) := by
  intro k
  induction k with
  | zero =>
    intro i label acc hk hl
    have hge : ¬ i < n := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    refine ⟨label, acc, by rw [values.netbios_loop]; simp [hge], ?_⟩
    simp [seg_done _ _ _ (show n.val ≤ i.val by omega)]
  | succ k ih =>
    intro i label acc hk hl
    by_cases hi : i.val < n.val
    · have hlt : i < n := (UScalar.lt_equiv _ _).mpr hi
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi1' : i1.val = i.val + 1 := by rw [hi1v]; rfl
      rw [seg_step v.val i.val n.val hi hn, List.map_cons, List.foldl_cons]
      have hdot : (ofW v.val[i.val] == 46) = decide (v.val[i.val] = 46#u8) :=
        ofW_beq v.val[i.val] 46#u8
      by_cases hd : v.val[i.val] = 46#u8
      · obtain ⟨lab, ok', hr, hv⟩ := ih i1 0#usize
          (acc && (decide (label > 0#usize) && decide (label ≤ 63#usize))) (by omega) (by simp)
        refine ⟨lab, ok', ?_, ?_⟩
        · rw [values.netbios_loop]
          simp only [hlt, ↓reduceIte, DhcpArea.idx v i (by omega), bind_ok, hd, hi1]
          exact hr
        · rw [hv, hi1']
          congr 1
          simp [nbStep, hd, show (ofW 46#u8 == 46) = true from rfl, Bool.and_assoc,
            UScalar.lt_equiv, UScalar.le_equiv]
      · obtain ⟨l1, hl1, hl1v⟩ := ok_of_spec (Usize.add_spec (x := label) (y := 1#usize)
          (by scalar_tac))
        obtain ⟨lab, ok', hr, hv⟩ := ih i1 l1 acc (by omega) (by rw [hl1v, hi1']; simp; omega)
        refine ⟨lab, ok', ?_, ?_⟩
        · rw [values.netbios_loop]
          simp only [hlt, ↓reduceIte, DhcpArea.idx v i (by omega), bind_ok, hd, hl1, hi1]
          exact hr
        · rw [hv, hi1']
          congr 1
          simp [nbStep, hdot, hd, hl1v]
    · have hge : ¬ i < n := fun h => hi ((UScalar.lt_equiv _ _).mp h)
      refine ⟨label, acc, by rw [values.netbios_loop]; simp [hge], ?_⟩
      simp [seg_done _ _ _ (show n.val ≤ i.val by omega)]

theorem getLast_take_map (l : List U8) (n : Nat) (h0 : 0 < n) (hn : n ≤ l.length) :
    ((l.take n).map ofW).getLast? = some (ofW (l[n - 1]'(by omega))) := by
  rw [List.getLast?_eq_getElem?]
  simp [show n - 1 < n by omega, show min n l.length = n by omega]

theorem netbiosScopeOk_eq (s : Dhcp.Bytes) : Dhcp.netbiosScopeOk s =
    (Dhcp.hostNameCharsOk s &&
      ((s.foldl nbStep (0, true)).2 && decide ((s.foldl nbStep (0, true)).1 ≤ 63)) &&
      (s.isEmpty || decide (s.length + 35 - (if s.getLast? == some 46 then 1 else 0) ≤ 255))) :=
  rfl

theorem hostNames_take (v : Slice U8) (n : Nat) :
    Dhcp.hostNameCharsOk ((v.val.take n).map ofW) = (v.val.take n).all fun x => hostOk (ofW x) := by
  unfold Dhcp.hostNameCharsOk
  rw [List.all_map]
  rfl

theorem host_chars_take (v : Slice U8) (n : Usize) (hn : n.val ≤ v.val.length) :
    values.host_chars v n = ok ((v.val.take n.val).all fun x => hostOk (ofW x)) := by
  unfold values.host_chars
  rw [host_chars_loop_spec v n hn n.val 0#usize true (by simp)]
  simp [seg]

/-- `netbios` on the first `n` octets is `netbiosScopeOk` of them. -/
theorem netbios_spec (v : Slice U8) (n : Usize) (hn : n.val ≤ v.val.length)
    (hmax : v.val.length ≤ 65507) :
    values.netbios v n = ok (Dhcp.netbiosScopeOk ((v.val.take n.val).map ofW)) := by
  rw [netbiosScopeOk_eq, hostNames_take]
  unfold values.netbios
  rw [host_chars_take v n hn, bind_ok]
  cases hch : (v.val.take n.val).all fun x => hostOk (ofW x)
  · simp
  · simp only [↓reduceIte, Bool.true_and]
    obtain ⟨lab, ok', hr, hv⟩ := netbios_loop_spec v n hn n.val 0#usize 0#usize true (by simp)
      (by simp)
    rw [show (0#usize).val = 0 from rfl, seg_zero] at hv
    rw [hr, bind_ok, ← hv]
    simp only
    cases hok : ok'
    · simp
    · simp only [Bool.true_and]
      by_cases hl : lab.val ≤ 63
      · simp only [decide_eq_true hl, Bool.true_and]
        have hlen : ((v.val.take n.val).map ofW).length = n.val := by simp; omega
        by_cases h0 : n.val = 0
        · have : n = 0#usize := UScalar.eq_of_val_eq h0
          simp [this, hl]
        · have hne : ¬ n = 0#usize := fun e => h0 (by rw [e]; rfl)
          simp only [hne, ↓reduceIte]
          obtain ⟨m1, hm1, hm1v, -⟩ := ok_of_spec (Usize.sub_spec (x := n) (y := 1#usize)
            (by simp; omega))
          have hm1' : m1.val = n.val - 1 := by rw [hm1v]; rfl
          rw [hm1, bind_ok, DhcpArea.idx v m1 (by omega), bind_ok]
          have hlast := getLast_take_map v.val n.val (by omega) hn
          have hempty : ((v.val.take n.val).map ofW).isEmpty = false := by
            cases hh : (v.val.take n.val).map ofW with
            | nil => rw [hh] at hlen; simp at hlen; omega
            | cons _ _ => rfl
          rw [hempty, hlen, hlast]
          have hx : v.val[m1.val] = v.val[n.val - 1] := by simp only [hm1']
          obtain ⟨d, hd, hdv⟩ : ∃ d, (if v.val[m1.val] = 46#u8 then ok 1#usize else ok 0#usize) =
              ok d ∧ d.val = if (some (ofW v.val[n.val - 1]) == some 46) = true then 1 else 0 := by
            by_cases hd : v.val[n.val - 1] = 46#u8
            · refine ⟨1#usize, by simp [hx, hd], ?_⟩
              simp [hd, show ofW 46#u8 = 46 from rfl]
            · refine ⟨0#usize, by simp [hx, hd], ?_⟩
              have : ofW v.val[n.val - 1] ≠ 46 := fun e => hd ((DhcpRead.ofW_eq _ _).mp e)
              simp [this]
          rw [hd, bind_ok]
          have hdle : d.val ≤ 1 := by rw [hdv]; split <;> omega
          obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := n) (y := 35#usize)
            (by have := DhcpArea.usize_big; scalar_tac))
          obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec (Usize.sub_spec (x := i2) (y := d)
            (by rw [hi2v]; simp; omega))
          rw [hi2, bind_ok, hi3, ← hdv]
          simp [UScalar.le_equiv, hi3v, hi2v, show ¬ 63 < lab.val by omega]
      · have hgt : lab > 63#usize := (UScalar.lt_equiv _ _).mpr (by simp; omega)
        simp [show 63 < lab.val by omega, show ¬ lab.val ≤ 63 by omega]

/-! ## Static routes and the plateau table -/

theorem drop_two (l : List U8) (a : Nat) (h : a + 2 ≤ l.length) :
    (l.drop a).map ofW = ofW (l[a]'(by omega)) :: ofW (l[a + 1]'(by omega)) ::
      (l.drop (a + 2)).map ofW := by
  rw [DhcpArea.drop_cons l a (by omega), DhcpArea.drop_cons l (a + 1) (by omega)]
  simp only [List.map_cons]

theorem drop_four (l : List U8) (a : Nat) (h : a + 4 ≤ l.length) :
    (l.drop a).map ofW = ofW (l[a]'(by omega)) :: ofW (l[a + 1]'(by omega)) ::
      ofW (l[a + 2]'(by omega)) :: ofW (l[a + 3]'(by omega)) :: (l.drop (a + 4)).map ofW := by
  rw [drop_two l a (by omega), drop_two l (a + 2) (by omega)]

theorem be32_ofW (v : Slice U8) (a : Nat) (h : a + 4 ≤ v.val.length) :
    Dhcp.be32 (ofW (v.val[a]'(by omega))) (ofW (v.val[a + 1]'(by omega)))
      (ofW (v.val[a + 2]'(by omega))) (ofW (v.val[a + 3]'(by omega))) =
      UInt32.ofNat (DhcpDecode.w32 v.val a) := by
  have := DhcpDecode.word32_wire v a (by omega)
  simp only [Dhcp.word32, DhcpDecode.byteAt_wire v a (by omega),
    DhcpDecode.byteAt_wire v (a + 1) (by omega), DhcpDecode.byteAt_wire v (a + 2) (by omega),
    DhcpDecode.byteAt_wire v (a + 3) (by omega)] at this
  exact this

theorem be16_ofW (v : Slice U8) (a : Nat) (h : a + 2 ≤ v.val.length) :
    Dhcp.be16 (ofW (v.val[a]'(by omega))) (ofW (v.val[a + 1]'(by omega))) =
      UInt16.ofNat (DhcpDecode.w16 v.val a) := by
  have := DhcpDecode.be16_wire v a (by omega)
  simp only [DhcpDecode.byteAt_wire v a (by omega),
    DhcpDecode.byteAt_wire v (a + 1) (by omega)] at this
  exact this

theorem ofNat32_ne (x : U32) : (UInt32.ofNat x.val != 0) = (x != 0#u32) := by
  by_cases h : x = 0#u32
  · simp [h]
  · have hv : x.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq e)
    have hl : x.val < 2 ^ 32 := by scalar_tac
    have : UInt32.ofNat x.val ≠ 0 := by
      intro e
      have := congrArg UInt32.toNat e
      simp at this
      exact hv this
    have e1 : (UInt32.ofNat x.val != 0) = true := by simpa using this
    have e2 : (x != 0#u32) = true := by simpa using h
    rw [e1, e2]

theorem routes_loop_spec (v : Slice U8) (hmax : v.val.length ≤ 65507) :
    ∀ (k : Nat) (a : Usize) (acc : Bool), v.val.length - a.val ≤ k → a.val ≤ v.val.length →
      (v.val.length - a.val) % 8 = 0 →
      values.routes_loop v acc a =
        ok (acc && (Dhcp.pairsOf (Dhcp.addrsOf ((v.val.drop a.val).map ofW))).all
          (fun p => p.1 != 0)) := by
  intro k
  induction k with
  | zero =>
    intro a acc hk ha hm
    have hd : v.val.drop a.val = [] := by simp; omega
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 8#usize)
      (by have := DhcpArea.usize_big; scalar_tac))
    have hgt' : ¬ i.val ≤ v.val.length := by
      simp at hiv; omega
    have hgt : ¬ i ≤ Slice.len v := fun h => by
      have := (UScalar.le_equiv _ _).mp h; simp at this hiv; omega
    rw [values.routes_loop]
    simp [hi, hgt', hd, Dhcp.addrsOf, Dhcp.pairsOf]
  | succ k ih =>
    intro a acc hk ha hm
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 8#usize)
      (by have := DhcpArea.usize_big; scalar_tac))
    have hi' : i.val = a.val + 8 := by rw [hiv]; rfl
    by_cases hle : a.val + 8 ≤ v.val.length
    · have hle' : i ≤ Slice.len v := (UScalar.le_equiv _ _).mpr (by simp; omega)
      obtain ⟨w, hw, hwv⟩ := DhcpDecode.be32_spec v a (by omega)
      rw [values.routes_loop]
      simp only [hi, bind_ok, hle', ↓reduceIte, values_be32_eq, hw]
      rw [ih i _ (by omega) (by omega) (by omega), hi', drop_four v.val a.val (by omega),
        drop_four v.val (a.val + 4) (by omega)]
      simp only [Dhcp.addrsOf, Dhcp.pairsOf, List.all_cons, be32_ofW v a.val (by omega),
        show a.val + 4 + 4 = a.val + 8 by omega]
      rw [← hwv, ofNat32_ne, Bool.and_assoc]
    · have hd : v.val.drop a.val = [] := by simp; omega
      have hgt' : ¬ i.val ≤ v.val.length := by
        simp at hiv; omega
      have hgt : ¬ i ≤ Slice.len v := fun h => by
        have := (UScalar.le_equiv _ _).mp h; simp at this; omega
      rw [values.routes_loop]
      simp [hi, hgt', hd, Dhcp.addrsOf, Dhcp.pairsOf]

/-- The plateau table's rule from `previous` on: every size at least 68
and none smaller than the one before. -/
def climbs : Nat → List UInt16 → Bool
  | _, [] => true
  | p, x :: xs => decide (68 ≤ x.toNat) && decide (p ≤ x.toNat) && climbs x.toNat xs

theorem climbs_zero (l : List UInt16) :
    climbs 0 l = (l.all (fun x => 68 ≤ x.toNat) && Dhcp.sortedNondecreasing l) := by
  suffices h : ∀ p l, climbs p l =
      (l.all (fun x => 68 ≤ x.toNat) && Dhcp.sortedNondecreasing l &&
        (l.head?.all fun x => decide (p ≤ x.toNat))) by
    rw [h]; cases l <;> simp
  intro p l
  induction l generalizing p with
  | nil => simp [climbs, Dhcp.sortedNondecreasing]
  | cons x xs ih =>
    rw [climbs, ih]
    cases xs with
    | nil => simp [Dhcp.sortedNondecreasing]
    | cons y ys =>
      simp only [Dhcp.sortedNondecreasing, List.all_cons, List.head?_cons, Option.all_some]
      cases decide (68 ≤ x.toNat) <;> cases decide (p ≤ x.toNat) <;>
        cases decide (68 ≤ y.toNat) <;> cases decide (x.toNat ≤ y.toNat) <;> simp

theorem plateau_loop_spec (v : Slice U8) (hmax : v.val.length ≤ 65507) :
    ∀ (k : Nat) (a : Usize) (acc : Bool) (prev : U16), v.val.length - a.val ≤ k →
      a.val ≤ v.val.length → (v.val.length - a.val) % 2 = 0 →
      values.plateau_loop v acc prev a =
        ok (acc && climbs prev.val (Dhcp.u16sOf ((v.val.drop a.val).map ofW))) := by
  intro k
  induction k with
  | zero =>
    intro a acc prev hk ha hm
    have hd : v.val.drop a.val = [] := by simp; omega
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize)
      (by have := DhcpArea.usize_big; scalar_tac))
    have hgt' : ¬ i.val ≤ v.val.length := by
      simp at hiv; omega
    have hgt : ¬ i ≤ Slice.len v := fun h => by
      have := (UScalar.le_equiv _ _).mp h; simp at this hiv; omega
    rw [values.plateau_loop]
    simp [hi, hgt', hd, Dhcp.u16sOf, climbs]
  | succ k ih =>
    intro a acc prev hk ha hm
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize)
      (by have := DhcpArea.usize_big; scalar_tac))
    have hi' : i.val = a.val + 2 := by rw [hiv]; rfl
    by_cases hle : a.val + 2 ≤ v.val.length
    · have hle' : i ≤ Slice.len v := (UScalar.le_equiv _ _).mpr (by simp; omega)
      obtain ⟨w, hw, hwv⟩ := DhcpDecode.be16_spec v a (by omega)
      rw [values.plateau_loop]
      simp only [hi, bind_ok, hle', ↓reduceIte, values_be16_eq, hw]
      rw [ih i _ w (by omega) (by omega) (by omega), hi', drop_two v.val a.val (by omega)]
      simp only [Dhcp.u16sOf, climbs, be16_ofW v a.val (by omega)]
      have hw16 : (UInt16.ofNat (DhcpDecode.w16 v.val a.val)).toNat = w.val := by
        rw [← hwv]; simp
      rw [hw16]
      simp [UScalar.le_equiv, Bool.and_assoc]
    · have hd : v.val.drop a.val = [] := by simp; omega
      have hgt' : ¬ i.val ≤ v.val.length := by
        simp at hiv; omega
      have hgt : ¬ i ≤ Slice.len v := fun h => by
        have := (UScalar.le_equiv _ _).mp h; simp at this; omega
      rw [values.plateau_loop]
      simp [hi, hgt', hd, Dhcp.u16sOf, climbs]

/-! ## The rule of a configuration code -/

/-- The translated rule `k` is the spec's rule `ko`. RFC 2132 gives the
32-bit integers of codes 2 (signed) and 24, 35, 38 (unsigned) the same
length rule and no value rule, so one translated rule stands for both. -/
def rel : values.Kind → Option Dhcp.Kind → Bool
  | .Undefined, none => true
  | .Addr, some .addr => true
  | .Addrs m, some (.addrs n) => m.val == n
  | .Pairs, some .addrMaskPairs => true
  | .Routes, some .staticRoutes => true
  | .Word, some .i32 => true
  | .Word, some .u32 => true
  | .U16Min lo, some (.u16Min n) => lo.val == n
  | .U8Min lo, some (.u8Min n) => lo.val == n
  | .Flag, some .flag => true
  | .Text b, some (.text c) => b == c
  | .Opaque m, some (.opaque n) => m.val == n
  | .Plateau, some .plateau => true
  | .NodeType, some .nodeType => true
  | .HostName, some .hostName => true
  | .Netbios, some .netbiosScope => true
  | _, _ => false

/-- `kind` of every configuration code is its `Dhcp.kindOf` rule. -/
theorem kind_rel (code : U8) (hc : DhcpEngineSpec.configurationCode (ofW code) = true) :
    ∃ k, values.kind code = ok k ∧ rel k (Dhcp.kindOf (ofW code)) = true := by
  obtain ⟨⟨⟨n, hn⟩⟩⟩ := code
  simp only [UScalarTy.numBits] at hn
  octet_cases n => first | exact ⟨_, rfl, rfl⟩ | exact absurd hc (by decide +revert)

/-! ## The rule, applied -/

/-- The spec's rule for a value of `code`: `Kind.decode` reads it. -/
def validSpec (code : UInt8) (s : Dhcp.Bytes) : Bool :=
  match Dhcp.kindOf code with
  | some k => (k.decode s).isSome
  | none => false

theorem len_eq_dec (v : Slice U8) (c : Usize) :
    decide (Slice.len v = c) = (v.val.length == c.val) := by
  by_cases h : v.val.length = c.val <;> simp [UScalar.eq_equiv, h]

theorem len_ge_dec (v : Slice U8) (c : Usize) :
    decide (Slice.len v ≥ c) = decide (c.val ≤ v.val.length) := by
  simp [UScalar.le_equiv]

theorem rem_len (v : Slice U8) (d : Usize) (hd : d.val ≠ 0) :
    ∃ z, Slice.len v % d = ok z ∧ z.val = v.val.length % d.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.rem_spec (Slice.len v) hd)
  exact ⟨z, hz, by rw [hzv, Slice.len_val]⟩

theorem ite_some_isSome {α : Type} (c : Prop) [Decidable c] (x : α) :
    (if c then some x else none).isSome = decide c := by
  split <;> simp_all

theorem ite_none_isSome {α : Type} (c : Prop) [Decidable c] (x : α) :
    (if c then none else some x).isSome = !decide c := by
  split <;> simp_all

theorem byte0 (v : Slice U8) (h : 0 < v.val.length) :
    Dhcp.byteAt (v.val.map ofW) 0 = ofW (v.val[0]'h) :=
  DhcpDecode.byteAt_wire v 0 h

theorem index0 (v : Slice U8) (h : 0 < v.val.length) :
    Slice.index_usize v 0#usize = ok (v.val[0]'h) :=
  DhcpArea.idx v 0#usize h

theorem one_octet (v : Slice U8) (h : v.val.length = 1) :
    v.val.map ofW = [ofW (v.val[0]'(by omega))] := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h
  simp [ha]

theorem flag_case (t : U8) :
    decide (t ≤ 1#u8) = (Dhcp.Kind.flag.decode [ofW t]).isSome := by
  obtain ⟨⟨⟨n, hn⟩⟩⟩ := t
  simp only [UScalarTy.numBits] at hn
  octet_cases n => rfl

theorem nodeType_case (t : U8) :
    (decide (t = 1#u8) || decide (t = 2#u8) || decide (t = 4#u8) || decide (t = 8#u8)) =
      (Dhcp.Kind.nodeType.decode [ofW t]).isSome := by
  obtain ⟨⟨⟨n, hn⟩⟩⟩ := t
  simp only [UScalarTy.numBits] at hn
  octet_cases n => rfl

/-- A text value's rule: at least one octet, and NVT ASCII when the RFC
says so. -/
theorem text_case (v : Slice U8) (nvt : Bool) :
    (if Slice.len v = 0#usize then ok false
      else if nvt then values.ascii v (Slice.len v) else ok true) =
      ok ((Dhcp.Kind.text nvt).decode (v.val.map ofW)).isSome := by
  by_cases h0 : v.val.length = 0
  · have : Slice.len v = 0#usize := UScalar.eq_of_val_eq (by simpa using h0)
    simp [this, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h0]
  · have : ¬ Slice.len v = 0#usize := fun e => h0 (by simpa using congrArg UScalar.val e)
    simp only [this, ↓reduceIte]
    have hlen : 1 ≤ (v.val.map ofW).length := by simp; omega
    cases nvt
    · simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen, decide_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      rfl
    · unfold values.ascii
      rw [ascii_loop_spec v (Slice.len v) (by simp) _ 0#usize true (le_refl _)]
      simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen, decide_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      have hseg : seg v.val (0#usize).val (Slice.len v).val = v.val := by
        simp [seg]
      rw [hseg, List.all_map]
      cases ha : v.val.all fun x => decide (x.val < 128)
      · have : (v.val.all ((fun x => decide (x.toNat < 128)) ∘ ofW)) = false := by
          rw [← ha]; rfl
        simp [this]
      · have : (v.val.all ((fun x => decide (x.toNat < 128)) ∘ ofW)) = true := by
          rw [← ha]; rfl
        simp [this]

/-- `valid` is the spec's rule for every configuration code and every
joined value a message can hold. -/
theorem valid_spec (code : U8) (v : Slice U8)
    (hc : DhcpEngineSpec.configurationCode (ofW code) = true) (hmax : v.val.length ≤ 65507) :
    values.valid code v = ok (validSpec (ofW code) (v.val.map ofW)) := by
  obtain ⟨k, hk, hr⟩ := kind_rel code hc
  unfold values.valid validSpec
  rw [hk, bind_ok]
  generalize Dhcp.kindOf (ofW code) = ko at hr ⊢
  have hl : (v.val.map ofW).length = v.val.length := List.length_map _
  cases k with
  | Undefined =>
    rcases ko with _ | sk
    · rfl
    · cases sk <;> simp [rel] at hr
  | Addr =>
    rcases ko with _ | sk
    · simp [rel] at hr
    · cases sk <;> simp [rel] at hr
      by_cases h4 : v.val.length = 4 <;>
        simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, len_eq_dec, h4]
  | Addrs m =>
    rcases ko with _ | sk
    · simp [rel] at hr
    · cases sk <;> simp [rel] at hr
      obtain ⟨z, hz, hzv⟩ := rem_len v 4#usize (by simp)
      simp only [hz, bind_ok, ← hr]
      simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hl, ite_none_isSome]
      by_cases h1 : m.val ≤ v.val.length <;> by_cases h2 : v.val.length % 4 = 0 <;>
        simp [UScalar.le_equiv, UScalar.eq_equiv, hzv, h1, h2]
  | Pairs =>
    rcases ko with _ | sk
    · simp [rel] at hr
    · cases sk <;> simp [rel] at hr
      obtain ⟨z, hz, hzv⟩ := rem_len v 8#usize (by simp)
      simp only [hz, bind_ok]
      simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hl, ite_none_isSome]
      by_cases h1 : 8 ≤ v.val.length <;> by_cases h2 : v.val.length % 8 = 0 <;>
        simp [UScalar.le_equiv, UScalar.eq_equiv, hzv, h1, h2]
  | Routes =>
    rcases ko with _ | sk
    · simp [rel] at hr
    · cases sk <;> simp [rel] at hr
      obtain ⟨z, hz, hzv⟩ := rem_len v 8#usize (by simp)
      simp only [hz, bind_ok]
      by_cases hok : 8 ≤ v.val.length ∧ v.val.length % 8 = 0
      · have hc8 : ((Slice.len v ≥ 8#usize) && (z = 0#usize)) = true := by
          simp [UScalar.le_equiv, UScalar.eq_equiv, hzv, hok.1, hok.2]
        simp only [hc8, ↓reduceIte]
        unfold values.routes
        rw [routes_loop_spec v hmax v.val.length 0#usize true (by simp) (by simp)
          (by simpa using hok.2)]
        simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hl, show (0#usize).val = 0 from rfl,
          List.drop_zero, Bool.true_and]
        generalize (Dhcp.pairsOf (Dhcp.addrsOf (List.map ofW v.val))).all (fun p => p.1 != 0) = P
        have h8 : (8 ≤ v.val.length && v.val.length % 8 == 0) = true := by simp [hok.1, hok.2]
        cases P <;> simp [h8]
      · have hc8 : ¬ ((Slice.len v ≥ 8#usize) && (z = 0#usize)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.le_equiv, UScalar.eq_equiv,
            hzv, Slice.len_val]
          simpa using hok
        simp only [hc8, Bool.false_eq_true, ↓reduceIte]
        simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hl]
        have : (8 ≤ v.val.length && v.val.length % 8 == 0) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
          omega
        simp [this]
  | Word =>
    rcases ko with _ | sk
    · simp [rel] at hr
    · cases sk <;> simp [rel] at hr <;>
        by_cases h4 : v.val.length = 4 <;>
        simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, len_eq_dec, h4]
  | U16Min lo =>
    rcases ko with _ | sk
    · simp [rel] at hr
    · cases sk <;> simp [rel] at hr
      by_cases h2 : v.val.length = 2
      · have : Slice.len v = 2#usize := UScalar.eq_of_val_eq (by simpa using h2)
        obtain ⟨w, hw, hwv⟩ := DhcpDecode.be16_spec v 0#usize (by simp; omega)
        simp only [this, ↓reduceIte, values_be16_eq, hw, bind_ok]
        have hb := be16_ofW v 0 (by omega)
        have hb0 := byte0 v (by omega)
        have hb1 : Dhcp.byteAt (v.val.map ofW) 1 = ofW (v.val[1]'(by omega)) :=
          DhcpDecode.byteAt_wire v 1 (by omega)
        have hlt := DhcpDecode.w16_lt v.val 0
        have hw0 : w.val = DhcpDecode.w16 v.val 0 := hwv
        simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hl, h2, beq_self_eq_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hb0, hb1, hb, ite_some_isSome,
          ← hr, ← hw0]
        simp [UScalar.le_equiv]
      · have : ¬ Slice.len v = 2#usize := fun e => h2 (by simpa using congrArg UScalar.val e)
        simp [this, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h2]
  | U8Min lo =>
    rcases ko with _ | sk
    · simp [rel] at hr
    · cases sk <;> simp [rel] at hr
      by_cases h1 : v.val.length = 1
      · have : Slice.len v = 1#usize := UScalar.eq_of_val_eq (by simpa using h1)
        simp only [this, ↓reduceIte, index0 v (by omega), bind_ok]
        simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hl, h1, beq_self_eq_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, byte0 v (by omega), ite_some_isSome,
          DhcpRead.ofW_toNat, ← hr]
        simp [UScalar.le_equiv]
      · have : ¬ Slice.len v = 1#usize := fun e => h1 (by simpa using congrArg UScalar.val e)
        simp [this, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h1]
  | Flag =>
    rcases ko with _ | sk
    · simp [rel] at hr
    · cases sk <;> simp [rel] at hr
      by_cases h1 : v.val.length = 1
      · have : Slice.len v = 1#usize := UScalar.eq_of_val_eq (by simpa using h1)
        simp only [this, ↓reduceIte, index0 v (by omega), bind_ok, one_octet v h1]
        rw [flag_case]
      · have : ¬ Slice.len v = 1#usize := fun e => h1 (by simpa using congrArg UScalar.val e)
        simp [this, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h1]
  | Text nvt =>
    rcases ko with _ | sk
    · simp [rel] at hr
    · cases sk <;> simp [rel] at hr
      rw [← hr]
      exact text_case v nvt
  | Opaque m =>
    rcases ko with _ | sk
    · simp [rel] at hr
    · cases sk <;> simp [rel] at hr
      simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hl, ite_none_isSome, ← hr]
      by_cases h1 : m.val ≤ v.val.length <;> simp [UScalar.le_equiv, h1]
  | Plateau =>
    rcases ko with _ | sk
    · simp [rel] at hr
    · cases sk <;> simp [rel] at hr
      obtain ⟨z, hz, hzv⟩ := rem_len v 2#usize (by simp)
      simp only [hz, bind_ok]
      by_cases hok : 2 ≤ v.val.length ∧ v.val.length % 2 = 0
      · have hc2 : ((Slice.len v ≥ 2#usize) && (z = 0#usize)) = true := by
          simp [UScalar.le_equiv, UScalar.eq_equiv, hzv, hok.1, hok.2]
        simp only [hc2, ↓reduceIte]
        unfold values.plateau
        rw [plateau_loop_spec v hmax v.val.length 0#usize true 0#u16 (by simp) (by simp)
          (by simpa using hok.2)]
        simp only [show (0#usize).val = 0 from rfl, show (0#u16).val = 0 from rfl,
          List.drop_zero, climbs_zero, Bool.true_and]
        simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hl]
        simp [hok.1, hok.2]
        split <;> simp_all
      · have hc2 : ¬ ((Slice.len v ≥ 2#usize) && (z = 0#usize)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.le_equiv, UScalar.eq_equiv,
            hzv, Slice.len_val]
          simpa using hok
        simp only [hc2, Bool.false_eq_true, ↓reduceIte]
        simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hl]
        have : (2 ≤ v.val.length && v.val.length % 2 == 0) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
          omega
        simp [this]
  | NodeType =>
    rcases ko with _ | sk
    · simp [rel] at hr
    · cases sk <;> simp [rel] at hr
      by_cases h1 : v.val.length = 1
      · have : Slice.len v = 1#usize := UScalar.eq_of_val_eq (by simpa using h1)
        simp only [this, ↓reduceIte, index0 v (by omega), bind_ok, one_octet v h1]
        rw [nodeType_case]
      · have : ¬ Slice.len v = 1#usize := fun e => h1 (by simpa using congrArg UScalar.val e)
        simp [this, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h1]
  | HostName =>
    rcases ko with _ | sk
    · simp [rel] at hr
    · cases sk <;> simp [rel] at hr
      by_cases h0 : v.val.length = 0
      · have : Slice.len v = 0#usize := UScalar.eq_of_val_eq (by simpa using h0)
        simp [this, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h0]
      · have : ¬ Slice.len v = 0#usize := fun e => h0 (by simpa using congrArg UScalar.val e)
        obtain ⟨r, hr', hrl, hrv⟩ := stripped_spec v
        simp only [this, ↓reduceIte, hr', bind_ok, host_chars_take v r hrl]
        simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hl, hrv, hostNames_take]
        have h1 : (1 ≤ v.val.length) = True := by simp; omega
        simp only [h1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split <;> simp_all
  | Netbios =>
    rcases ko with _ | sk
    · simp [rel] at hr
    · cases sk <;> simp [rel] at hr
      by_cases h0 : v.val.length = 0
      · have : Slice.len v = 0#usize := UScalar.eq_of_val_eq (by simpa using h0)
        simp [this, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h0]
      · have : ¬ Slice.len v = 0#usize := fun e => h0 (by simpa using congrArg UScalar.val e)
        obtain ⟨r, hr', hrl, hrv⟩ := stripped_spec v
        simp only [this, ↓reduceIte, hr', bind_ok, netbios_spec v r hrl hmax]
        simp only [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hl, hrv]
        have h1 : (1 ≤ v.val.length) = True := by simp; omega
        simp only [h1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split <;> simp_all

end Valid

end DhcpClient

#print axioms DhcpClient.Valid.valid_spec
