import DnsEngineRust.NameMatch

/-! # Names in wire form, read in place (step 5)

The zone set is literal octets, and every name in it is in uncompressed
wire form (RFC 1035 section 3.1): each label after its length octet, the
root octet last. `FlatAt bs at n` says the octets `bs` hold the name `n`
from `at` on. The engine's own names (`names.Name`) have the same form.

`same_name_spec`: on two such positions, `zones::same_name` is the spec's
`sameName` of the two names (RFC 1035 section 2.3.3: equal without ASCII
case). `below_spec`: `zones::below` is the spec's `below`. Labels may be
of any length from 1 to 255 octets (what one length octet can say), so
these also hold on names `Dns.Name.Valid` rejects, which the zone checks
read before rejecting them. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

namespace DnsEngineRust

/-- Labels a length octet can describe: 1 to 255 octets. -/
def FlatLabels (n : Dns.Name) : Prop := ∀ l ∈ n, 0 < l.length ∧ l.length < 256

/-- From `at'` on, the octets hold the name `n` in wire form. -/
def FlatAt (bs : List U8) (at' : Nat) (n : Dns.Name) : Prop :=
  FlatLabels n ∧ (bs.drop at').take (nameWire n).length = nameWire n

theorem FlatAt.bound {bs : List U8} {at' : Nat} {n : Dns.Name} (h : FlatAt bs at' n) :
    at' + (nameWire n).length ≤ bs.length := by
  have hl := congrArg List.length h.2
  simp only [List.length_take, List.length_drop] at hl
  have := nameWire_ne_nil n
  omega

theorem FlatAt.getD {bs : List U8} {at' : Nat} {n : Dns.Name} (h : FlatAt bs at' n) {i : Nat}
    (hi : i < (nameWire n).length) : bs.getD (at' + i) 0#u8 = (nameWire n).getD i 0#u8 :=
  getD_of_suffix h.2 hi

/-- The first octet of the root is 0. -/
theorem FlatAt.head_nil {bs : List U8} {at' : Nat} (h : FlatAt bs at' []) :
    bs.getD at' 0#u8 = 0#u8 := by
  have hg := h.getD (i := 0) (nameWire_ne_nil [])
  simp only [Nat.add_zero] at hg
  rw [hg]
  rfl

/-- The first octet of a name with labels is its first label's length. -/
theorem FlatAt.head_cons {bs : List U8} {at' : Nat} {l : Dns.Label} {ls : Dns.Name}
    (h : FlatAt bs at' (l :: ls)) : (bs.getD at' 0#u8).val = l.length := by
  have hg := h.getD (i := 0) (nameWire_ne_nil (l :: ls))
  simp only [Nat.add_zero] at hg
  rw [hg]
  have hl := h.1 l (List.mem_cons_self ..)
  simp only [nameWire, List.getD_cons_zero, natU8_val]
  exact Nat.mod_eq_of_lt hl.2

/-- The octet a successful index reads is the one `getD` names. -/
theorem index_getD {x : Slice U8} {here : Usize} {tag : U8} (hin : here.val < x.val.length)
    (h : tag = x.val[here.val]) : tag = x.val.getD here.val 0#u8 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin]
  simp [h]

/-- A `U8` whose value is a positive length is not 0. -/
theorem u8_ne_zero {tag : U8} {k : Nat} (hv : tag.val = k) (hk : 0 < k) : ¬ tag = 0#u8 := by
  intro h
  have h' := congrArg UScalar.val h
  have hz : (0#u8 : U8).val = 0 := rfl
  omega

theorem nameWire_cons_length (l : Dns.Label) (ls : Dns.Name) :
    (nameWire (l :: ls)).length = l.length + 1 + (nameWire ls).length := by
  simp [nameWire]; omega

/-- The rest of the name after its first label. -/
theorem FlatAt.tail {bs : List U8} {at' : Nat} {l : Dns.Label} {ls : Dns.Name}
    (h : FlatAt bs at' (l :: ls)) : FlatAt bs (at' + l.length + 1) ls := by
  obtain ⟨hv, ht⟩ := h
  refine ⟨fun x hx => hv x (List.mem_cons_of_mem _ hx), ?_⟩
  have hd := congrArg (List.drop (l.length + 1)) ht
  rw [List.drop_take, List.drop_drop, nameWire_cons_length,
    show l.length + 1 + (nameWire ls).length - (l.length + 1) = (nameWire ls).length by omega]
    at hd
  have hr : List.drop (l.length + 1) (nameWire (l :: ls)) = nameWire ls := by
    simp only [nameWire, List.drop_succ_cons]
    exact List.drop_left' (by simp)
  rw [hr] at hd
  rw [show at' + l.length + 1 = at' + (l.length + 1) by omega]
  exact hd

/-- Octet `i` of the first label. -/
theorem FlatAt.label {bs : List U8} {at' : Nat} {l : Dns.Label} {ls : Dns.Name}
    (h : FlatAt bs at' (l :: ls)) {i : Nat} (hi : i < l.length) :
    (bs.getD (at' + (i + 1)) 0#u8).val = (l.getD i 0).toNat := by
  rw [h.getD (by rw [nameWire_cons_length]; omega)]
  simp only [nameWire, List.getD_cons_succ]
  rw [List.getD_append _ _ _ _ (by simpa using hi), List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getD_eq_getElem?_getD]
  cases hx : l[i]? with
  | none => simp at hx; omega
  | some x => simp [toU8_val]

/-- A suffix of the name, `d` labels in. -/
theorem FlatAt.labels_drop {n : Dns.Name} (h : FlatLabels n) (d : Nat) : FlatLabels (n.drop d) :=
  fun l hl => h l (List.mem_of_mem_drop hl)

/-- `message::octet`: the octet, or 0 past the end. -/
theorem octet_getD (bytes : Slice U8) (at' : Usize) :
    message.octet bytes at' = ok (bytes.val.getD at'.val 0#u8) := by
  unfold message.octet
  by_cases h : at'.val < bytes.length
  · have hlt : at' < Slice.len bytes := by scalar_tac
    obtain ⟨v, hv, hvv⟩ := TableProofs.ok_of_spec (Slice.index_usize_spec bytes at' (by scalar_tac))
    simp only [hlt, ite_true, hv]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac)]
    simp [hvv]
  · have hlt : ¬ at' < Slice.len bytes := by scalar_tac
    simp only [hlt, ite_false]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by scalar_tac)]
    rfl

/-- Core's fold of one octet, as a number: `foldNat`. -/
theorem foldCase_val (b : U8) : (DomainNames.foldCase b).val = foldNat b.val := by
  unfold DomainNames.foldCase foldNat
  by_cases h : 65 ≤ b.val ∧ b.val ≤ 90
  · simp only [h, and_self, ite_true, Wire.byte_val]
    omega
  · simp only [h, ite_false]

/-- Core's `caseEqual` on two octet strings of one length: every octet
pair is equal after folding. -/
theorem caseEqual_iff (u v : List U8) (h : u.length = v.length) :
    DomainNames.caseEqual u v =
      decide (∀ i < u.length, foldNat (u.getD i 0#u8).val = foldNat (v.getD i 0#u8).val) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold DomainNames.caseEqual DomainNames.canonical
  rw [beq_iff_eq, List.ext_getElem_iff]
  simp only [List.length_map, h, true_and, List.getElem_map]
  constructor
  · intro hall i hi
    have he := congrArg UScalar.val (hall i (by omega) hi)
    rw [foldCase_val, foldCase_val] at he
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simpa using he
  · intro hall i hi hi'
    have he := hall i (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] at he
    apply UScalar.eq_of_val_eq
    rw [foldCase_val, foldCase_val]
    simpa using he

/-- The `n` octets from `a` on, read by `getD`. -/
theorem drop_take_getD (bs : List U8) (a n i : Nat) (hi : i < n) :
    ((bs.drop a).take n).getD i 0#u8 = bs.getD (a + i) 0#u8 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  simp only [hi, ↓reduceIte, List.getElem?_drop]

/-- `same_label` on the first labels of two names of one length: the
labels are equal without ASCII case (core's `case_equal` on the two label
bodies, `DomainNameProofs.case_equal_spec`). -/
theorem same_label_spec (x y : Slice U8) (here there : Usize) {l l' : Dns.Label}
    {ls ls' : Dns.Name} (hx : FlatAt x.val here.val (l :: ls)) (hy : FlatAt y.val there.val (l' :: ls'))
    (hlen : l.length = l'.length) :
    zones.same_label x here y there = ok (decide (Dns.Label.canon l = Dns.Label.canon l')) := by
  unfold zones.same_label
  have hbx := hx.bound
  have hby := hy.bound
  rw [nameWire_cons_length] at hbx hby
  have hhead := hx.head_cons
  have hl := (hx.1 l (List.mem_cons_self ..)).2
  have hnx : ¬ here ≥ Slice.len x := by scalar_tac
  have hny : ¬ there ≥ Slice.len y := by scalar_tac
  obtain ⟨tag, htag, htagv⟩ := TableProofs.ok_of_spec (Slice.index_usize_spec x here (by scalar_tac))
  have htg : tag = x.val.getD here.val 0#u8 := index_getD (by scalar_tac) htagv
  have hcast : (UScalar.cast .Usize tag).val = l.length := by
    rw [UScalar.cast_val_eq, htg, hhead]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  obtain ⟨a, ha, hav⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := here) (y := 1#usize) (by scalar_tac))
  obtain ⟨b, hb, hbv⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := there) (y := 1#usize) (by scalar_tac))
  replace hav : a.val = here.val + 1 := by simpa using hav
  replace hbv : b.val = there.val + 1 := by simpa using hbv
  obtain ⟨i4, hi4, hi4v⟩ := TableProofs.ok_of_spec (Usize.sub_spec (x := Slice.len x) (y := a) (by scalar_tac))
  obtain ⟨i6, hi6, hi6v⟩ := TableProofs.ok_of_spec (Usize.sub_spec (x := Slice.len y) (y := b) (by scalar_tac))
  have hgx : ¬ UScalar.cast .Usize tag > i4 := by scalar_tac
  have hgy : ¬ UScalar.cast .Usize tag > i6 := by scalar_tac
  obtain ⟨i7, hi7, hi7v⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := a) (y := UScalar.cast .Usize tag) (by scalar_tac))
  obtain ⟨i8, hi8, hi8v⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := b) (y := UScalar.cast .Usize tag) (by scalar_tac))
  obtain ⟨s, hs, hsv⟩ : ∃ s,
      core.slice.index.SliceIndexRangeUsizeSlice.index { start := a, «end» := i7 } x = ok s ∧
      s.val = (x.val.drop a.val).take (i7.val - a.val) := by
    have hh := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      (α := U8) { start := a, «end» := i7 } x (by scalar_tac) (by scalar_tac)
    cases he : core.slice.index.SliceIndexRangeUsizeSlice.index
        { start := a, «end» := i7 } x <;> simp_all
    simp [List.slice]
  obtain ⟨s1, hs1, hs1v⟩ : ∃ s1,
      core.slice.index.SliceIndexRangeUsizeSlice.index { start := b, «end» := i8 } y = ok s1 ∧
      s1.val = (y.val.drop b.val).take (i8.val - b.val) := by
    have hh := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      (α := U8) { start := b, «end» := i8 } y (by scalar_tac) (by scalar_tac)
    cases he : core.slice.index.SliceIndexRangeUsizeSlice.index
        { start := b, «end» := i8 } y <;> simp_all
    simp [List.slice]
  simp only [hnx, hny, ↓reduceIte, htag, lift, bind_ok, ha, hb, hi4, hi6, hgx, hgy, hi7, hi8,
    Slice.index_SliceIndexRangeUsizeSliceInst, hs, hs1, DomainNameProofs.case_equal_spec]
  have hn7 : i7.val - a.val = l.length := by rw [hi7v, hcast]; omega
  have hn8 : i8.val - b.val = l.length := by rw [hi8v, hcast]; omega
  rw [hsv, hs1v, hn7, hn8]
  have hlx : ((x.val.drop a.val).take l.length).length = l.length := by
    simp only [List.length_take, List.length_drop]; omega
  have hly : ((y.val.drop b.val).take l.length).length = l.length := by
    simp only [List.length_take, List.length_drop]; omega
  rw [caseEqual_iff _ _ (by rw [hlx, hly]), hlx]
  congr 1
  simp only [decide_eq_decide]
  rw [canon_eq_iff rfl hlen.symm]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  rw [drop_take_getD _ _ _ _ hi, drop_take_getD _ _ _ _ hi, hav, hbv,
    show here.val + 1 + i = here.val + (i + 1) by omega,
    show there.val + 1 + i = there.val + (i + 1) by omega,
    hx.label hi, hy.label (by omega)]

theorem canon_cons_eq (l l' : Dns.Label) (ls ls' : Dns.Name) :
    (Dns.Name.canon (l :: ls) == Dns.Name.canon (l' :: ls')) =
      (decide (Dns.Label.canon l = Dns.Label.canon l') && (Dns.Name.canon ls == Dns.Name.canon ls')) := by
  simp only [Dns.Name.canon, List.map_cons]
  by_cases h : Dns.Label.canon l = Dns.Label.canon l' <;> simp [h]

theorem canon_ne_of_length {l l' : Dns.Label} (h : l.length ≠ l'.length) :
    Dns.Label.canon l ≠ Dns.Label.canon l' := by
  intro he
  apply h
  have := congrArg List.length he
  simpa [Dns.Label.canon] using this

/-- A position holding a name is inside the octets: `same_name` reads its
first octet by index. -/
theorem index_in (y : Slice U8) (there : Usize) {m : Dns.Name} (hy : FlatAt y.val there.val m) :
    (¬ there ≥ Slice.len y) ∧ Slice.index_usize y there = ok (y.val.getD there.val 0#u8) := by
  have hb := hy.bound
  have hn := nameWire_ne_nil m
  have hlt : there.val < y.val.length := by omega
  obtain ⟨v, hv, hvv⟩ := TableProofs.ok_of_spec (Slice.index_usize_spec y there (by scalar_tac))
  refine ⟨by scalar_tac, ?_⟩
  rw [hv, index_getD hlt hvv]

/-- `same_name`'s loop from two positions holding names: `sameName`. -/
theorem same_name_loop_spec (x y : Slice U8) :
    ∀ (n m : Dns.Name) (here there : Usize), FlatAt x.val here.val n → FlatAt y.val there.val m →
      zones.same_name_loop x y here there = ok (DnsEngine.sameName n m) := by
  intro n
  induction n with
  | nil =>
    intro m here there hx hy
    have hbx := hx.bound
    have hhx := hx.head_nil
    rw [zones.same_name_loop]
    have hin : here < Slice.len x := by simp [nameWire] at hbx; scalar_tac
    obtain ⟨tag, htag, htagv⟩ := TableProofs.ok_of_spec (Slice.index_usize_spec x here (by scalar_tac))
    have htg : tag = x.val.getD here.val 0#u8 := index_getD (by scalar_tac) htagv
    have h0 : tag = 0#u8 := by rw [htg, hhx]
    obtain ⟨hny, hiy⟩ := index_in y there hy
    simp only [hin, htag, hny, ↓reduceIte, hiy, bind_ok]
    cases m with
    | nil =>
      have hy0 : y.val.getD there.val 0#u8 = 0#u8 := hy.head_nil
      rw [hy0, h0]
      simp [DnsEngine.sameName, Dns.Name.canon]
    | cons l' ls' =>
      have hl' := (hy.1 l' (List.mem_cons_self ..)).1
      have hhy := hy.head_cons
      have hne : (y.val.getD there.val 0#u8 != tag) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h
        rw [h0] at h
        exact u8_ne_zero hhy hl' h
      simp only [hne, ite_true]
      simp [DnsEngine.sameName, Dns.Name.canon]
  | cons l ls ih =>
    intro m here there hx hy
    have hbx := hx.bound
    have hby := hy.bound
    rw [nameWire_cons_length] at hbx
    have hhx := hx.head_cons
    have hl := hx.1 l (List.mem_cons_self ..)
    rw [zones.same_name_loop]
    have hin : here < Slice.len x := by scalar_tac
    obtain ⟨tag, htag, htagv⟩ := TableProofs.ok_of_spec (Slice.index_usize_spec x here (by scalar_tac))
    have htg : tag = x.val.getD here.val 0#u8 := index_getD (by scalar_tac) htagv
    have htv : tag.val = l.length := by rw [htg, hhx]
    obtain ⟨hny, hiy⟩ := index_in y there hy
    simp only [hin, htag, hny, ↓reduceIte, hiy, bind_ok]
    cases m with
    | nil =>
      have hy0 : y.val.getD there.val 0#u8 = 0#u8 := hy.head_nil
      have hne : (y.val.getD there.val 0#u8 != tag) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h
        rw [hy0] at h
        exact u8_ne_zero htv hl.1 h.symm
      simp only [hne, ite_true]
      simp [DnsEngine.sameName, Dns.Name.canon]
    | cons l' ls' =>
      have hhy := hy.head_cons
      by_cases hlen : l'.length = l.length
      · have heq : (y.val.getD there.val 0#u8 != tag) = false := by
          simp only [bne_eq_false_iff_eq]
          apply UScalar.eq_of_val_eq; rw [hhy, htv, hlen]
        have h0 : ¬ tag = 0#u8 := u8_ne_zero htv hl.1
        rw [nameWire_cons_length] at hby
        simp only [heq, Bool.false_eq_true, ite_false, h0]
        rw [same_label_spec x y here there hx hy hlen.symm]
        rw [DnsEngine.sameName, canon_cons_eq]
        by_cases hc : Dns.Label.canon l = Dns.Label.canon l'
        · simp only [hc, decide_true, ite_true, Bool.true_and, lift, bind_ok]
          have hcast : (UScalar.cast .Usize tag).val = l.length := by
            rw [UScalar.cast_val_eq, htv]
            exact Nat.mod_eq_of_lt (by scalar_tac)
          obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec
            (Usize.add_spec (x := UScalar.cast .Usize tag) (y := 1#usize) (by scalar_tac))
          obtain ⟨h1, hh1, hh1v⟩ := TableProofs.ok_of_spec
            (Usize.add_spec (x := here) (y := i3) (by scalar_tac))
          obtain ⟨t1, ht1, ht1v⟩ := TableProofs.ok_of_spec
            (Usize.add_spec (x := there) (y := i3) (by scalar_tac))
          simp only [hi3, hh1, ht1, bind_ok]
          have hx' := hx.tail
          have hy' := hy.tail
          rw [ih ls' h1 t1 (by rw [hh1v, hi3v, hcast]; simpa [Nat.add_assoc] using hx')
            (by rw [ht1v, hi3v, hcast, ← hlen]; simpa [Nat.add_assoc] using hy')]
          rfl
        · simp [hc]
      · have hne : (y.val.getD there.val 0#u8 != tag) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro h
          have := congrArg UScalar.val h
          rw [hhy, htv] at this
          exact hlen this
        simp only [hne, ite_true]
        rw [DnsEngine.sameName, canon_cons_eq]
        simp [canon_ne_of_length (Ne.symm hlen)]

/-- `same_name`: `sameName` of the names at the two positions. -/
theorem same_name_spec (x y : Slice U8) (a b : Usize) {n m : Dns.Name}
    (hx : FlatAt x.val a.val n) (hy : FlatAt y.val b.val m) :
    zones.same_name x a y b = ok (DnsEngine.sameName n m) :=
  same_name_loop_spec x y n m a b hx hy

/-- `labels`' loop counts the labels before the root. -/
theorem labels_loop_spec (x : Slice U8) :
    ∀ (n : Dns.Name) (here count : Usize), FlatAt x.val here.val n →
      count.val + n.length ≤ Usize.max →
      ∃ c : Usize, zones.labels_loop x here count = ok c ∧ c.val = count.val + n.length := by
  intro n
  induction n with
  | nil =>
    intro here count hx hc
    have hbx := hx.bound
    have hhx := hx.head_nil
    rw [zones.labels_loop]
    have hin : here < Slice.len x := by simp [nameWire] at hbx; scalar_tac
    obtain ⟨tag, htag, htagv⟩ := TableProofs.ok_of_spec (Slice.index_usize_spec x here (by scalar_tac))
    have h0 : tag = 0#u8 := by rw [index_getD (by scalar_tac) htagv, hhx]
    simp only [hin, ite_true, htag, bind_ok, h0]
    exact ⟨count, rfl, by simp⟩
  | cons l ls ih =>
    intro here count hx hc
    have hbx := hx.bound
    rw [nameWire_cons_length] at hbx
    have hhx := hx.head_cons
    have hl := hx.1 l (List.mem_cons_self ..)
    rw [zones.labels_loop]
    have hin : here < Slice.len x := by scalar_tac
    obtain ⟨tag, htag, htagv⟩ := TableProofs.ok_of_spec (Slice.index_usize_spec x here (by scalar_tac))
    have htv : tag.val = l.length := by rw [index_getD (by scalar_tac) htagv, hhx]
    have h0 : ¬ tag = 0#u8 := u8_ne_zero htv hl.1
    have hcast : (UScalar.cast .Usize tag).val = l.length := by
      rw [UScalar.cast_val_eq, htv]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    simp only [hin, ite_true, htag, bind_ok, h0, ite_false, lift]
    obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := UScalar.cast .Usize tag) (y := 1#usize) (by scalar_tac))
    obtain ⟨h1, hh1, hh1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := here) (y := i2) (by scalar_tac))
    obtain ⟨c1, hc1, hc1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := count) (y := 1#usize) (by simp at hc; scalar_tac))
    simp only [hi2, hh1, hc1, bind_ok]
    obtain ⟨c, hc', hcv⟩ := ih h1 c1 (by rw [hh1v, hi2v, hcast]; simpa [Nat.add_assoc] using hx.tail)
      (by simp at hc; rw [hc1v]; simp; omega)
    exact ⟨c, hc', by rw [hcv, hc1v]; simp; omega⟩

/-- `skip`'s loop: after `d` more labels the octets hold the rest of the
name. -/
theorem skip_loop_spec (x : Slice U8) (nn : Usize) :
    ∀ (d : Nat) (n : Dns.Name) (here k : Usize), FlatAt x.val here.val n → d ≤ n.length →
      nn.val = k.val + d →
      ∃ p : Usize, zones.skip_loop x nn here k = ok p ∧ FlatAt x.val p.val (n.drop d) := by
  intro d
  induction d with
  | zero =>
    intro n here k hx _ hk
    rw [zones.skip_loop]
    have hnot : ¬ k < nn := by scalar_tac
    simp only [hnot, ite_false]
    exact ⟨here, rfl, hx⟩
  | succ d ih =>
    intro n here k hx hd hk
    cases n with
    | nil => simp at hd
    | cons l ls =>
      have hbx := hx.bound
      rw [nameWire_cons_length] at hbx
      have hhx := hx.head_cons
      have hl := hx.1 l (List.mem_cons_self ..)
      rw [zones.skip_loop]
      have hlt : k < nn := by scalar_tac
      have hcast : (UScalar.cast .Usize (x.val.getD here.val 0#u8)).val = l.length := by
        rw [UScalar.cast_val_eq, hhx]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      simp only [hlt, ite_true, octet_getD, lift, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := UScalar.cast .Usize (x.val.getD here.val 0#u8)) (y := 1#usize)
          (by scalar_tac))
      obtain ⟨h1, hh1, hh1v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := here) (y := i2) (by scalar_tac))
      obtain ⟨k1, hk1, hk1v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      simp only [hi2, hh1, hk1, bind_ok]
      obtain ⟨p, hp, hpf⟩ := ih ls h1 k1 (by rw [hh1v, hi2v, hcast]; simpa [Nat.add_assoc] using hx.tail)
        (by simp at hd; omega) (by rw [hk1v]; simp; omega)
      exact ⟨p, hp, by simpa using hpf⟩

/-- `below`: the spec's `below` of the names at the two positions. -/
theorem below_spec (x y : Slice U8) (a b : Usize) {n m : Dns.Name}
    (hx : FlatAt x.val a.val n) (hy : FlatAt y.val b.val m) :
    zones.below x a y b = ok (DnsEngine.below n m) := by
  have hnx : n.length ≤ x.val.length := by
    have := hx.bound; rw [nameWire_length] at this; have := length_lt_wireLength n; omega
  have hmy : m.length ≤ y.val.length := by
    have := hy.bound; rw [nameWire_length] at this; have := length_lt_wireLength m; omega
  unfold zones.below zones.labels
  obtain ⟨cn, hcn, hcnv⟩ := labels_loop_spec x n a 0#usize hx (by simp; scalar_tac)
  obtain ⟨cm, hcm, hcmv⟩ := labels_loop_spec y m b 0#usize hy (by simp; scalar_tac)
  rw [hcn, hcm]
  simp only [bind_ok]
  unfold DnsEngine.below
  by_cases hgt : m.length > n.length
  · have hg : cm > cn := by scalar_tac
    simp only [hg, ite_true]
    simp [show ¬ m.length ≤ n.length by omega]
  · have hg : ¬ cm > cn := by scalar_tac
    simp only [hg, ite_false]
    obtain ⟨d, hd, hdv⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := cn) (y := cm) (by scalar_tac))
    simp only [hd, bind_ok]
    obtain ⟨p, hp, hpf⟩ := skip_loop_spec x d (n.length - m.length) n a 0#usize hx (by omega)
      (by simp; omega)
    unfold zones.skip
    rw [hp, bind_ok, same_name_spec x y p b hpf hy]
    simp [show m.length ≤ n.length by omega]

end DnsEngineRust

#print axioms DnsEngineRust.same_name_spec
#print axioms DnsEngineRust.below_spec
