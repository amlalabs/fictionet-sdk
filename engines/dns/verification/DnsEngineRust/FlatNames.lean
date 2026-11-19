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

theorem foldNat_lt (b : U8) : foldNat b.val < 256 := by
  unfold foldNat
  split <;> scalar_tac

theorem fold_ok (b : U8) :
    fictionet_core.domain_names.fold_case b = ok (natU8 (foldNat b.val)) := by
  obtain ⟨v, hv, hvv⟩ := fold_spec b
  rw [hv]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [natU8_val, ← hvv]
  exact (Nat.mod_eq_of_lt (by scalar_tac)).symm

/-- `natU8` is one to one on folded octets. -/
theorem natU8_fold_inj (a b : U8) :
    natU8 (foldNat a.val) = natU8 (foldNat b.val) ↔ foldNat a.val = foldNat b.val := by
  constructor
  · intro h
    have h' := congrArg UScalar.val h
    rw [natU8_val, natU8_val, Nat.mod_eq_of_lt (by simpa using foldNat_lt a),
      Nat.mod_eq_of_lt (by simpa using foldNat_lt b)] at h'
    exact h'
  · intro h; rw [h]

/-- The loop of `same_label`: octets `k` to `tag` after `here` and after
`there` agree after ASCII case folding. -/
theorem same_label_loop_spec (x y : Slice U8) (here there tag : Usize) (htag : tag.val < 256)
    (hh : here.val + tag.val ≤ Usize.max) (ht : there.val + tag.val ≤ Usize.max) :
    ∀ n (k : Usize), tag.val + 1 - k.val = n → k.val ≤ tag.val + 1 →
    zones.same_label_loop x here y there tag k =
      ok (decide (∀ j, k.val ≤ j → j ≤ tag.val →
        foldNat (x.val.getD (here.val + j) 0#u8).val =
          foldNat (y.val.getD (there.val + j) 0#u8).val)) := by
  intro n
  induction n with
  | zero =>
    intro k hn hk
    rw [zones.same_label_loop]
    have hnot : ¬ k ≤ tag := by scalar_tac
    simp only [hnot, ite_false]
    congr 1
    symm
    simp only [decide_eq_true_eq]
    intro j h1 h2
    omega
  | succ n ih =>
    intro k hn hk
    rw [zones.same_label_loop]
    have hle : k ≤ tag := by scalar_tac
    simp only [hle, ite_true]
    obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := here) (y := k) (by scalar_tac))
    obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := there) (y := k) (by scalar_tac))
    simp only [hi, hi3, octet_getD, fold_ok, bind_ok]
    have hkk : (natU8 (foldNat (x.val.getD i.val 0#u8).val) =
        natU8 (foldNat (y.val.getD i3.val 0#u8).val)) ↔
        foldNat (x.val.getD (here.val + k.val) 0#u8).val =
          foldNat (y.val.getD (there.val + k.val) 0#u8).val := by
      rw [hiv, hi3v]
      exact natU8_fold_inj _ _
    by_cases heq : foldNat (x.val.getD (here.val + k.val) 0#u8).val =
        foldNat (y.val.getD (there.val + k.val) 0#u8).val
    · have heq' := hkk.mpr heq
      obtain ⟨k1, hk1, hk1v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      simp only [heq', bne_self_eq_false, Bool.false_eq_true, ite_false, hk1, bind_ok]
      rw [ih k1 (by simp at hk1v; omega) (by simp at hk1v; omega)]
      congr 1
      simp only [decide_eq_decide]
      simp at hk1v
      constructor
      · intro hall j h1 h2
        by_cases hj : j = k.val
        · subst hj; exact heq
        · exact hall j (by omega) h2
      · intro hall j h1 h2
        exact hall j (by omega) h2
    · have hne : (natU8 (foldNat (x.val.getD i.val 0#u8).val) !=
          natU8 (foldNat (y.val.getD i3.val 0#u8).val)) = true := by
        simpa using fun h => heq (hkk.mp h)
      simp only [hne, ite_true]
      congr 1
      symm
      simp only [decide_eq_false_iff_not, not_forall]
      exact ⟨k.val, le_refl _, by omega, heq⟩

/-- `same_label` on the first labels of two names of one length: the
labels are equal without ASCII case. -/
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
  have hcast : (UScalar.cast .Usize (x.val.getD here.val 0#u8)).val = l.length := by
    rw [UScalar.cast_val_eq, hhead]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  simp only [octet_getD, lift, bind_ok]
  rw [same_label_loop_spec x y here there _ (by rw [hcast]; omega) (by rw [hcast]; scalar_tac)
    (by rw [hcast]; scalar_tac) _ 1#usize rfl (by rw [hcast]; simp)]
  congr 1
  simp only [decide_eq_decide, hcast]
  rw [canon_eq_iff rfl hlen.symm]
  constructor
  · intro h i hi
    have := h (i + 1) (by simp) (by omega)
    rw [hx.label hi, hy.label (by omega)] at this
    exact this
  · intro h j h1 h2
    have := h (j - 1) (by simp at h1; omega)
    rw [← hx.label (by simp at h1; omega), ← hy.label (by simp at h1; omega)] at this
    rwa [show j - 1 + 1 = j by simp at h1; omega] at this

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
    simp only [hin, ite_true, htag, octet_getD, bind_ok]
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
    simp only [hin, ite_true, htag, octet_getD, bind_ok]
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
