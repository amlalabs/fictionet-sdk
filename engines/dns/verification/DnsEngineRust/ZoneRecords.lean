import DnsEngineRust.FlatNames
import DnsEngineRust.Reply

/-! # A zone record's owner and fixed fields (step 5)

The zone set is literal octets. A record in it is its owner name in wire
form, TYPE (2 octets), CLASS (2), TTL (4), the RDATA length (4, so that
literal RDATA of 2^16 octets or more can be written and then refused) and
the literal RDATA (`DnsEngine.flatRData`). `RecordAt bs at' r` says the
octets `bs` hold `r` that way from `at'` on.

`valid_name_spec`: `zones::valid_name` decides `Dns.Name.Valid` of a name
in wire form (labels of 1 to 255 octets can be written; 1 to 63 are
valid, and the whole name is at most 255 octets). `name_end_spec`:
`zones::name_end` is the position after the root octet.
`record_fields_ok_spec`: `zones::record_fields_ok` decides the clauses of
`Zone.Valid`'s per-record conjunct that read only the owner and the fixed
fields: a valid owner below the origin, the zone's CLASS, a TTL of at most
2^31 - 1, a TYPE other than OPT and the query-only 251 to 255. The other
two clauses of that conjunct, `A6PadsOnLoad` and `RDataOnLoad`, read the
RDATA. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

namespace DnsEngineRust

/-- A 16-bit field, most significant octet first. -/
def be16W (v : Nat) : List U8 := [natU8 (v / 256), natU8 v]

/-- A 32-bit field, most significant octet first. -/
def be32W (v : Nat) : List U8 := [natU8 (v / 2 ^ 24), natU8 (v / 2 ^ 16), natU8 (v / 256), natU8 v]

/-- The fixed fields after a record's owner in the zone set. -/
def fieldsWire (r : Dns.RR) : List U8 :=
  be16W r.type.val ++ be16W r.rclass.val ++ be32W r.ttlRaw.val ++
    be32W (DnsEngine.flatRData r.rdata).length

/-- A record in the zone set: owner, fixed fields, literal RDATA. -/
def recordWire (r : Dns.RR) : List U8 :=
  nameWire r.name ++ (fieldsWire r ++ (DnsEngine.flatRData r.rdata).map toU8)

/-- From `at'` on, the octets hold the record `r` in the zone set's layout. -/
def RecordAt (bs : List U8) (at' : Nat) (r : Dns.RR) : Prop :=
  FlatLabels r.name ∧ (bs.drop at').take (recordWire r).length = recordWire r

theorem fieldsWire_length (r : Dns.RR) : (fieldsWire r).length = 12 := by
  simp [fieldsWire, be16W, be32W]

/-- The front part of octets that hold `u ++ v`. -/
theorem take_front {bs u v : List U8} {p : Nat} (h : (bs.drop p).take (u ++ v).length = u ++ v) :
    (bs.drop p).take u.length = u := by
  have := congrArg (List.take u.length) h
  rw [List.take_take, List.take_left' rfl] at this
  rwa [show min u.length (u ++ v).length = u.length by simp] at this

/-- The back part of octets that hold `u ++ v`. -/
theorem take_back {bs u v : List U8} {p : Nat} (h : (bs.drop p).take (u ++ v).length = u ++ v) :
    (bs.drop (p + u.length)).take v.length = v := by
  have := congrArg (List.drop u.length) h
  rw [List.drop_take, List.drop_drop, List.drop_left' rfl,
    show (u ++ v).length - u.length = v.length by simp] at this
  exact this

theorem RecordAt.name {bs : List U8} {at' : Nat} {r : Dns.RR} (h : RecordAt bs at' r) :
    FlatAt bs at' r.name :=
  ⟨h.1, take_front h.2⟩

theorem RecordAt.fields {bs : List U8} {at' : Nat} {r : Dns.RR} (h : RecordAt bs at' r) :
    (bs.drop (at' + (nameWire r.name).length)).take (fieldsWire r).length = fieldsWire r :=
  take_front (take_back h.2)

theorem RecordAt.bound {bs : List U8} {at' : Nat} {r : Dns.RR} (h : RecordAt bs at' r) :
    at' + (nameWire r.name).length + 12 ≤ bs.length := by
  have hl := congrArg List.length h.fields
  simp only [List.length_take, List.length_drop, fieldsWire_length] at hl
  omega

/-- The octet `i` of the fixed fields. -/
theorem RecordAt.field {bs : List U8} {at' : Nat} {r : Dns.RR} (h : RecordAt bs at' r) {i : Nat}
    (hi : i < 12) :
    bs.getD (at' + (nameWire r.name).length + i) 0#u8 = (fieldsWire r).getD i 0#u8 :=
  getD_of_suffix h.fields (by rw [fieldsWire_length]; exact hi)

/-- `Dns.octet` of the view is the octet's value. -/
theorem octet_view (x : Slice U8) (i : Nat) :
    Dns.octet (octetsView x) i = (x.val.getD i 0#u8).val := by
  unfold Dns.octet octetsView
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hx : x.val[i]? with
  | none => rfl
  | some b =>
    simp only [Option.map_some, Option.getD_some]
    have : b.val < 256 := by scalar_tac
    simp [Nat.mod_eq_of_lt this]

/-- `message::be16` at a field written `be16W v`, `v` below 2^16: `v`. -/
theorem be16_at (x : Slice U8) (p : Usize) {v : Nat} (hv : v < 2 ^ 16)
    (h0 : x.val.getD p.val 0#u8 = natU8 (v / 256)) (h1 : x.val.getD (p.val + 1) 0#u8 = natU8 v)
    (hp : p.val + 1 ≤ Usize.max) :
    ∃ k : U16, message.be16 x p = ok k ∧ k.val = v := by
  obtain ⟨k, hk, hkv⟩ := be16_spec x p hp
  refine ⟨k, hk, ?_⟩
  rw [hkv, octet_view, octet_view, h0, h1, natU8_val, natU8_val]
  omega

/-! ## Validity of a name in wire form -/

instance (l : Dns.Label) : Decidable (Dns.Label.Valid l) := by
  unfold Dns.Label.Valid; infer_instance

instance (n : Dns.Name) : Decidable (Dns.Name.Valid n) := by
  unfold Dns.Name.Valid; infer_instance

theorem wireLength_cons (l : Dns.Label) (ls : Dns.Name) :
    Dns.Name.wireLength (l :: ls) = l.length + 1 + Dns.Name.wireLength ls := rfl

/-- `valid_name`'s loop at a name `n`, with `here - a` octets of valid
labels before it: the labels of `n` are valid and the whole is at most
255 octets. -/
theorem valid_name_loop_spec (x : Slice U8) (a : Usize) :
    ∀ (n : Dns.Name) (here : Usize), FlatAt x.val here.val n → a.val ≤ here.val →
      zones.valid_name_loop x a here =
        ok (decide ((∀ l ∈ n, Dns.Label.Valid l) ∧
          here.val - a.val + Dns.Name.wireLength n ≤ 255)) := by
  intro n
  induction n with
  | nil =>
    intro here hx ha
    have hbx := hx.bound
    have hhx := hx.head_nil
    rw [zones.valid_name_loop]
    have hin : here < Slice.len x := by simp [nameWire] at hbx; scalar_tac
    obtain ⟨tag, htag, htagv⟩ := TableProofs.ok_of_spec (Slice.index_usize_spec x here (by scalar_tac))
    have htg : tag = x.val.getD here.val 0#u8 := index_getD (by scalar_tac) htagv
    have h0 : tag = 0#u8 := by rw [htg, hhx]
    obtain ⟨d, hd, hdv⟩ := TableProofs.ok_of_spec (Usize.sub_spec (x := here) (y := a) ha)
    simp only [hin, ite_true, htag, h0, bind_ok, hd]
    congr 1
    simp only [Dns.Name.wireLength, List.foldr_nil, List.not_mem_nil, false_implies,
      implies_true, true_and, decide_eq_decide]
    constructor
    · intro h; scalar_tac
    · intro h; scalar_tac
  | cons l ls ih =>
    intro here hx ha
    have hbx := hx.bound
    rw [nameWire_cons_length] at hbx
    have hhx := hx.head_cons
    have hl := hx.1 l (List.mem_cons_self ..)
    rw [zones.valid_name_loop]
    have hin : here < Slice.len x := by scalar_tac
    obtain ⟨tag, htag, htagv⟩ := TableProofs.ok_of_spec (Slice.index_usize_spec x here (by scalar_tac))
    have htg : tag = x.val.getD here.val 0#u8 := index_getD (by scalar_tac) htagv
    have htv : tag.val = l.length := by rw [htg, hhx]
    have h0 : ¬ tag = 0#u8 := u8_ne_zero htv hl.1
    simp only [hin, ite_true, htag, h0, ite_false, bind_ok]
    by_cases hbig : tag > 63#u8
    · simp only [hbig, ite_true]
      congr 1
      symm
      simp only [decide_eq_false_iff_not, not_and]
      intro hall
      have := (hall l (List.mem_cons_self ..)).2
      scalar_tac
    · simp only [hbig, ite_false, lift, bind_ok]
      have hcast : (UScalar.cast .Usize tag).val = l.length := by
        rw [UScalar.cast_val_eq, htv]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := UScalar.cast .Usize tag) (y := 1#usize) (by scalar_tac))
      obtain ⟨h1, hh1, hh1v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := here) (y := i2) (by scalar_tac))
      simp only [hi2, hh1, bind_ok]
      have hx' := hx.tail
      rw [ih h1 (by rw [hh1v, hi2v, hcast]; simpa [Nat.add_assoc] using hx')
        (by rw [hh1v]; omega)]
      congr 1
      have hlv : Dns.Label.Valid l := ⟨hl.1, by scalar_tac⟩
      simp only [decide_eq_decide, List.forall_mem_cons, wireLength_cons]
      rw [hh1v, hi2v, hcast, show (1#usize : Usize).val = 1 from rfl]
      constructor
      · rintro ⟨hall, hle⟩; exact ⟨⟨hlv, hall⟩, by omega⟩
      · rintro ⟨⟨-, hall⟩, hle⟩; exact ⟨hall, by omega⟩

/-- `valid_name`: `Dns.Name.Valid` of the name at `a`. -/
theorem valid_name_spec (x : Slice U8) (a : Usize) {n : Dns.Name} (hx : FlatAt x.val a.val n) :
    zones.valid_name x a = ok (decide (Dns.Name.Valid n)) := by
  unfold zones.valid_name
  rw [valid_name_loop_spec x a n a hx (le_refl _)]
  congr 1
  simp only [Nat.sub_self, Nat.zero_add, Dns.Name.Valid]

/-- `name_end`'s loop: the position after the root octet. -/
theorem name_end_loop_spec (x : Slice U8) :
    ∀ (n : Dns.Name) (here : Usize), FlatAt x.val here.val n →
      ∃ e : Usize, zones.name_end_loop x here = ok e ∧
        e.val = here.val + Dns.Name.wireLength n := by
  intro n
  induction n with
  | nil =>
    intro here hx
    have hbx := hx.bound
    have hhx := hx.head_nil
    rw [zones.name_end_loop]
    have hin : here < Slice.len x := by simp [nameWire] at hbx; scalar_tac
    obtain ⟨tag, htag, htagv⟩ := TableProofs.ok_of_spec (Slice.index_usize_spec x here (by scalar_tac))
    have htg : tag = x.val.getD here.val 0#u8 := index_getD (by scalar_tac) htagv
    have h0 : tag = 0#u8 := by rw [htg, hhx]
    obtain ⟨e, he, hev⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := here) (y := 1#usize) (by scalar_tac))
    simp only [hin, ite_true, htag, h0, bind_ok]
    exact ⟨e, he, by rw [hev]; rfl⟩
  | cons l ls ih =>
    intro here hx
    have hbx := hx.bound
    rw [nameWire_cons_length] at hbx
    have hhx := hx.head_cons
    have hl := hx.1 l (List.mem_cons_self ..)
    rw [zones.name_end_loop]
    have hin : here < Slice.len x := by scalar_tac
    obtain ⟨tag, htag, htagv⟩ := TableProofs.ok_of_spec (Slice.index_usize_spec x here (by scalar_tac))
    have htg : tag = x.val.getD here.val 0#u8 := index_getD (by scalar_tac) htagv
    have htv : tag.val = l.length := by rw [htg, hhx]
    have h0 : ¬ tag = 0#u8 := u8_ne_zero htv hl.1
    simp only [hin, ite_true, htag, h0, ite_false, bind_ok, lift]
    have hcast : (UScalar.cast .Usize tag).val = l.length := by
      rw [UScalar.cast_val_eq, htv]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := UScalar.cast .Usize tag) (y := 1#usize) (by scalar_tac))
    obtain ⟨h1, hh1, hh1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := here) (y := i2) (by scalar_tac))
    simp only [hi2, hh1, bind_ok]
    have hx' := hx.tail
    obtain ⟨e, he, hev⟩ := ih h1 (by rw [hh1v, hi2v, hcast]; simpa [Nat.add_assoc] using hx')
    refine ⟨e, he, ?_⟩
    rw [hev, hh1v, hi2v, hcast, wireLength_cons]
    have h1v : (1#usize : Usize).val = 1 := rfl
    rw [h1v]
    omega

/-- `name_end`: the position after the name's root octet. -/
theorem name_end_spec (x : Slice U8) (a : Usize) {n : Dns.Name} (hx : FlatAt x.val a.val n) :
    ∃ e : Usize, zones.name_end x a = ok e ∧ e.val = a.val + (nameWire n).length := by
  rw [nameWire_length]
  exact name_end_loop_spec x n a hx

/-! ## One record's owner and fixed fields -/

/-- The clauses of `Zone.Valid`'s per-record conjunct that read only the
owner and the fixed fields, for a zone with origin `o` and CLASS `cls`. -/
def RecordFieldsOk (o : Dns.Name) (cls : Nat) (r : Dns.RR) : Prop :=
  Dns.Name.Valid r.name ∧ DnsEngine.below r.name o = true ∧ r.rclass.val = cls ∧
    r.ttlRaw.val ≤ 2 ^ 31 - 1 ∧ r.type.val ≠ 41 ∧ ¬ (251 ≤ r.type.val ∧ r.type.val ≤ 255)

instance (o : Dns.Name) (cls : Nat) (r : Dns.RR) : Decidable (RecordFieldsOk o cls r) := by
  unfold RecordFieldsOk; infer_instance

/-- `record_fields_ok` on a record of the zone set whose zone origin is at
`origin`: exactly `RecordFieldsOk`. -/
theorem record_fields_ok_spec (x : Slice U8) (at' origin : Usize) (cls : U16) {r : Dns.RR}
    {o : Dns.Name} (hr : RecordAt x.val at'.val r) (ho : FlatAt x.val origin.val o) :
    zones.record_fields_ok x at' origin cls = ok (decide (RecordFieldsOk o cls.val r)) := by
  have hb := hr.bound
  have hlen : x.val.length ≤ Usize.max := by scalar_tac
  unfold zones.record_fields_ok
  obtain ⟨e, he, hev⟩ := name_end_spec x at' hr.name
  have hf : ∀ i, i < 12 → x.val.getD (e.val + i) 0#u8 = (fieldsWire r).getD i 0#u8 := by
    intro i hi; rw [hev]; exact hr.field hi
  obtain ⟨kind, hk, hkv⟩ := be16_at x e r.type.isLt
    (by simpa [fieldsWire, be16W] using hf 0 (by omega))
    (by simpa [fieldsWire, be16W] using hf 1 (by omega)) (by omega)
  rw [he, bind_ok, hk, bind_ok, valid_name_spec x at' hr.name]
  simp only [bind_ok]
  by_cases hv : Dns.Name.Valid r.name
  · simp only [hv, decide_true, ite_true]
    rw [below_spec x x at' origin hr.name ho]
    by_cases hbl : DnsEngine.below r.name o = true
    · simp only [hbl]
      obtain ⟨e2, he2, he2v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := e) (y := 2#usize) (by scalar_tac))
      obtain ⟨c, hc, hcv⟩ := be16_at x e2 r.rclass.isLt
        (by rw [he2v]; simpa [fieldsWire, be16W] using hf 2 (by omega))
        (by rw [he2v]; simpa [fieldsWire, be16W] using hf 3 (by omega)) (by scalar_tac)
      simp only [he2, hc, bind_ok]
      by_cases hcl : r.rclass.val = cls.val
      · have hceq : c = cls := UScalar.eq_of_val_eq (by rw [hcv, hcl])
        simp only [hceq, ite_true]
        obtain ⟨e4, he4, he4v⟩ := TableProofs.ok_of_spec
          (Usize.add_spec (x := e) (y := 4#usize) (by scalar_tac))
        have ht : (x.val.getD e4.val 0#u8).val = r.ttlRaw.val / 2 ^ 24 := by
          have h4 : e4.val = e.val + 4 := by rw [he4v]; rfl
          rw [h4]
          have := hf 4 (by omega)
          simp only [fieldsWire, be16W, be32W] at this
          rw [this]
          simp only [List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
            natU8_val]
          have := r.ttlRaw.isLt
          omega
        simp only [he4, octet_getD, bind_ok]
        have hlt_iff : x.val.getD e4.val 0#u8 < 128#u8 ↔ r.ttlRaw.val ≤ 2147483647 := by
          have := r.ttlRaw.isLt
          constructor
          · intro h
            have h' : (x.val.getD e4.val 0#u8).val < 128 := h
            omega
          · intro h
            show (x.val.getD e4.val 0#u8).val < 128
            omega
        by_cases httl : r.ttlRaw.val ≤ 2147483647
        · have hlt : x.val.getD e4.val 0#u8 < 128#u8 := hlt_iff.mpr httl
          simp only [hlt, ite_true]
          by_cases h41 : r.type.val = 41
          · have hk41 : ¬ (kind != 41#u16) = true := by
              simp only [bne_iff_ne, ne_eq, not_not]
              exact UScalar.eq_of_val_eq (by rw [hkv, h41]; rfl)
            simp only [hk41]
            symm
            simp [RecordFieldsOk, h41]
          · have hk41 : (kind != 41#u16) = true := by
              simp only [bne_iff_ne, ne_eq]
              intro h; apply h41; rw [← hkv, h]; rfl
            simp only [hk41, ite_true]
            by_cases hm : 251 ≤ r.type.val
            · have hm' : 251#u16 ≤ kind := by scalar_tac
              simp only [hm', ite_true, bind_ok]
              congr 1
              simp only [RecordFieldsOk, hv, hbl, hcl, h41, hm, true_and, ne_eq,
                not_false_eq_true, decide_eq_decide]
              constructor
              · intro h; scalar_tac
              · intro h; scalar_tac
            · have hm' : ¬ 251#u16 ≤ kind := by scalar_tac
              simp only [hm', ite_false, bind_ok]
              congr 1; symm
              simp [RecordFieldsOk, hv, hbl, hcl, httl, h41, hm]
        · have hlt : ¬ x.val.getD e4.val 0#u8 < 128#u8 := fun h => httl (hlt_iff.mp h)
          simp only [hlt, ite_false]
          congr 1; symm
          simp [RecordFieldsOk, httl]
      · have hcne : ¬ c = cls := fun h => hcl (by rw [← hcv, h])
        simp only [hcne, ite_false]
        symm
        simp [RecordFieldsOk, hcl]
    · simp only [hbl]
      symm
      simp [RecordFieldsOk, hbl]
  · simp only [hv, decide_false]
    symm
    simp [RecordFieldsOk, hv]

end DnsEngineRust
