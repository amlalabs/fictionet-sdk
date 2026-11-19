import DnsEngineRust.ZoneRecords

/-! # A zone's header and its records' fixed fields (step 5)

A zone in the zone set is its origin name, CLASS (2 octets), the primary
server's name, the record count (4 octets) and the records, each in the
layout of `RecordAt`. `ZoneAt bs at' z` says the octets hold `z` that way
from `at'` on.

`Zone.Valid` splits into `ZoneFieldsOk` (the clauses that read only the
header and the records' owners and fixed fields) and `ZoneRest` (the
clauses that compare records or read RDATA): `zone_valid_iff`.
`zone_fields_ok_spec`: `zones::zone_fields_ok` decides `ZoneFieldsOk`,
through `record_end_spec` (the walk from record to record) and
`records_fields_ok_loop_spec`. `zoneAt_wire`: the layout of any zone it
can write (`Writable`: labels of 1 to 255 octets, fewer than 2^32 records,
each RDATA shorter than 2^32 octets) meets `ZoneAt` at any position of
any octets, so the premise of `zone_fields_ok_spec` is met by every such
zone. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

namespace DnsEngineRust

/-- The records `rs`, one after the other from `at'` on, each RDATA
shorter than 2^32 octets so that its length field holds its length. -/
def RecordsAt (bs : List U8) (at' : Nat) : List Dns.RR → Prop
  | [] => True
  | r :: rs => RecordAt bs at' r ∧ (DnsEngine.flatRData r.rdata).length < 2 ^ 32 ∧
      RecordsAt bs (at' + (recordWire r).length) rs

/-- From `at'` on, the octets hold the zone `z`. -/
def ZoneAt (bs : List U8) (at' : Nat) (z : DnsEngine.Zone) : Prop :=
  FlatAt bs at' z.origin ∧
    (bs.drop (at' + (nameWire z.origin).length)).take 2 = be16W z.rclass.val ∧
    FlatAt bs (at' + (nameWire z.origin).length + 2) z.primary ∧
    z.records.length < 2 ^ 32 ∧
    (bs.drop (at' + (nameWire z.origin).length + 2 + (nameWire z.primary).length)).take 4 =
      be32W z.records.length ∧
    RecordsAt bs (at' + (nameWire z.origin).length + 2 + (nameWire z.primary).length + 4) z.records

/-- The clauses of `Zone.Valid` that read only the zone's header and its
records' owners and fixed fields. -/
def ZoneFieldsOk (z : DnsEngine.Zone) : Prop :=
  Dns.Name.Valid z.origin ∧ Dns.Name.Valid z.primary ∧ z.rclass.val ≠ 255 ∧
    DnsEngine.sameName z.primary z.origin = false ∧
    ∀ r ∈ z.records, RecordFieldsOk z.origin z.rclass.val r

instance (z : DnsEngine.Zone) : Decidable (ZoneFieldsOk z) := by
  unfold ZoneFieldsOk; infer_instance

/-- The other clauses of `Zone.Valid`: the apex NS and SOA, RDATA on load,
one TTL per set, no duplicates, CNAME alone, NXT unique. -/
def ZoneRest (z : DnsEngine.Zone) : Prop :=
  (∃ r ∈ z.records, DnsEngine.sameName r.name z.origin = true ∧ r.type.val = 2) ∧
  (∃ s, z.records.filter (fun r => r.type.val == 6) = [s] ∧
    DnsEngine.sameName s.name z.origin = true ∧
    ∃ mn rn serial refresh retry expire minimum,
      s.rdata = .soa mn rn serial refresh retry expire minimum ∧
        DnsEngine.sameName mn z.primary = true) ∧
  (∀ r ∈ z.records, DnsEngine.A6PadsOnLoad r ∧ DnsEngine.RDataOnLoad r) ∧
  (∀ a ∈ z.records, ∀ b ∈ z.records, DnsEngine.sameSet a b = true → a.ttlRaw = b.ttlRaw) ∧
  z.records.Pairwise (fun a b => DnsEngine.sameRecord a b = false) ∧
  (∀ r ∈ z.records, r.type.val = 5 →
    ∀ s ∈ DnsEngine.atName z.records r.name z.rclass,
      s = r ∨ s.type.val = 24 ∨ s.type.val = 25 ∨ s.type.val = 30 ∨
        s.type.val = 46 ∨ s.type.val = 47) ∧
  Dns.ZoneNxtUnique z.records

/-- `Zone.Valid` is exactly the two parts. -/
theorem zone_valid_iff (z : DnsEngine.Zone) : z.Valid ↔ ZoneFieldsOk z ∧ ZoneRest z := by
  unfold DnsEngine.Zone.Valid ZoneFieldsOk ZoneRest RecordFieldsOk
  constructor
  · rintro ⟨ho, hp, hc, hns, hsoa, hrec, httl, hdup, hcn, hnxt, hpo⟩
    refine ⟨⟨ho, hp, hc, hpo, fun r hr => ?_⟩,
      ⟨hns, hsoa, fun r hr => ⟨(hrec r hr).2.2.2.2.2.2.1, (hrec r hr).2.2.2.2.2.2.2⟩,
        httl, hdup, hcn, hnxt⟩⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := hrec r hr
    exact ⟨h1, h2, congrArg Fin.val h3, h4, h5, h6⟩
  · rintro ⟨⟨ho, hp, hc, hpo, hrec⟩, ⟨hns, hsoa, hload, httl, hdup, hcn, hnxt⟩⟩
    refine ⟨ho, hp, hc, hns, hsoa, fun r hr => ?_, httl, hdup, hcn, hnxt, hpo⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrec r hr
    exact ⟨h1, h2, Fin.ext h3, h4, h5, h6, (hload r hr).1, (hload r hr).2⟩

/-- `natU8` reads its argument mod 256. -/
theorem natU8_congr {a b : Nat} (h : a % 256 = b % 256) : natU8 a = natU8 b :=
  UScalar.eq_of_val_eq (by rw [natU8_val, natU8_val]; exact h)

/-- `message::be32` at a field written `be32W v`, `v` below 2^32: `v`. -/
theorem be32_at (x : Slice U8) (p : Usize) {v : Nat} (hv : v < 2 ^ 32)
    (h : (x.val.drop p.val).take 4 = be32W v) (hp : p.val + 3 ≤ Usize.max) :
    ∃ k : U32, message.be32 x p = ok k ∧ k.val = v := by
  have g : ∀ i, i < 4 → x.val.getD (p.val + i) 0#u8 = (be32W v).getD i 0#u8 := fun i hi =>
    getD_of_suffix h (by simp [be32W]; omega)
  obtain ⟨hi, hhi, hhiv⟩ := be16_at x p (v := v / 2 ^ 16) (by omega)
    (by rw [show p.val = p.val + 0 by rfl, g 0 (by omega)]
        simp only [be32W, List.getD_cons_zero]
        exact natU8_congr (by omega))
    (by rw [g 1 (by omega)]; rfl) (by omega)
  obtain ⟨p2, hp2, hp2v⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := p) (y := 2#usize)
    (by scalar_tac))
  have hp2v' : p2.val = p.val + 2 := by rw [hp2v]; rfl
  obtain ⟨lo, hlo, hlov⟩ := be16_at x p2 (v := v % 2 ^ 16) (by omega)
    (by rw [hp2v', g 2 (by omega)]
        simp only [be32W, List.getD_cons_succ, List.getD_cons_zero]
        exact natU8_congr (by omega))
    (by rw [hp2v', show p.val + 2 + 1 = p.val + 3 by omega, g 3 (by omega)]
        simp only [be32W, List.getD_cons_succ, List.getD_cons_zero]
        exact natU8_congr (by omega))
    (by omega)
  unfold message.be32
  simp only [hhi, bind_ok, lift]
  obtain ⟨w, hw, hwv, -⟩ := TableProofs.ok_of_spec
    (U32.ShiftLeft_IScalar_spec (UScalar.cast .U32 hi) 16#i32 (by decide) (by decide))
  simp only [hw, hp2, hlo, bind_ok]
  refine ⟨_, rfl, ?_⟩
  have h0 : hi.val < 2 ^ 16 := by scalar_tac
  have h1 : lo.val < 2 ^ 16 := by scalar_tac
  have hc0 : (UScalar.cast .U32 hi).val = hi.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hc1 : (UScalar.cast .U32 lo).val = lo.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hwv' : w.val = hi.val * 65536 := by
    rw [hwv, hc0]
    simp only [IScalar.toNat, Nat.shiftLeft_eq, U32.size, U32.numBits]
    simp
    omega
  rw [UScalar.val_or, hwv', hc1]
  have hor : hi.val * 65536 ||| lo.val = hi.val * 65536 + lo.val := by
    have := Nat.shiftLeft_add_eq_or_of_lt (i := 16) (show lo.val < 2 ^ 16 by omega) hi.val
    rw [Nat.shiftLeft_eq] at this
    simpa using this.symm
  rw [hor, hhiv, hlov]
  omega

theorem recordWire_length (r : Dns.RR) :
    (recordWire r).length = (nameWire r.name).length + 12 + (DnsEngine.flatRData r.rdata).length := by
  simp [recordWire, fieldsWire_length]
  omega

/-- `record_end`: the position after the record. -/
theorem record_end_spec (x : Slice U8) (at' : Usize) {r : Dns.RR} (hr : RecordAt x.val at'.val r)
    (hlen : (DnsEngine.flatRData r.rdata).length < 2 ^ 32) :
    ∃ e : Usize, zones.record_end x at' = ok e ∧ e.val = at'.val + (recordWire r).length := by
  have hb := hr.bound
  have hbl := congrArg List.length hr.2
  simp only [List.length_take, List.length_drop] at hbl
  have hall : at'.val + (recordWire r).length ≤ x.val.length := by omega
  have hmax : x.val.length ≤ Usize.max := by scalar_tac
  unfold zones.record_end
  obtain ⟨e, he, hev⟩ := name_end_spec x at' hr.name
  obtain ⟨e12, he12, he12v⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := e) (y := 12#usize) (by scalar_tac))
  obtain ⟨e8, he8, he8v⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := e) (y := 8#usize) (by scalar_tac))
  have he8v' : e8.val = at'.val + (nameWire r.name).length + 8 := by rw [he8v, hev]; rfl
  have hfl : (x.val.drop e8.val).take 4 = be32W (DnsEngine.flatRData r.rdata).length := by
    have hf := hr.fields
    rw [he8v']
    have := congrArg (fun l : List U8 => (l.drop 8).take 4) hf
    simp only [List.drop_take, List.drop_drop] at this
    rw [List.take_take] at this
    simpa [fieldsWire, be16W, be32W] using this
  obtain ⟨len, hl, hlv⟩ := be32_at x e8 hlen hfl (by scalar_tac)
  simp only [he, he12, he8, hl, bind_ok, lift]
  have hcast : (UScalar.cast .Usize len).val = len.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  obtain ⟨s, hs, hsv⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := e12) (y := UScalar.cast .Usize len)
      (by rw [hcast, hlv, he12v, hev, recordWire_length] at *; scalar_tac))
  refine ⟨s, hs, ?_⟩
  rw [hsv, hcast, hlv, he12v, hev, recordWire_length]
  rw [show (12#usize : Usize).val = 12 from rfl]
  omega

/-- `records_fields_ok`'s loop over the records still to check. -/
theorem records_fields_ok_loop_spec (x : Slice U8) (count : U32) (origin : Usize) (cls : U16)
    {o : Dns.Name} (ho : FlatAt x.val origin.val o) :
    ∀ (rs : List Dns.RR) (here : Usize) (k : U32), RecordsAt x.val here.val rs →
      count.val = k.val + rs.length →
      zones.records_fields_ok_loop x count origin cls here k =
        ok (decide (∀ r ∈ rs, RecordFieldsOk o cls.val r)) := by
  intro rs
  induction rs with
  | nil =>
    intro here k _ hc
    rw [zones.records_fields_ok_loop]
    have hnot : ¬ k < count := by scalar_tac
    simp [hnot]
  | cons r rs ih =>
    intro here k hrs hc
    obtain ⟨hr, hlen, hrest⟩ := hrs
    rw [zones.records_fields_ok_loop]
    have hlt : k < count := by simp at hc; scalar_tac
    simp only [hlt, ite_true, record_fields_ok_spec x here origin cls hr ho, bind_ok]
    by_cases hok : RecordFieldsOk o cls.val r
    · simp only [hok, decide_true, ite_true]
      obtain ⟨e, he, hev⟩ := record_end_spec x here hr hlen
      obtain ⟨k1, hk1, hk1v⟩ := TableProofs.ok_of_spec
        (U32.add_spec (x := k) (y := 1#u32) (by simp at hc; scalar_tac))
      simp only [he, hk1, bind_ok]
      rw [ih e k1 (by rw [hev]; exact hrest) (by simp at hc hk1v ⊢; omega)]
      simp [hok]
    · simp only [hok, decide_false]
      symm
      simp [hok]

/-- `zone_fields_ok`: exactly `ZoneFieldsOk` of the zone at `at'`. -/
theorem zone_fields_ok_spec (x : Slice U8) (at' : Usize) {z : DnsEngine.Zone}
    (hz : ZoneAt x.val at'.val z) :
    zones.zone_fields_ok x at' = ok (decide (ZoneFieldsOk z)) := by
  obtain ⟨ho, hcls, hp, hcount, hcw, hrecs⟩ := hz
  have hpb := hp.bound
  have hmax : x.val.length ≤ Usize.max := by scalar_tac
  have hcb : at'.val + (nameWire z.origin).length + 2 + (nameWire z.primary).length + 4 ≤
      x.val.length := by
    have := congrArg List.length hcw
    simp only [List.length_take, List.length_drop, be32W, List.length_cons, List.length_nil] at this
    omega
  have hcls2 : (x.val.drop (at'.val + (nameWire z.origin).length)).take (be16W z.rclass.val).length =
      be16W z.rclass.val := hcls
  unfold zones.zone_fields_ok
  obtain ⟨ca, hca, hcav⟩ := name_end_spec x at' ho
  obtain ⟨c, hc, hcv⟩ := be16_at x ca z.rclass.isLt
    (by rw [hcav]; simpa [be16W] using getD_of_suffix (i := 0) hcls2 (by simp [be16W]))
    (by rw [hcav]; simpa [be16W] using getD_of_suffix (i := 1) hcls2 (by simp [be16W]))
    (by scalar_tac)
  obtain ⟨pa, hpa, hpav⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := ca) (y := 2#usize) (by scalar_tac))
  have hpav' : pa.val = at'.val + (nameWire z.origin).length + 2 := by rw [hpav, hcav]; rfl
  have hp' : FlatAt x.val pa.val z.primary := by rw [hpav']; exact hp
  obtain ⟨cn, hcn, hcnv⟩ := name_end_spec x pa hp'
  simp only [hca, hc, hpa, hcn, bind_ok, valid_name_spec x at' ho, valid_name_spec x pa hp']
  by_cases hvo : Dns.Name.Valid z.origin
  · simp only [hvo, decide_true, ite_true]
    by_cases hvp : Dns.Name.Valid z.primary
    · simp only [hvp, decide_true, ite_true]
      by_cases h255 : z.rclass.val = 255
      · have hc255 : ¬ (c != 255#u16) = true := by
          simp only [bne_iff_ne, ne_eq, not_not]
          exact UScalar.eq_of_val_eq (by rw [hcv, h255]; rfl)
        simp only [hc255]
        symm
        simp [ZoneFieldsOk, h255]
      · have hc255 : (c != 255#u16) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro h; apply h255; rw [← hcv, h]; rfl
        simp only [hc255, ite_true]
        rw [same_name_spec x x pa at' hp' ho]
        by_cases hsame : DnsEngine.sameName z.primary z.origin = true
        · simp only [hsame]
          symm
          simp [ZoneFieldsOk, hsame]
        · simp only [hsame]
          obtain ⟨c4, hc4, hc4v⟩ := TableProofs.ok_of_spec
            (Usize.add_spec (x := cn) (y := 4#usize) (by rw [hcnv, hpav']; scalar_tac))
          have hcnv' : cn.val = at'.val + (nameWire z.origin).length + 2 +
              (nameWire z.primary).length := by rw [hcnv, hpav']
          obtain ⟨n, hn, hnv⟩ := be32_at x cn hcount (by rw [hcnv']; exact hcw)
            (by rw [hcnv']; scalar_tac)
          simp only [hc4, hn, bind_ok]
          unfold zones.records_fields_ok
          rw [records_fields_ok_loop_spec x n at' c ho z.records c4 0#u32
            (by rw [hc4v, hcnv']; exact hrecs) (by rw [hnv]; simp)]
          simp only [Bool.false_eq_true, ite_false]
          congr 1
          rw [hcv, decide_eq_decide]
          simp only [Bool.not_eq_true] at hsame
          exact ⟨fun h => ⟨hvo, hvp, h255, hsame, h⟩, fun h => h.2.2.2.2⟩
    · simp only [hvp, decide_false]
      symm
      simp [ZoneFieldsOk, hvp]
  · simp only [hvo, decide_false]
    symm
    simp [ZoneFieldsOk, hvo]

/-! ## The layout is met by every zone it can write -/

/-- A zone in the zone set's layout. -/
def zoneWire (z : DnsEngine.Zone) : List U8 :=
  nameWire z.origin ++ (be16W z.rclass.val ++ (nameWire z.primary ++
    (be32W z.records.length ++ (z.records.map recordWire).flatten)))

/-- What the layout can hold: labels of 1 to 255 octets, fewer than 2^32
records, each RDATA shorter than 2^32 octets. -/
def Writable (z : DnsEngine.Zone) : Prop :=
  FlatLabels z.origin ∧ FlatLabels z.primary ∧ z.records.length < 2 ^ 32 ∧
    ∀ r ∈ z.records, FlatLabels r.name ∧ (DnsEngine.flatRData r.rdata).length < 2 ^ 32

theorem window (pre u post : List U8) : ((pre ++ u ++ post).drop pre.length).take u.length = u := by
  simp

theorem window' {bs pre u post : List U8} {p : Nat} (hb : bs = pre ++ u ++ post)
    (hp : p = pre.length) : (bs.drop p).take u.length = u := by
  subst hb hp; exact window pre u post

theorem recordsAt_wire (rs : List Dns.RR) :
    ∀ (pre post : List U8), (∀ r ∈ rs, FlatLabels r.name ∧ (DnsEngine.flatRData r.rdata).length < 2 ^ 32) →
      RecordsAt (pre ++ (rs.map recordWire).flatten ++ post) pre.length rs := by
  induction rs with
  | nil => intro _ _ _; trivial
  | cons r rs ih =>
    intro pre post h
    have hr := h r (List.mem_cons_self ..)
    refine ⟨⟨hr.1, window' (pre := pre) (post := (rs.map recordWire).flatten ++ post)
      (by simp) rfl⟩, hr.2, ?_⟩
    have := ih (pre ++ recordWire r) post (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simpa using this

/-- The layout of a writable zone, at any position of any octets, is `ZoneAt`. -/
theorem zoneAt_wire (pre post : List U8) {z : DnsEngine.Zone} (hw : Writable z) :
    ZoneAt (pre ++ zoneWire z ++ post) pre.length z := by
  obtain ⟨ho, hp, hn, hr⟩ := hw
  let R := (z.records.map recordWire).flatten
  have w1 := window' (pre := pre) (u := nameWire z.origin)
    (post := be16W z.rclass.val ++ (nameWire z.primary ++ (be32W z.records.length ++ R)) ++ post)
    (p := pre.length) (bs := pre ++ zoneWire z ++ post) (by simp [zoneWire, R]) rfl
  have w2 := window' (pre := pre ++ nameWire z.origin) (u := be16W z.rclass.val)
    (post := (nameWire z.primary ++ (be32W z.records.length ++ R)) ++ post)
    (p := pre.length + (nameWire z.origin).length) (bs := pre ++ zoneWire z ++ post)
    (by simp [zoneWire, R]) (by simp only [List.length_append])
  have w3 := window' (pre := pre ++ nameWire z.origin ++ be16W z.rclass.val)
    (u := nameWire z.primary) (post := (be32W z.records.length ++ R) ++ post)
    (p := pre.length + (nameWire z.origin).length + 2) (bs := pre ++ zoneWire z ++ post)
    (by simp [zoneWire, R])
    (by simp only [List.length_append, be16W, List.length_cons, List.length_nil])
  have w4 := window' (pre := pre ++ nameWire z.origin ++ be16W z.rclass.val ++ nameWire z.primary)
    (u := be32W z.records.length) (post := R ++ post)
    (p := pre.length + (nameWire z.origin).length + 2 + (nameWire z.primary).length)
    (bs := pre ++ zoneWire z ++ post) (by simp [zoneWire, R])
    (by simp only [List.length_append, be16W, List.length_cons, List.length_nil])
  refine ⟨⟨ho, w1⟩, w2, ⟨hp, w3⟩, hn, w4, ?_⟩
  have := recordsAt_wire z.records
    (pre ++ nameWire z.origin ++ be16W z.rclass.val ++ nameWire z.primary ++
      be32W z.records.length) post hr
  have hl : (pre ++ nameWire z.origin ++ be16W z.rclass.val ++ nameWire z.primary ++
      be32W z.records.length).length =
      pre.length + (nameWire z.origin).length + 2 + (nameWire z.primary).length + 4 := by
    simp [be16W, be32W]; omega
  rw [hl] at this
  simpa [zoneWire] using this

end DnsEngineRust
