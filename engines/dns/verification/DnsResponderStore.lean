import DnsResponderLift
import DnsEncFlat

/-! # The responder's store invariant

`DnsResponderLift.AnswerContracts` asks for an invariant `Good` that
`Server::new` establishes and `add_zone`, `add_record` and `block` keep.
`StoreGood` is that invariant, read through `DnsResponderRun.dataOf`:

* `Sizes`: the configuration the server was made with, the arena sizes
  `Server::new` checked (sections, stage), and every count within its arena.
* `RowOk`: every record row in use reads, in the octets in use, as a valid
  owner name in line and an RDATA the spec decodes (`rrOf`), written as the
  encoder writes it (`Dns.flatRData`); its zone is a zone in use, its CLASS
  that zone's, its TTL below 2^31 (RFC 2181 8) and its TYPE one a zone holds
  (RFC 6895 3.1, RFC 1035 3.2.3).
* `ZoneRowOk`: every zone row in use has a valid origin in line, a CLASS
  from 1 to 253, and its SOA row (RFC 1035 4.2.1).
* `ZoneRules`: each zone's configured data meets `ZoneStructure` (RFC 2181 6,
  6.1, 5.3.2), `CnameExclusive` (RFC 1034 3.6.2, RFC 2181 10.1),
  `DnameRules` (RFC 6672 2.4) and `ZoneTtlsUniform` (RFC 2181 5.2), and every
  RR of it is of the zone's CLASS at or below its origin.
* `HeldTtls`: every RRSet across all zones has one TTL (RFC 2181 5.2: "In no
  case may a server send an RRSet with TTLs not all equal").
* `OriginsDistinct`: two zones of one CLASS have different origins.
* `BlockedOk`: every blocked row is a valid name in line, and no record is at
  or below a blocked name. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The octets `o` hold at `at_` the valid name `n` uncompressed, in `len`
octets, all before `lim`. -/
def NameAt (o : Dns.Bytes) (lim at_ len : Nat) (n : Dns.Name) : Prop :=
  Dns.Name.Valid n ∧ len = n.flat.length ∧ at_ + len ≤ lim ∧ Dns.slice o at_ len = n.flat

/-- A TYPE a zone may hold: not reserved (0), not a Meta-TYPE (OPT 41, TKEY
249, TSIG 250; RFC 6895 3.1), not a QTYPE (251 to 255; RFC 1035 3.2.3). -/
def ZoneType (k : Nat) : Prop :=
  k ≠ 0 ∧ k ≠ 41 ∧ k ≠ 249 ∧ k ≠ 250 ∧ (k < 251 ∨ 255 < k)

/-- Record row `r` of the octets `o` in use up to `lim`, with zone rows `zs`,
is the RR `x`. -/
structure RowOk (o : Dns.Bytes) (lim : Nat) (zs : List responder.ZoneRow)
    (r : responder.RecordRow) (x : Dns.RR) : Prop where
  rr : rrOf o r = some x
  owner : NameAt o lim r.owner.val r.owner_len.val x.name
  data : r.data.val + r.data_len.val ≤ lim
  flat : Dns.slice o r.data.val r.data_len.val = Dns.flatRData x.rdata
  zone : (zs[r.zone.val]?).map responder.ZoneRow.class = some r.class
  ttl : r.ttl.val < 2 ^ 31
  kind : ZoneType r.kind.val

/-- Zone row `row`, at index `z` of the zone rows, with record rows `rs`. -/
structure ZoneRowOk (o : Dns.Bytes) (lim : Nat) (rs : List responder.RecordRow) (z : Nat)
    (row : responder.ZoneRow) : Prop where
  origin : ∃ n, NameAt o lim row.origin.val row.origin_len.val n
  cls : 1 ≤ row.class.val ∧ row.class.val < 254
  soa : ∃ r, rs[row.soa.val]? = some r ∧ r.zone.val = z ∧ r.kind.val = Dns.RRType.soa ∧
    r.owner = row.origin ∧ r.owner_len = row.origin_len

/-- RFC 6672 2.4: "Resource records MUST NOT exist at any subdomain of the
owner of a DNAME RR"; an owner has one DNAME RR. -/
def DnameRules (rs : List Dns.RR) : Prop :=
  ∀ d ∈ rs, d.type.val = 39 →
    (∀ r ∈ rs, Dns.Name.AtOrBelow r.name d.name → Dns.Name.Equiv r.name d.name) ∧
    ∀ d' ∈ rs, d'.type.val = 39 → Dns.Name.Equiv d'.name d.name → d' = d

/-- The rules of one zone's configured data. -/
def ZoneRules (z : Dns.Zone) (cls : Fin (2 ^ 16)) (rs : List Dns.RR) : Prop :=
  Dns.ZoneStructure z cls rs ∧ Dns.CnameExclusive rs ∧ DnameRules rs ∧ Dns.ZoneTtlsUniform rs ∧
    ∀ r ∈ rs, r.rclass = cls ∧ Dns.Name.AtOrBelow r.name z.origin

/-- RFC 2181 5.2 over every RR held: one TTL per RRSet. -/
def HeldTtls (held : List Dns.RR) : Prop :=
  ∀ a ∈ held, ∀ b ∈ held, Dns.SameRRSet a b → a.ttlRaw = b.ttlRaw

section Inv

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The blocked rows in use. -/
noncomputable def blockedRows (s : responder.Server M Z R B O S X) : List responder.BlockedRow :=
  (listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst s.arenas.blocked).take
    s.blocked_len.val

/-- The configuration, the arena sizes `Server::new` checked, and every count
within its arena. -/
structure Sizes (config : responder.Config) (s : responder.Server M Z R B O S X) : Prop where
  sameConfig : s.config = config
  payload : 512 ≤ config.udp_payload.val
  zones : s.zones_len.val ≤
    (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).length
  records : s.records_len.val ≤
    (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length
  blocked : s.blocked_len.val ≤
    (listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst s.arenas.blocked).length
  octets : s.octets_len.val ≤ (octetsOf MI s).length
  arenas : ∃ sec st, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections =
      ok sec ∧ MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st ∧
    2 ≤ sec.length ∧ sec.length ≤ 65536 ∧
    (octetsOf MI s).length + (sec.length - 1) * 2 * 255 + 271 ≤ st.length

/-- The store invariant: `Good` of `DnsResponderLift.AnswerContracts`. -/
structure StoreGood (config : responder.Config) (s : responder.Server M Z R B O S X) : Prop where
  sizes : Sizes MI config s
  rows : ∀ r ∈ recordRows MI s, ∃ x, RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) r x
  zoneRowsOk : ∀ z (h : z < (zoneRows MI s).length),
    ZoneRowOk (octetsOf MI s) s.octets_len.val (recordRows MI s) z (zoneRows MI s)[z]
  zones : ∀ zd ∈ (dataOf MI s).zones, ZoneRules zd.1 zd.2.1 zd.2.2
  ttls : HeldTtls (dataOf MI s).held
  origins : ∀ i j (hi : i < (zoneRows MI s).length) (hj : j < (zoneRows MI s).length), i ≠ j →
    (zoneRows MI s)[i].class = (zoneRows MI s)[j].class →
    ¬ Dns.Name.Equiv (zoneOf MI s i (zoneRows MI s)[i]).1.origin
      (zoneOf MI s j (zoneRows MI s)[j]).1.origin
  blocked : ∀ b ∈ blockedRows MI s, ∃ n, NameAt (octetsOf MI s) s.octets_len.val b.name.val b.len.val n ∧
    ∀ x ∈ (dataOf MI s).held, ¬ Dns.Name.AtOrBelow x.name n

/-- The invariant reads the stage and sections arenas only through their
lengths, and never the scratch: a call that writes them in place keeps it. -/
theorem StoreGood.frame {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) (t : S) (t2 : X) (sc : fictionet_proto_dns.dns_message.Scratch)
    (hst : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st' ∧ st'.length = st.length)
    (hsec : ∀ rs, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rs →
      ∃ rs', MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t2 = ok rs' ∧
        rs'.length = rs.length) :
    StoreGood MI config { s with arenas := { s.arenas with stage := t, sections := t2 }, scratch := sc } := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, sec, st, hsec0, hst0, h7, h8, h9⟩, h10, h11, h12, h13, h14, h15⟩ := hg
  obtain ⟨st', hst', hstl⟩ := hst st hst0
  obtain ⟨sec', hsec', hsecl⟩ := hsec sec hsec0
  exact ⟨⟨h1, h2, h3, h4, h5, h6, sec', st', hsec', hst', by omega, by omega, by
    rw [hsecl, hstl]; exact h9⟩, h10, h11, h12, h13, h14, h15⟩

end Inv

/-! ## Helpers -/

private theorem bind_eq_ok {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

theorem listOf_ok {A T : Type} (r : core.convert.AsRef A (Slice T)) (x : A) (s : Slice T)
    (h : r.as_ref x = ok s) : listOf r x = s.val := by
  have he : ∃ s, r.as_ref x = ok s := ⟨s, h⟩
  unfold listOf
  split
  · rename_i he'
    have := (Classical.choose_spec he').symm.trans h
    rw [ok.injEq] at this
    rw [this]
  · contradiction

theorem add_val {ty} {x y z : UScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y; simp only [h] at this; exact this.2.1

theorem sub_val {ty} {x y z : UScalar ty} (h : x - y = ok z) : x.val = z.val + y.val := by
  have := UScalar.sub_equiv x y; simp only [h] at this; exact this.2.1

theorem mul_val {ty} {x y z : UScalar ty} (h : x * y = ok z) : z.val = x.val * y.val := by
  have := UScalar.mul_equiv x y
  have e : x * y = UScalar.mul x y := rfl
  simp only [← e, h] at this; exact this.2.1

/-! ## Octets kept below a mark

Every row reads only octets below `octets_len`, so writing past it keeps what
each row reads. -/

/-- `o'` agrees with `o` below `lim`, and both hold that much. -/
def Frame (o o' : Dns.Bytes) (lim : Nat) : Prop :=
  lim ≤ o.length ∧ lim ≤ o'.length ∧ o.take lim = o'.take lim

theorem slice_frame {o o' : Dns.Bytes} {lim : Nat} (h : Frame o o' lim) {a l : Nat}
    (hal : a + l ≤ lim) : Dns.slice o a l = Dns.slice o' a l := by
  obtain ⟨-, -, he⟩ := h
  have e1 : Dns.slice o a l = Dns.slice (o.take lim) a l := by
    simp only [Dns.slice, List.drop_take]; rw [List.take_take]; congr 1; omega
  have e2 : Dns.slice o' a l = Dns.slice (o'.take lim) a l := by
    simp only [Dns.slice, List.drop_take]; rw [List.take_take]; congr 1; omega
  rw [e1, e2, he]

theorem at_of_slice {o : Dns.Bytes} {a l : Nat} {x : Dns.Bytes} (hs : Dns.slice o a l = x) :
    Dns.Wire.At o a x := by
  refine ⟨o.drop (a + l), ?_⟩
  rw [← hs, Dns.slice, ← List.drop_drop, List.take_append_drop]

theorem nameAt_of {o : Dns.Bytes} {lim a l : Nat} {n : Dns.Name} (h : NameAt o lim a l n) :
    nameAt o a l = some n := by
  obtain ⟨hv, hl, hal, hs⟩ := h
  have hat := at_of_slice hs
  obtain ⟨t, ht⟩ := Dns.Wire.decodeName_flat o [] hv hat (limit := a + l) (by omega)
  simp only [nameAt, ht]

theorem nameAt_frame {o o' : Dns.Bytes} {lim lim' a l : Nat} {n : Dns.Name}
    (h : NameAt o lim a l n) (hf : Frame o o' lim) (hle : lim ≤ lim') :
    NameAt o' lim' a l n := by
  obtain ⟨hv, hl, hal, hs⟩ := h
  exact ⟨hv, hl, by omega, by rw [← slice_frame hf hal]; exact hs⟩

theorem rowOk_frame {o o' : Dns.Bytes} {lim lim' : Nat} {zs : List responder.ZoneRow}
    {r : responder.RecordRow} {x : Dns.RR} (h : RowOk o lim zs r x) (hf : Frame o o' lim)
    (hle : lim ≤ lim') : RowOk o' lim' zs r x := by
  have hlo : lim ≤ o.length := hf.1
  have hlo' : lim ≤ o'.length := hf.2.1
  have hown' := nameAt_frame h.owner hf hle
  have hn' := nameAt_of hown'
  have hfl' : Dns.slice o' r.data.val r.data_len.val = Dns.flatRData x.rdata := by
    rw [← slice_frame hf h.data]; exact h.flat
  have hd := h.data
  -- the RDATA as `o` reads it, and so as `o'` reads it
  have hrr := h.rr
  unfold rrOf at hrr
  rw [nameAt_of h.owner] at hrr
  have hlen : r.data_len.val = (Dns.flatRData x.rdata).length := by
    have := congrArg List.length h.flat
    simp only [Dns.slice, List.length_take, List.length_drop] at this
    omega
  cases hdec : Dns.decodeRData o false [] (Dns.rdataFormat r.kind.val r.class.val) r.data.val
      (r.data.val + r.data_len.val) with
  | error _ => rw [hdec] at hrr; simp at hrr
  | ok p =>
    obtain ⟨d, t⟩ := p
    rw [hdec] at hrr
    simp only [Option.some.injEq] at hrr
    have hfits := DnsEncFlat.decodeRData_fits o false _ hdec (by omega) (by omega)
    have hdx : d = x.rdata := by rw [← hrr]
    rw [hdx] at hfits
    have hat := at_of_slice hfl'
    obtain ⟨t', ht'⟩ := Dns.Wire.decodeRData_enc o' false [] _ x.rdata hfits hat
    refine ⟨?_, hown', by omega, hfl', h.zone, h.ttl, h.kind⟩
    unfold rrOf
    rw [hn', hlen, ht']
    rw [← hrr, hdx]

/-! ## Names checked with `names::valid` -/

theorem flat_length (n : Dns.Name) : n.flat.length = n.wireLength := by
  induction n with
  | nil => simp [Dns.Name.flat, Dns.Name.wireLength]
  | cons l ls ih =>
    simp [Dns.Name.flat, Dns.Name.wireLength] at ih ⊢
    omega

theorem flat_cons (l : Dns.Label) (ls : Dns.Name) :
    Dns.Name.flat (l :: ls) = l.length.toUInt8 :: (l ++ Dns.Name.flat ls) := by
  simp [Dns.Name.flat]

theorem wire_drop_cons (x : List U8) (i : Nat) (h : i < x.length) :
    (wireOf x).drop i = UInt8.ofBitVec x[i].bv :: (wireOf x).drop (i + 1) := by
  unfold wireOf
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp

theorem index_ok (x : Slice U8) (i : Usize) (h : i.val < x.length) :
    Slice.index_usize x i = ok (x.val[i.val]'h) := by
  obtain ⟨v, hv, hveq⟩ := Library.ok_of_spec (Slice.index_usize_spec x i h)
  rw [hv, hveq]

/-- `valid_name` from `here`: the labels that follow, each 1 to 63 octets, end
in the root, at most 255 octets from `a`. -/
theorem valid_name_loop_true (x : Slice U8) (a : Usize) :
    ∀ k (here : Usize), x.length - here.val ≤ k → a.val ≤ here.val →
      zones.valid_name_loop x a here = ok true →
      ∃ n : Dns.Name, (∀ l ∈ n, Dns.Label.Valid l) ∧
        Dns.Wire.At (wireOf x.val) here.val n.flat ∧ here.val - a.val + n.flat.length ≤ 255 := by
  intro k
  induction k with
  | zero =>
    intro here hk ha h
    rw [zones.valid_name_loop] at h
    have : ¬ here < Slice.len x := by simp only [UScalar.lt_equiv, Slice.len_val]; omega
    simp [this] at h
  | succ k ih =>
    intro here hk ha h
    rw [zones.valid_name_loop] at h
    by_cases hlt : here < Slice.len x
    swap
    · simp [hlt] at h
    have hl : here.val < x.length := by simpa using hlt
    simp only [hlt, ↓reduceIte, index_ok x here hl, bind_ok] at h
    by_cases h0 : x.val[here.val]'hl = 0#u8
    · simp only [h0, ↓reduceIte] at h
      obtain ⟨d, hd, h⟩ := bind_eq_ok h
      have hdv := sub_val hd
      simp only [ok.injEq, decide_eq_true_eq] at h
      refine ⟨[], by simp, ⟨(wireOf x.val).drop (here.val + 1), ?_⟩, ?_⟩
      · rw [wire_drop_cons x.val here.val hl, h0]; simp [Dns.Name.flat]
      · simp only [UScalar.lt_equiv] at h
        simp [Dns.Name.flat]; scalar_tac
    · simp only [h0, ↓reduceIte] at h
      by_cases hbig : x.val[here.val]'hl > 63#u8
      · simp [hbig] at h
      simp only [hbig, ↓reduceIte] at h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      obtain ⟨h1, hh1, h⟩ := bind_eq_ok h
      have e1 : i1.val = (x.val[here.val]'hl).val := by
        simp only [lift, ok.injEq] at hi1; rw [← hi1]; scalar_tac
      have e2 : i2.val = i1.val + 1 := by have := add_val hi2; simpa using this
      have e3 := add_val hh1
      have e4 : h1.val = here.val + 1 + (x.val[here.val]'hl).val := by rw [e3, e2, e1]; omega
      have htag : 1 ≤ (x.val[here.val]'hl).val ∧ (x.val[here.val]'hl).val ≤ 63 := by
        constructor
        · have : (x.val[here.val]'hl).val ≠ 0 := fun hz => h0 (by scalar_tac)
          omega
        · simp only [gt_iff_lt, UScalar.lt_equiv, not_lt] at hbig; scalar_tac
      obtain ⟨n, hlabels, ⟨post, hpost⟩, hlen⟩ :=
        ih h1 (by omega) (by omega) h
      set tag := (x.val[here.val]'hl).val with htagdef
      have hne : (n.flat).length ≥ 1 := by simp [Dns.Name.flat]
      have hroom : h1.val + n.flat.length ≤ x.length := by
        have := congrArg List.length hpost
        simp only [List.length_drop, List.length_append, wireOf, List.length_map] at this
        simp only [Slice.length]; omega
      refine ⟨((wireOf x.val).drop (here.val + 1)).take tag :: n, ?_, ⟨post, ?_⟩, ?_⟩
      · intro l hl'
        simp only [List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · constructor <;> simp [wireOf] <;> simp only [Slice.length] at hroom <;> omega
        · exact hlabels l hl'
      · have hlab : (((wireOf x.val).drop (here.val + 1)).take tag).length = tag := by
          simp [wireOf]; simp only [Slice.length] at hroom; omega
        rw [flat_cons, hlab, wire_drop_cons x.val here.val hl]
        have : UInt8.ofBitVec (x.val[here.val]'hl).bv = tag.toUInt8 := by
          apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          simp [htagdef]
        rw [this, List.cons_append, List.append_assoc, ← hpost]
        congr 1
        have hd : (wireOf x.val).drop h1.val =
            ((wireOf x.val).drop (here.val + 1)).drop tag := by
          rw [List.drop_drop]; congr 1
        rw [hd]
        exact (List.take_append_drop _ _).symm
      · rw [flat_cons]
        simp only [List.length_cons, List.length_append, List.length_take, List.length_drop,
          wireOf, List.length_map]
        simp only [Slice.length] at hroom
        omega

/-- `name_end` of a name in line: the octet after its root. -/
theorem name_end_loop_flat (x : Slice U8) (n : Dns.Name) :
    ∀ (here : Usize), (∀ l ∈ n, Dns.Label.Valid l) →
      Dns.Wire.At (wireOf x.val) here.val n.flat → here.val + n.flat.length ≤ Usize.max →
      ∃ e, zones.name_end_loop x here = ok e ∧ e.val = here.val + n.flat.length := by
  induction n with
  | nil =>
    intro here _ ⟨post, hpost⟩ hmax
    have hl : here.val < x.length := by
      have := congrArg List.length hpost
      simp [Dns.Name.flat, wireOf] at this; simp only [Slice.length]; omega
    have hz : x.val[here.val]'hl = 0#u8 := by
      rw [wire_drop_cons x.val here.val hl] at hpost
      simp only [Dns.Name.flat, List.map_nil, List.flatten_nil, List.nil_append,
        List.cons_append, List.cons.injEq] at hpost
      have := congrArg UInt8.toNat hpost.1
      simp at this; scalar_tac
    rw [zones.name_end_loop]
    have hlt : here < Slice.len x := by simpa using hl
    simp only [hlt, ↓reduceIte, index_ok x here hl, bind_ok, hz]
    obtain ⟨z, hz', hzv⟩ := Library.ok_of_spec (UScalar.add_spec (x := here) (y := 1#usize)
      (by simp [Dns.Name.flat] at hmax; scalar_tac))
    exact ⟨z, hz', by simp [Dns.Name.flat] at hzv ⊢; scalar_tac⟩
  | cons l ls ih =>
    intro here hv ⟨post, hpost⟩ hmax
    have hlv := hv l (List.mem_cons_self ..)
    rw [flat_cons] at hpost hmax
    simp only [List.length_cons, List.length_append] at hmax
    have hl : here.val < x.length := by
      have := congrArg List.length hpost
      simp [wireOf] at this; simp only [Slice.length]; omega
    rw [wire_drop_cons x.val here.val hl] at hpost
    simp only [List.cons_append, List.cons.injEq] at hpost
    obtain ⟨htag, hrest⟩ := hpost
    have htv : (x.val[here.val]'hl).val = l.length := by
      have := congrArg UInt8.toNat htag
      simp at this
      have h64 : l.length < 256 := by have := hlv.2; omega
      rw [Nat.mod_eq_of_lt h64] at this; scalar_tac
    have hnz : x.val[here.val]'hl ≠ 0#u8 := by
      intro h; rw [h] at htv; have h1 := hlv.1; have h0 : (0#u8 : U8).val = 0 := rfl; omega
    rw [zones.name_end_loop]
    have hlt : here < Slice.len x := by simpa using hl
    simp only [hlt, ↓reduceIte, index_ok x here hl, bind_ok, hnz]
    obtain ⟨i1, hi1, hi1v⟩ : ∃ i1, lift (UScalar.cast .Usize (x.val[here.val]'hl)) = ok i1 ∧
        i1.val = l.length := ⟨_, rfl, by simp; scalar_tac⟩
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (UScalar.add_spec (x := i1) (y := 1#usize)
      (by scalar_tac))
    obtain ⟨h1, hh1, hh1v⟩ := Library.ok_of_spec (UScalar.add_spec (x := here) (y := i2)
      (by scalar_tac))
    simp only [hi1, hi2, hh1, bind_ok]
    have hh1' : h1.val = here.val + 1 + l.length := by scalar_tac
    have hat : Dns.Wire.At (wireOf x.val) h1.val (Dns.Name.flat ls) := by
      refine ⟨post, ?_⟩
      rw [hh1', ← List.drop_drop, hrest, List.append_assoc,
        List.drop_append_of_le_length (by simp)]
      simp
    obtain ⟨e, he, hev⟩ := ih h1 (fun l' hl' => hv l' (List.mem_cons_of_mem _ hl')) hat (by omega)
    refine ⟨e, he, ?_⟩
    rw [flat_cons]; simp only [List.length_cons, List.length_append]; omega

/-- `names::valid` says yes exactly to a valid name, uncompressed, filling
the slice. -/
theorem names_valid_true (x : Slice U8) (h : responder.names.valid x = ok true) :
    ∃ n : Dns.Name, Dns.Name.Valid n ∧ wireOf x.val = n.flat := by
  unfold responder.names.valid at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  simp only [ok.injEq, decide_eq_true_eq] at h
  obtain ⟨n, hls, ⟨post, hpost⟩, hlen⟩ :=
    valid_name_loop_true x 0#usize (x.length + 1) 0#usize (by simp) (by simp) hb
  rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hpost
  have hroom : n.flat.length ≤ x.length := by
    have := congrArg List.length hpost
    simp [wireOf] at this; simp only [Slice.length]; omega
  obtain ⟨e', hend, hev⟩ := name_end_loop_flat x n 0#usize hls ⟨post, by simpa using hpost⟩
    (by scalar_tac)
  simp only [zones.name_end] at he
  rw [hend, ok.injEq] at he
  subst he
  have hfl : n.flat.length = x.length := by
    have := congrArg UScalar.val h; simp at this hev; scalar_tac
  have hp : post = [] := by
    have := congrArg List.length hpost
    simp [wireOf] at this; simp only [Slice.length] at hfl; rw [← List.length_eq_zero_iff]; omega
  refine ⟨n, ⟨hls, by rw [← flat_length]; simp at hlen; omega⟩, by rw [hpost, hp, List.append_nil]⟩

/-! ## Lawful arenas -/

theorem ref_ok {A T : Type} {r : core.convert.AsRef A (Slice T)} {m : core.convert.AsMut A (Slice T)}
    (h : DnsResponderArena.Lawful r m) (x : A) : ∃ s, r.as_ref x = ok s := by
  obtain ⟨s, -, -, hs, -⟩ := h x
  exact ⟨s, hs⟩

theorem mut_ok {A T : Type} {r : core.convert.AsRef A (Slice T)} {m : core.convert.AsMut A (Slice T)}
    (h : DnsResponderArena.Lawful r m) {x : A} {s : Slice T} {back : Slice T → A}
    (hm : m.as_mut x = ok (s, back)) :
    r.as_ref x = ok s ∧ ∀ s' : Slice T, s'.length = s.length → r.as_ref (back s') = ok s' := by
  obtain ⟨s0, back0, hm0, hs0, hb0⟩ := h x
  rw [hm0, ok.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  exact ⟨hs0, hb0⟩

/-! ## `names::copy` and `append` -/

theorem copy_loop_spec (x out : Slice U8) (dst : Usize) (hfit : dst.val + x.length ≤ out.length) :
    ∀ k (i : Usize) (out1 : Slice U8), x.length - i.val ≤ k → i.val ≤ x.length →
      out1.val = out.val.take dst.val ++ x.val.take i.val ++ out.val.drop (dst.val + i.val) →
      ∃ out2, responder.names.copy_loop x 0#usize (Slice.len x) out1 dst i = ok out2 ∧
        out2.val = out.val.take dst.val ++ x.val ++ out.val.drop (dst.val + x.length) := by
  intro k
  induction k with
  | zero =>
    intro i out1 hk hi h1
    rw [responder.names.copy_loop]
    have : ¬ i < Slice.len x := by simp only [UScalar.lt_equiv, Slice.len_val]; omega
    simp only [this, ↓reduceIte]
    refine ⟨out1, rfl, ?_⟩
    rw [h1, show i.val = x.length by omega, show x.val.take x.length = x.val from
      List.take_of_length_le (le_refl _)]
  | succ k ih =>
    intro i out1 hk hi h1
    rw [responder.names.copy_loop]
    by_cases hlt : i < Slice.len x
    swap
    · simp only [hlt, ↓reduceIte]
      have hi' : i.val = x.length := by simp only [UScalar.lt_equiv, Slice.len_val] at hlt; omega
      refine ⟨out1, rfl, ?_⟩
      rw [h1, hi', show x.val.take x.length = x.val from List.take_of_length_le (le_refl _)]
    have hil : i.val < x.length := by simpa using hlt
    simp only [hlt, ↓reduceIte]
    obtain ⟨a1, ha1, ha1v⟩ := Library.ok_of_spec (UScalar.add_spec (x := 0#usize) (y := i)
      (by scalar_tac))
    have ha1' : a1.val = i.val := by simp at ha1v; exact ha1v
    have hix : a1.val < x.length := by omega
    obtain ⟨a2, ha2, ha2v⟩ := Library.ok_of_spec (UScalar.add_spec (x := dst) (y := i)
      (by scalar_tac))
    have hl1 : out1.length = out.length := by
      simp only [Slice.length, h1, List.length_append, List.length_take, List.length_drop]
      simp only [Slice.length] at hfit hil
      omega
    have hio : a2.val < out1.length := by rw [hl1]; scalar_tac
    obtain ⟨u, hu, huv⟩ := Library.ok_of_spec (Slice.update_spec out1 a2 (x.val[a1.val]'hix) hio)
    obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize)
      (by scalar_tac))
    simp only [ha1, index_ok x a1 hix, ha2, hu, hi4, bind_ok]
    apply ih i4 u (by scalar_tac) (by scalar_tac)
    rw [huv, Slice.set_val_eq, h1]
    have hto : (out.val.take dst.val).length = dst.val := by
      simp only [List.length_take]; simp only [Slice.length] at hfit; omega
    have hxi : (x.val.take i.val).length = i.val := by simp only [List.length_take]; simp only [Slice.length] at hil; omega
    have hout : dst.val + i.val < out.val.length := by simp only [Slice.length] at hfit hil; omega
    rw [List.drop_eq_getElem_cons hout, List.append_assoc,
      List.set_append_right _ _ (by omega), hto, List.set_append_right _ _ (by omega), hxi]
    have ha2' : a2.val - dst.val - i.val = 0 := by scalar_tac
    rw [ha2', List.set_cons_zero, show i4.val = i.val + 1 by scalar_tac,
      List.take_succ_eq_append_getElem (by simpa [Slice.length] using hil)]
    simp only [List.append_assoc, List.singleton_append, ha1', Nat.add_assoc]

/-- `names::copy` of all of `x` dst `dst`: refused when it does not fit, else
`x` written there and every other octet kept. -/
theorem copy_spec (x out : Slice U8) (dst : Usize) :
    ∃ b out', responder.names.copy x 0#usize (Slice.len x) out dst = ok (b, out') ∧
      (b = true ↔ dst.val + x.length ≤ out.length) ∧
      (b = true → out'.val = out.val.take dst.val ++ x.val ++ out.val.drop (dst.val + x.length)) ∧
      (b = false → out' = out) := by
  unfold responder.names.copy
  have h0 : ¬ (0#usize : Usize) > Slice.len x := by scalar_tac
  obtain ⟨d, hd, hdv⟩ := Library.ok_of_spec (UScalar.sub_spec (x := Slice.len x) (y := 0#usize)
    (by scalar_tac))
  have h1 : ¬ Slice.len x > d := by scalar_tac
  simp only [h0, ↓reduceIte, hd, bind_ok, h1]
  by_cases hto : dst > Slice.len out
  · simp only [hto, ↓reduceIte]
    refine ⟨false, out, rfl, by simp; scalar_tac, by simp, fun _ => rfl⟩
  simp only [hto, ↓reduceIte]
  obtain ⟨e, he, hev⟩ := Library.ok_of_spec (UScalar.sub_spec (x := Slice.len out) (y := dst)
    (by scalar_tac))
  simp only [he, bind_ok]
  by_cases hbig : Slice.len x > e
  · simp only [hbig, ↓reduceIte]
    refine ⟨false, out, rfl, by simp; scalar_tac, by simp, fun _ => rfl⟩
  simp only [hbig, ↓reduceIte]
  have hfit : dst.val + x.length ≤ out.length := by scalar_tac
  obtain ⟨out2, h2, h2v⟩ := copy_loop_spec x out dst hfit (x.length + 1) 0#usize out (by simp)
    (by simp) (by simp)
  simp only [h2, bind_ok]
  exact ⟨true, out2, rfl, by simp [hfit], fun _ => h2v, by simp⟩

section Append

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- `append` of `x`: it writes `x` at `octets_len` and moves the mark past
it, or refuses with `NoRoom` and keeps the octets read; nothing else
changes. -/
theorem append_spec
    (hlaw : DnsResponderArena.Lawful MI.coreconvertAsRefSelf_OctetsSliceU8Inst
      MI.coreconvertAsMutSelf_OctetsSliceU8Inst)
    (s s' : responder.Server M Z R B O S X) (x : Slice U8)
    (res : core.result.Result Usize responder.Refusal)
    (run : responder.store.Server.append MI s x = ok (res, s')) :
    ∃ t n, s' = { s with octets_len := n, arenas := { s.arenas with octets := t } } ∧
      (octetsOf MI s').length = (octetsOf MI s).length ∧
      match res with
      | .Ok at_ => at_ = s.octets_len ∧ n.val = s.octets_len.val + x.length ∧
          octetsOf MI s' = (octetsOf MI s).take s.octets_len.val ++ wireOf x.val ++
            (octetsOf MI s).drop (s.octets_len.val + x.length)
      | .Err e => e = .NoRoom ∧ n = s.octets_len ∧ octetsOf MI s' = octetsOf MI s := by
  unfold responder.store.Server.append at run
  obtain ⟨⟨sl, back⟩, hm, run⟩ := bind_eq_ok run
  have hm' := mut_ok hlaw hm
  have hview : octetsOf MI s = wireOf sl.val := by
    simp only [octetsOf]; rw [listOf_ok _ _ _ hm'.1]
  have hview' : ∀ t : Slice U8, t.length = sl.length → ∀ n,
      octetsOf MI { s with octets_len := n, arenas := { s.arenas with octets := back t } } =
        wireOf t.val := by
    intro t ht n
    simp only [octetsOf]; rw [listOf_ok _ _ _ (hm'.2 t ht)]
  have hsl : (octetsOf MI s).length = sl.length := by
    rw [hview]; simp [wireOf, Slice.length]
  change (do
    let (copied, out) ← responder.names.copy x 0#usize (Slice.len x) sl s.octets_len
    if copied then do
      let end_ ← s.octets_len + Slice.len x
      ok (.Ok s.octets_len, {s with octets_len := end_, arenas := { s.arenas with octets := back out }})
    else ok (.Err .NoRoom, {s with arenas := { s.arenas with octets := back out }})) =
      ok (res, s') at run
  obtain ⟨b, out', hc, hiff, htrue, hfalse⟩ := copy_spec x sl s.octets_len
  rw [hc, bind_ok] at run
  cases b
  · have ho := hfalse rfl
    subst ho
    change ok (.Err .NoRoom, {s with arenas := { s.arenas with octets := back out' }}) =
      ok (res, s') at run
    rw [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    refine ⟨back out', s.octets_len, rfl, ?_, rfl, rfl, ?_⟩
    · rw [hview' out' rfl]; rw [hview]
    · rw [hview' out' rfl, hview]
  · have hfit := hiff.mp rfl
    have hv := htrue rfl
    change (do
      let end_ ← s.octets_len + Slice.len x
      ok (.Ok s.octets_len, {s with octets_len := end_, arenas := { s.arenas with octets := back out' }})) =
        ok (res, s') at run
    obtain ⟨n, hn, run⟩ := bind_eq_ok run
    rw [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    have hnv := add_val hn
    have hl : out'.length = sl.length := by
      simp only [Slice.length, hv, List.length_append, List.length_take, List.length_drop]
      simp only [Slice.length] at hfit
      omega
    refine ⟨back out', n, rfl, ?_, rfl, by simpa using hnv, ?_⟩
    · rw [hview' out' hl, hsl]; simp [wireOf, Slice.length] at hl ⊢; exact hl
    · rw [hview' out' hl, hv, hview]
      simp [wireOf, List.map_take, List.map_drop]

end Append

/-! ## A state whose rows stay and whose octets grow -/

section Frame

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

theorem rrOf_frame {o o' : Dns.Bytes} {lim : Nat} {zs : List responder.ZoneRow}
    {r : responder.RecordRow} {x : Dns.RR} (h : RowOk o lim zs r x) (hf : Frame o o' lim) :
    rrOf o' r = rrOf o r := by
  rw [(rowOk_frame h hf (le_refl _)).rr, h.rr]

/-- The data read from `s'` is the data read from `s` when `s'` has the rows
of `s` and keeps the octets below the mark of `s`. -/
theorem dataOf_frame {config : responder.Config} {s s' : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) (hz : DnsResponderRun.zoneRows MI s' = DnsResponderRun.zoneRows MI s)
    (hr : recordRows MI s' = recordRows MI s)
    (hf : Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val) :
    (∀ r ∈ recordRows MI s, rrOf (octetsOf MI s') r = rrOf (octetsOf MI s) r) ∧
    (∀ z, zoneRRs MI s' z = zoneRRs MI s z) ∧
    (∀ z row, row ∈ DnsResponderRun.zoneRows MI s → zoneOf MI s' z row = zoneOf MI s z row) ∧
    dataOf MI s' = dataOf MI s := by
  have hrr : ∀ r ∈ recordRows MI s, rrOf (octetsOf MI s') r = rrOf (octetsOf MI s) r := by
    intro r hm
    obtain ⟨x, hx⟩ := hg.rows r hm
    exact rrOf_frame hx hf
  have hzr : ∀ z, zoneRRs MI s' z = zoneRRs MI s z := by
    intro z
    simp only [zoneRRs, hr]
    apply List.filterMap_congr
    intro r hm
    exact hrr r (List.mem_of_mem_filter hm)
  have hzo : ∀ z row, row ∈ DnsResponderRun.zoneRows MI s → zoneOf MI s' z row = zoneOf MI s z row := by
    intro z row hm
    obtain ⟨i, hi, hrow⟩ := List.getElem_of_mem hm
    obtain ⟨n, hn⟩ := (hg.zoneRowsOk i hi).origin
    rw [hrow] at hn
    have h1 := nameAt_of hn
    have h2 := nameAt_of (nameAt_frame hn hf (le_refl _))
    simp only [zoneOf, hzr, h1, h2]
  refine ⟨hrr, hzr, hzo, ?_⟩
  simp only [dataOf, hz, hr]
  congr 1
  · apply List.map_congr_left
    intro p hp
    obtain ⟨h1, h2⟩ := List.mem_zipIdx' hp
    apply hzo p.2 p.1
    rw [h2]; exact List.getElem_mem _
  · apply List.filterMap_congr
    exact hrr

end Frame

/-! ## The constructor -/

/-- `Server::new` establishes the invariant: it checks the sizes, and a new
server has no zone, record or blocked row. -/
theorem new_good {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)
    (config : responder.Config) (arenas : responder.Arenas M Z R B O S X)
    (s : responder.Server M Z R B O S X)
    (h : responder.Server.new MI config arenas = ok (some s)) : StoreGood MI config s := by
  unfold responder.Server.new at h
  by_cases hudp : config.udp_payload < 512#u16
  · simp [hudp] at h
  simp only [hudp, ↓reduceIte] at h
  obtain ⟨octets, hoct, h⟩ := bind_eq_ok h
  obtain ⟨sections, hsec, h⟩ := bind_eq_ok h
  split at h
  · simp at h
  rename_i hfit
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hfit
  obtain ⟨hlo, hhi⟩ := hfit
  obtain ⟨i0, hi0, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
  obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
  obtain ⟨size, hsize, h⟩ := bind_eq_ok h
  obtain ⟨stage, hst, h⟩ := bind_eq_ok h
  by_cases hstage : Slice.len stage < size
  · simp [hstage] at h
  simp only [hstage, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  simp only [ok.injEq, Option.some.injEq] at h
  subst h
  have hlen : ∀ (s' : responder.Server M Z R B O S X), s'.arenas = arenas →
      (octetsOf MI s').length = octets.length := by
    intro s' hs'
    simp only [octetsOf, wireOf, List.length_map, hs']
    rw [listOf_ok _ _ _ hoct]
  refine ⟨⟨rfl, by scalar_tac, by simp, by simp, by simp, by simp, sections, stage, hsec, hst,
      ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [UScalar.lt_equiv, Slice.len_val, not_lt] at hlo; exact hlo
  · simp only [gt_iff_lt, UScalar.lt_equiv, Slice.len_val, not_lt] at hhi; exact hhi
  · rw [hlen _ rfl]
    have hs : size.val ≤ stage.length := by
      simp only [UScalar.lt_equiv, Slice.len_val, not_lt] at hstage; exact hstage
    have e0 := sub_val hi0
    have e1 := mul_val hi1
    have e2 := mul_val hi2
    have e3 := add_val hi3
    simp only [responder.STAGE_FIXED, responder.names.NAME_MAX] at hi4
    have e4 := add_val hi4
    have e5 := add_val hsize
    simp only [Slice.len_val] at e3
    simp only [Slice.len_val] at e0
    have : (sections.length - 1) * 2 * 255 = i2.val := by
      rw [e2, e1]; simp only [responder.names.NAME_MAX]; scalar_tac
    scalar_tac
  · intro r hr; simp [recordRows] at hr
  · intro z hz; simp [DnsResponderRun.zoneRows] at hz
  · intro zd hzd; simp [dataOf, DnsResponderRun.zoneRows] at hzd
  · intro a ha; simp [dataOf, recordRows] at ha
  · intro i j hi; simp [DnsResponderRun.zoneRows] at hi
  · intro b hb; simp [blockedRows] at hb

end DnsResponderStore
