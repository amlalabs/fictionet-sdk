import DnsResponderLift
import DnsEncFlat
import DnsResponderEncodable
import DnsResponderNewBound
import DnsResponderStoreShare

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
  6.1, 5.3.2; RFC 4034 5: DS RRs only at the zone's cuts), `CnameExclusive`
  (RFC 1034 3.6.2, RFC 2181 10.1),
  `DnameRules` (RFC 6672 2.4) and `ZoneTtlsUniform` (RFC 2181 5.2), and every
  RR of it is of the zone's CLASS at or below its origin.
* `HeldTtls`: every RRSet across all zones has one TTL (RFC 2181 5.2: "In no
  case may a server send an RRSet with TTLs not all equal").
* `OriginsDistinct`: two zones of one CLASS have different origins.
* `BlockedOk`: every blocked row is a valid name in line, and no record is at
  or below a blocked name.
* `rrsets`: two zones hold RRs of one RRSet only for NS, and then the first
  holds every RR of it the second holds (an NS RRSet at a cut whose two sides
  are both held is kept in both, `cut_partner` and `mirror_cut`).
* `nested`: a zone of the CLASS with another zone's origin strictly below its
  own has a cut at or above that origin (`zone_place_ok`).
* `owned`: such an outer zone holds nothing at or below the inner origin but
  NS and DS RRs at it (`DnsResponderStoreShare.OwnedV`, the store's policy
  the two fields above are kept by).

`new_good`, `add_zone_good`, `add_record_good` and `block_good` prove that
`Server::new` establishes it and every store call keeps it (`store_good` is
`AnswerContracts.store`), with `encodableSound` for `Server::encodable`. `add_zone` runs `add_record`
on a zone that has its SOA RR but not yet its apex NS RRs; `StoreGoodW` is the
invariant short of that zone's apex NS RRs, and the proofs of the calls are
made for it. -/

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
  rdlen : r.data_len.val < 2 ^ 16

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

/-- RFC 1035 4.2.1, RFC 2181 6.1: the zone has NS RRs at its origin (the
second conjunct of `Dns.ZoneStructure`). -/
def ApexNs (z : Dns.Zone) (cls : Fin (2 ^ 16)) (rs : List Dns.RR) : Prop :=
  ∃ r ∈ rs, Dns.Name.Equiv r.name z.origin ∧ r.rclass = cls ∧ r.type.val = Dns.RRType.ns

/-- `Dns.ZoneStructure` but its apex NS RRs: a zone `add_zone` is still
adding, before its NS record. -/
def StructureSans (z : Dns.Zone) (cls : Fin (2 ^ 16)) (configured : List Dns.RR) : Prop :=
  Dns.Name.Valid z.origin ∧
  (∃ s ∈ configured, Dns.Name.Equiv s.name z.origin ∧ s.rclass = cls ∧
    s.type.val = Dns.RRType.soa ∧
    ∀ r ∈ configured, z.Contains r.name → r.rclass = cls →
      r.type.val = Dns.RRType.soa → Dns.SameRR s r) ∧
  (∀ c ∈ z.cuts, Dns.Name.Valid c ∧ Dns.Name.AtOrBelow c z.origin ∧ ¬ Dns.Name.Equiv c z.origin ∧
    ∃ r ∈ configured, Dns.Name.Equiv r.name c ∧ r.rclass = cls ∧ r.type.val = Dns.RRType.ns) ∧
  z.cuts.Pairwise (fun a b => ¬ Dns.Name.AtOrBelow a b ∧ ¬ Dns.Name.AtOrBelow b a) ∧
  (∀ r ∈ configured, r.rclass = cls → r.type.val = Dns.RRType.ns →
    Dns.Name.AtOrBelow r.name z.origin → ¬ Dns.Name.Equiv r.name z.origin →
    ∃ c ∈ z.cuts, Dns.Name.AtOrBelow r.name c) ∧
  Dns.ZoneNxtUnique configured ∧
  (∀ r ∈ configured, r.rclass = cls → r.type.val = 43 → ∃ c ∈ z.cuts, Dns.Name.Equiv r.name c)

theorem zoneStructure_iff (z : Dns.Zone) (cls : Fin (2 ^ 16)) (rs : List Dns.RR) :
    Dns.ZoneStructure z cls rs ↔ ApexNs z cls rs ∧ StructureSans z cls rs := by
  unfold Dns.ZoneStructure ApexNs StructureSans
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h⟩; exact ⟨b, a, c, d, e, f, g, h⟩
  · rintro ⟨b, a, c, d, e, f, g, h⟩; exact ⟨a, b, c, d, e, f, g, h⟩

/-- `ZoneRules` but the apex NS RRs. -/
def RulesSans (z : Dns.Zone) (cls : Fin (2 ^ 16)) (rs : List Dns.RR) : Prop :=
  StructureSans z cls rs ∧ Dns.CnameExclusive rs ∧ DnameRules rs ∧ Dns.ZoneTtlsUniform rs ∧
    ∀ r ∈ rs, r.rclass = cls ∧ Dns.Name.AtOrBelow r.name z.origin

theorem zoneRules_iff (z : Dns.Zone) (cls : Fin (2 ^ 16)) (rs : List Dns.RR) :
    ZoneRules z cls rs ↔ ApexNs z cls rs ∧ RulesSans z cls rs := by
  unfold ZoneRules RulesSans
  rw [zoneStructure_iff]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, b, c⟩
  · rintro ⟨a, b, c⟩; exact ⟨⟨a, b⟩, c⟩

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
    (octetsOf MI s).length + (sec.length - 1) * 2 * 255 + 271 ≤ st.length ∧
    st.length + 65600 ≤ Usize.max

/-- Zone `k`'s origin (the empty name past the zones in use), as
`DnsResponderStoreShare` views the store. -/
noncomputable def orgOf (s : responder.Server M Z R B O S X) (k : Nat) : Dns.Name :=
  match (zoneRows MI s)[k]? with
  | some zr => (zoneOf MI s k zr).1.origin
  | none => []

/-- Zone `k`'s CLASS (0 past the zones in use). -/
noncomputable def clOf (s : responder.Server M Z R B O S X) (k : Nat) : Fin (2 ^ 16) :=
  match (zoneRows MI s)[k]? with
  | some zr => fin16 zr.class
  | none => 0

/-- Zone `k`'s cuts (none past the zones in use). -/
noncomputable def cutsAt (s : responder.Server M Z R B O S X) (k : Nat) : List Dns.Name :=
  match (zoneRows MI s)[k]? with
  | some zr => (zoneOf MI s k zr).1.cuts
  | none => []

set_option linter.unusedVariables false in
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
  rrsets : ∀ i j (hi : i < (zoneRows MI s).length) (hj : j < (zoneRows MI s).length), i ≠ j →
    ∀ a ∈ zoneRRs MI s i, ∀ b ∈ zoneRRs MI s j, Dns.SameRRSet a b →
      a.type.val = Dns.RRType.ns ∧ ∃ c ∈ zoneRRs MI s i, Dns.SameRR c b
  nested : ∀ i j (hi : i < (zoneRows MI s).length) (hj : j < (zoneRows MI s).length), i ≠ j →
    (zoneRows MI s)[i].class = (zoneRows MI s)[j].class →
    Dns.Name.AtOrBelow (zoneOf MI s j (zoneRows MI s)[j]).1.origin (zoneOf MI s i (zoneRows MI s)[i]).1.origin →
    ∃ c ∈ (zoneOf MI s i (zoneRows MI s)[i]).1.cuts, Dns.Name.AtOrBelow (zoneOf MI s j (zoneRows MI s)[j]).1.origin c
  owned : DnsResponderStoreShare.OwnedV (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s)
  /-- No zone holds two copies of one RR (RFC 2181 5: an RRSet holds no
  duplicate RRs; `add_record` adds an RR the zone holds once). -/
  nodup : ∀ z, z < (zoneRows MI s).length → (zoneRRs MI s z).Pairwise (fun a b => ¬ Dns.SameRR a b)

/-- `StoreGood` but, for the zone row `w` names, its apex NS RRs: the store
while `add_zone` adds zone `w`, before its NS record. With `w = none` it is
`StoreGood` (`StoreGood.toW`, `StoreGood.ofW`). -/
structure StoreGoodW (w : Option Nat) (config : responder.Config) (s : responder.Server M Z R B O S X) :
    Prop where
  sizes : Sizes MI config s
  rows : ∀ r ∈ recordRows MI s, ∃ x, RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) r x
  zoneRowsOk : ∀ z (h : z < (zoneRows MI s).length),
    ZoneRowOk (octetsOf MI s) s.octets_len.val (recordRows MI s) z (zoneRows MI s)[z]
  zones : ∀ zd ∈ (dataOf MI s).zones, RulesSans zd.1 zd.2.1 zd.2.2
  ttls : HeldTtls (dataOf MI s).held
  origins : ∀ i j (hi : i < (zoneRows MI s).length) (hj : j < (zoneRows MI s).length), i ≠ j →
    (zoneRows MI s)[i].class = (zoneRows MI s)[j].class →
    ¬ Dns.Name.Equiv (zoneOf MI s i (zoneRows MI s)[i]).1.origin
      (zoneOf MI s j (zoneRows MI s)[j]).1.origin
  blocked : ∀ b ∈ blockedRows MI s, ∃ n, NameAt (octetsOf MI s) s.octets_len.val b.name.val b.len.val n ∧
    ∀ x ∈ (dataOf MI s).held, ¬ Dns.Name.AtOrBelow x.name n
  apex : ∀ p (hp : p < (zoneRows MI s).length), w ≠ some p →
    ApexNs (zoneOf MI s p (zoneRows MI s)[p]).1 (zoneOf MI s p (zoneRows MI s)[p]).2.1
      (zoneOf MI s p (zoneRows MI s)[p]).2.2

theorem zoneOf_mem (s : responder.Server M Z R B O S X) (p : Nat) (hp : p < (zoneRows MI s).length) :
    zoneOf MI s p (zoneRows MI s)[p] ∈ (dataOf MI s).zones := by
  simp only [dataOf, List.mem_map]
  exact ⟨(_, p), List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hp]), rfl⟩

theorem StoreGood.toW {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) (w : Option Nat) : StoreGoodW MI w config s :=
  ⟨hg.sizes, hg.rows, hg.zoneRowsOk, fun zd hzd => ((zoneRules_iff _ _ _).mp (hg.zones zd hzd)).2,
    hg.ttls, hg.origins, hg.blocked,
    fun p hp _ => ((zoneRules_iff _ _ _).mp (hg.zones _ (zoneOf_mem MI s p hp))).1⟩

set_option linter.unusedVariables false in
theorem StoreGood.ofW {config : responder.Config} {s : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s)
    (hw : ∀ p (hp : p < (zoneRows MI s).length), w = some p →
      ApexNs (zoneOf MI s p (zoneRows MI s)[p]).1 (zoneOf MI s p (zoneRows MI s)[p]).2.1
        (zoneOf MI s p (zoneRows MI s)[p]).2.2)
    (hr : ∀ i j (hi : i < (zoneRows MI s).length) (hj : j < (zoneRows MI s).length), i ≠ j →
      ∀ a ∈ zoneRRs MI s i, ∀ b ∈ zoneRRs MI s j, Dns.SameRRSet a b →
        a.type.val = Dns.RRType.ns ∧ ∃ c ∈ zoneRRs MI s i, Dns.SameRR c b)
    (hn : ∀ i j (hi : i < (zoneRows MI s).length) (hj : j < (zoneRows MI s).length), i ≠ j →
      (zoneRows MI s)[i].class = (zoneRows MI s)[j].class →
      Dns.Name.AtOrBelow (zoneOf MI s j (zoneRows MI s)[j]).1.origin (zoneOf MI s i (zoneRows MI s)[i]).1.origin →
      ∃ c ∈ (zoneOf MI s i (zoneRows MI s)[i]).1.cuts, Dns.Name.AtOrBelow (zoneOf MI s j (zoneRows MI s)[j]).1.origin c)
    (ho : DnsResponderStoreShare.OwnedV (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s))
    (hnd : ∀ z, z < (zoneRows MI s).length → (zoneRRs MI s z).Pairwise (fun a b => ¬ Dns.SameRR a b)) :
    StoreGood MI config s := by
  refine ⟨hg.sizes, hg.rows, hg.zoneRowsOk, fun zd hzd => ?_, hg.ttls, hg.origins, hg.blocked, hr, hn, ho, hnd⟩
  have hzd' := hzd
  simp only [dataOf, List.mem_map] at hzd'
  obtain ⟨⟨zr, p⟩, hpm, rfl⟩ := hzd'
  obtain ⟨hpl, hpe⟩ := List.mem_zipIdx' hpm
  refine (zoneRules_iff _ _ _).mpr ⟨?_, hg.zones _ hzd⟩
  have e : zr = (zoneRows MI s)[p] := hpe
  subst e
  by_cases hwp : w = some p
  · exact hw p hpl hwp
  · exact hg.apex p hpl hwp

/-- The invariant reads the stage and sections arenas only through their
lengths, and never the scratch: a call that writes them in place keeps it. -/
theorem StoreGoodW.frame {config : responder.Config} {s : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s) (t : S) (t2 : X) (sc : fictionet_proto_dns.dns_message.Scratch)
    (hst : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st' ∧ st'.length = st.length)
    (hsec : ∀ rs, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rs →
      ∃ rs', MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t2 = ok rs' ∧
        rs'.length = rs.length) :
    StoreGoodW MI w config { s with arenas := { s.arenas with stage := t, sections := t2 }, scratch := sc } := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, sec, st, hsec0, hst0, h7, h8, h9, hhead⟩, h10, h11, h12, h13, h14, h15, h16⟩ := hg
  obtain ⟨st', hst', hstl⟩ := hst st hst0
  obtain ⟨sec', hsec', hsecl⟩ := hsec sec hsec0
  exact ⟨⟨h1, h2, h3, h4, h5, h6, sec', st', hsec', hst', by omega, by omega,
    by rw [hsecl, hstl]; exact h9, by rw [hstl]; exact hhead⟩, h10, h11, h12, h13, h14, h15, h16⟩

theorem StoreGood.frame {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) (t : S) (t2 : X) (sc : fictionet_proto_dns.dns_message.Scratch)
    (hst : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st' ∧ st'.length = st.length)
    (hsec : ∀ rs, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rs →
      ∃ rs', MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t2 = ok rs' ∧
        rs'.length = rs.length) :
    StoreGood MI config { s with arenas := { s.arenas with stage := t, sections := t2 }, scratch := sc } :=
  StoreGood.ofW MI (StoreGoodW.frame MI (hg.toW MI none) t t2 sc hst hsec) (fun _ _ h => by cases h)
    hg.rrsets hg.nested hg.owned hg.nodup

end Inv

/-! ## Helpers -/

/-- TYPEs that may be beside a CNAME (RFC 2181 10.1, RFC 4035 2.5). -/
def Beside (k : Nat) : Prop := k = 24 ∨ k = 25 ∨ k = 30 ∨ k = 46 ∨ k = 47

instance : DecidablePred Beside := fun k => by unfold Beside; infer_instance


theorem eqv_trans {a b c : Dns.Name} (h1 : Dns.Name.Equiv a b) (h2 : Dns.Name.Equiv b c) :
    Dns.Name.Equiv a c := by unfold Dns.Name.Equiv at *; rw [h1, h2]

theorem eqv_symm {a b : Dns.Name} (h : Dns.Name.Equiv a b) : Dns.Name.Equiv b a := by
  unfold Dns.Name.Equiv at *; rw [h]

theorem eqv_refl (a : Dns.Name) : Dns.Name.Equiv a a := rfl

theorem below_congr {a a' b b' : Dns.Name} (ha : Dns.Name.Equiv a a') (hb : Dns.Name.Equiv b b')
    (h : Dns.Name.AtOrBelow a b) : Dns.Name.AtOrBelow a' b' := by
  unfold Dns.Name.Equiv at ha hb; unfold Dns.Name.AtOrBelow at *; rw [← ha, ← hb]; exact h

theorem below_trans {a b c : Dns.Name} (h1 : Dns.Name.AtOrBelow a b) (h2 : Dns.Name.AtOrBelow b c) :
    Dns.Name.AtOrBelow a c := by
  unfold Dns.Name.AtOrBelow at *; exact List.IsSuffix.trans h2 h1

theorem below_refl (a : Dns.Name) : Dns.Name.AtOrBelow a a := by
  unfold Dns.Name.AtOrBelow; exact List.suffix_refl _

theorem below_of_eqv {a b : Dns.Name} (h : Dns.Name.Equiv a b) : Dns.Name.AtOrBelow a b := by
  unfold Dns.Name.Equiv at h; unfold Dns.Name.AtOrBelow; rw [h]


theorem ite_t {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem ite_f {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]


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
    refine ⟨?_, hown', by omega, hfl', h.zone, h.ttl, h.kind, h.rdlen⟩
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

theorem index_ok {T : Type} (x : Slice T) (i : Usize) (h : i.val < x.length) :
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

/-! ## The cuts of a zone -/

section Cuts

open Classical

/-- The dedup fold: keeps members of its input, keeps one of each class, and
meets every input member up to `Equiv`. -/
theorem dedup_fold (R : Dns.Name → Dns.Name → Prop) (top : List Dns.Name)
    (hR : ∀ a ∈ top, ∀ b ∈ top, ¬ Dns.Name.Equiv a b → R a b) :
    ∀ (l acc : List Dns.Name), (∀ x ∈ l, x ∈ top) → (∀ x ∈ acc, x ∈ top) → acc.Pairwise R →
      let res := l.foldl (fun acc n => if ∃ m ∈ acc, Dns.Name.Equiv m n then acc else acc ++ [n]) acc
      (∀ x ∈ res, x ∈ top) ∧ res.Pairwise R ∧ (∀ x ∈ acc, x ∈ res) ∧
        ∀ x ∈ l, ∃ c ∈ res, Dns.Name.Equiv c x := by
  intro l
  induction l with
  | nil => intro acc _ hacc hp; exact ⟨hacc, hp, fun x hx => hx, fun x hx => by cases hx⟩
  | cons n l ih =>
    intro acc hl hacc hp
    simp only [List.foldl_cons]
    by_cases hex : ∃ m ∈ acc, Dns.Name.Equiv m n
    · rw [ite_t hex]
      obtain ⟨h1, h2, h3, h4⟩ := ih acc (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hacc hp
      refine ⟨h1, h2, h3, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨m, hm, he⟩ := hex
        exact ⟨m, h3 m hm, he⟩
      · exact h4 x hx
    · rw [ite_f hex]
      have hnt := hl n (List.mem_cons_self ..)
      have hacc' : ∀ x ∈ acc ++ [n], x ∈ top := by
        intro x hx; rcases List.mem_append.mp hx with hx | hx
        · exact hacc x hx
        · rw [List.mem_singleton] at hx; rw [hx]; exact hnt
      have hp' : (acc ++ [n]).Pairwise R := by
        rw [List.pairwise_append]
        refine ⟨hp, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        exact hR a (hacc a ha) _ hnt (fun he => hex ⟨a, ha, he⟩)
      obtain ⟨h1, h2, h3, h4⟩ := ih (acc ++ [n]) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        hacc' hp'
      refine ⟨h1, h2, fun x hx => h3 x (List.mem_append_left _ hx), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨x, h3 x (List.mem_append_right _ (List.mem_singleton_self _)), eqv_refl _⟩
      · exact h4 x hx

/-- The cuts' shape for any filters and fold that compute `cutsOf`. -/
theorem cuts_general (origin : Dns.Name) (rs : List Dns.RR) (pb : Dns.RR → Bool)
    (hpb : ∀ r, pb r = true ↔ (r.type.val = Dns.RRType.ns ∧ Dns.Name.AtOrBelow r.name origin ∧
      ¬ Dns.Name.Equiv r.name origin))
    (pt : Dns.Name → Bool)
    (hpt : ∀ n, pt n = true ↔ ∀ m ∈ (rs.filter pb).map Dns.RR.name,
      Dns.Name.AtOrBelow n m → Dns.Name.Equiv n m)
    (g : List Dns.Name → Dns.Name → List Dns.Name)
    (hg : ∀ acc n, g acc n = if ∃ m ∈ acc, Dns.Name.Equiv m n then acc else acc ++ [n]) :
    let cuts := (((rs.filter pb).map Dns.RR.name).filter pt).foldl g []
    (∀ c ∈ cuts, ∃ r ∈ rs, r.type.val = Dns.RRType.ns ∧
      Dns.Name.AtOrBelow r.name origin ∧ ¬ Dns.Name.Equiv r.name origin ∧ r.name = c) ∧
    cuts.Pairwise (fun a b => ¬ Dns.Name.AtOrBelow a b ∧ ¬ Dns.Name.AtOrBelow b a) ∧
    (∀ r ∈ rs, r.type.val = Dns.RRType.ns → Dns.Name.AtOrBelow r.name origin →
      ¬ Dns.Name.Equiv r.name origin → ∃ c ∈ cuts, Dns.Name.AtOrBelow r.name c) := by
  intro cuts
  have hgf : g = fun acc n => if ∃ m ∈ acc, Dns.Name.Equiv m n then acc else acc ++ [n] := by
    funext acc n; exact hg acc n
  set below := (rs.filter pb).map Dns.RR.name with hbelow
  set top := below.filter pt with htop
  have hR : ∀ a ∈ top, ∀ b ∈ top, ¬ Dns.Name.Equiv a b →
      (¬ Dns.Name.AtOrBelow a b ∧ ¬ Dns.Name.AtOrBelow b a) := by
    intro a ha b hb hne
    rw [htop, List.mem_filter] at ha hb
    have ha2 := (hpt a).mp ha.2
    have hb2 := (hpt b).mp hb.2
    exact ⟨fun h => hne (ha2 b hb.1 h), fun h => hne (eqv_symm (hb2 a ha.1 h))⟩
  obtain ⟨h1, h2, -, h4⟩ := dedup_fold _ top hR top [] (fun x hx => hx)
    (by simp) List.Pairwise.nil
  have hcuts : cuts = top.foldl (fun acc n => if ∃ m ∈ acc, Dns.Name.Equiv m n then acc else acc ++ [n]) [] := by
    show (((rs.filter pb).map Dns.RR.name).filter pt).foldl g [] = _
    rw [hgf]
  rw [hcuts]
  refine ⟨?_, h2, ?_⟩
  · intro c hc
    have := h1 c hc
    rw [htop, List.mem_filter, hbelow, List.mem_map] at this
    obtain ⟨⟨r, hr, rfl⟩, -⟩ := this
    rw [List.mem_filter] at hr
    have := (hpb r).mp hr.2
    exact ⟨r, hr.1, this.1, this.2.1, this.2.2, rfl⟩
  · intro r hr hk hb hne
    have hmem : r.name ∈ below := by
      rw [hbelow, List.mem_map]
      exact ⟨r, List.mem_filter.mpr ⟨hr, (hpb r).mpr ⟨hk, hb, hne⟩⟩, rfl⟩
    have key : ∀ k, ∀ m ∈ below, m.length ≤ k → ∃ t ∈ top, Dns.Name.AtOrBelow m t := by
      intro k
      induction k with
      | zero =>
        intro m hm hl
        refine ⟨m, ?_, below_refl m⟩
        rw [htop, List.mem_filter]
        refine ⟨hm, (hpt m).mpr (fun m' _ hab => ?_)⟩
        have := DnsResponderNames.atOrBelow_length hab
        exact DnsResponderNames.atOrBelow_equiv_of_length hab (by omega)
      | succ k ih =>
        intro m hm hl
        by_cases htm : ∀ m' ∈ below, Dns.Name.AtOrBelow m m' → Dns.Name.Equiv m m'
        · exact ⟨m, List.mem_filter.mpr ⟨hm, (hpt m).mpr htm⟩, below_refl m⟩
        · simp only [not_forall] at htm
          obtain ⟨m', hm', hab, hne'⟩ := htm
          have hle := DnsResponderNames.atOrBelow_length hab
          have hlt : m'.length < m.length := by
            rcases Nat.lt_or_ge m'.length m.length with h | h
            · exact h
            · exact absurd (DnsResponderNames.atOrBelow_equiv_of_length hab (by omega)) hne'
          obtain ⟨t, ht, hbt⟩ := ih m' hm' (by omega)
          exact ⟨t, ht, below_trans hab hbt⟩
    obtain ⟨t, ht, hbt⟩ := key r.name.length r.name hmem (le_refl _)
    obtain ⟨c, hc, he⟩ := h4 t ht
    exact ⟨c, hc, below_congr (eqv_refl _) (eqv_symm he) hbt⟩

theorem cutsOf_props (origin : Dns.Name) (rs : List Dns.RR) :
    (∀ c ∈ cutsOf origin rs, ∃ r ∈ rs, r.type.val = Dns.RRType.ns ∧
      Dns.Name.AtOrBelow r.name origin ∧ ¬ Dns.Name.Equiv r.name origin ∧ r.name = c) ∧
    (cutsOf origin rs).Pairwise (fun a b => ¬ Dns.Name.AtOrBelow a b ∧ ¬ Dns.Name.AtOrBelow b a) ∧
    (∀ r ∈ rs, r.type.val = Dns.RRType.ns → Dns.Name.AtOrBelow r.name origin →
      ¬ Dns.Name.Equiv r.name origin → ∃ c ∈ cutsOf origin rs, Dns.Name.AtOrBelow r.name c) := by
  unfold cutsOf
  exact cuts_general origin rs _ (fun r => by simp) _ (fun n => by simp) _
    (fun acc n => by by_cases h : ∃ m ∈ acc, Dns.Name.Equiv m n <;> simp [h])

/-- Two members of a list of names none at or below another are the same
member when one is at or below the other. -/
theorem pairwise_eq_of_below {l : List Dns.Name}
    (hp : l.Pairwise (fun a b => ¬ Dns.Name.AtOrBelow a b ∧ ¬ Dns.Name.AtOrBelow b a))
    {a b : Dns.Name} (ha : a ∈ l) (hb : b ∈ l) (hab : Dns.Name.AtOrBelow a b) : a = b := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd hab (hp.1 b hb').1
    · exact absurd hab (hp.1 a ha').2
    · exact ih hp.2 ha' hb'

/-- A name is a cut of the zone, up to case, exactly when it owns an NS RR of
the zone strictly below the origin and no NS RR of the zone strictly below
the origin is strictly above it. -/
theorem mem_cutsOf_iff (origin : Dns.Name) (rs : List Dns.RR) (n : Dns.Name) :
    (∃ c ∈ cutsOf origin rs, Dns.Name.Equiv n c) ↔
      (∃ r ∈ rs, r.type.val = Dns.RRType.ns ∧ Dns.Name.AtOrBelow r.name origin ∧
        ¬ Dns.Name.Equiv r.name origin ∧ Dns.Name.Equiv r.name n) ∧
      (∀ r ∈ rs, r.type.val = Dns.RRType.ns → Dns.Name.AtOrBelow r.name origin →
        ¬ Dns.Name.Equiv r.name origin → Dns.Name.AtOrBelow n r.name → Dns.Name.Equiv n r.name) := by
  obtain ⟨hmem, hpw, hcov⟩ := cutsOf_props origin rs
  constructor
  · rintro ⟨c, hc, he⟩
    obtain ⟨r, hr, hk, hb, hne, rfl⟩ := hmem c hc
    refine ⟨⟨r, hr, hk, hb, hne, eqv_symm he⟩, fun r' hr' hk' hb' hne' hab => ?_⟩
    obtain ⟨c', hc', hrc'⟩ := hcov r' hr' hk' hb' hne'
    have h1 : Dns.Name.AtOrBelow r.name c' :=
      below_trans (below_congr he (eqv_refl _) hab) hrc'
    have hcc := pairwise_eq_of_below hpw hc hc' h1
    subst hcc
    have h2 : Dns.Name.AtOrBelow r'.name r.name := hrc'
    have h3 : Dns.Name.AtOrBelow r.name r'.name := below_congr he (eqv_refl _) hab
    have l1 := DnsResponderNames.atOrBelow_length h2
    have l2 := DnsResponderNames.atOrBelow_length h3
    exact eqv_trans he (DnsResponderNames.atOrBelow_equiv_of_length h3 (by omega))
  · rintro ⟨⟨r, hr, hk, hb, hne, he⟩, hall⟩
    obtain ⟨c, hc, hrc⟩ := hcov r hr hk hb hne
    obtain ⟨q, hq, hqk, hqb, hqn, rfl⟩ := hmem c hc
    exact ⟨q.name, hc, hall q hq hqk hqb hqn (below_congr he (eqv_refl _) hrc)⟩

/-- An RR that is not NS leaves the cuts as they are. -/
theorem cutsOf_snoc_of_not_ns (origin : Dns.Name) (rs : List Dns.RR) (x : Dns.RR)
    (hx : x.type.val ≠ Dns.RRType.ns) : cutsOf origin (rs ++ [x]) = cutsOf origin rs := by
  unfold cutsOf
  simp [List.filter_append, hx]

end Cuts

/-- What the code checks of a new RR `x` of a zone with origin `origin` and
RRs `rs`, for RFC 4034 5: a DS RR is at a cut, and an NS RR strictly below
the origin has no DS RR of the zone strictly below it. -/
structure NewDS (origin : Dns.Name) (rs : List Dns.RR) (x : Dns.RR) : Prop where
  atCut : x.type.val = 43 → ∃ c ∈ cutsOf origin rs, Dns.Name.Equiv x.name c
  noOcclude : x.type.val = Dns.RRType.ns → Dns.Name.AtOrBelow x.name origin →
    ¬ Dns.Name.Equiv x.name origin →
    ∀ d ∈ rs, d.type.val = 43 → ¬ (Dns.Name.AtOrBelow d.name x.name ∧ ¬ Dns.Name.Equiv d.name x.name)

/-- RFC 4034 5 after one more RR the code accepted. -/
theorem ds_snoc (origin : Dns.Name) (cls : Fin (2 ^ 16)) (rs : List Dns.RR) (x : Dns.RR)
    (h : ∀ r ∈ rs, r.rclass = cls → r.type.val = 43 → ∃ c ∈ cutsOf origin rs, Dns.Name.Equiv r.name c)
    (hx : NewDS origin rs x) :
    ∀ r ∈ rs ++ [x], r.rclass = cls → r.type.val = 43 →
      ∃ c ∈ cutsOf origin (rs ++ [x]), Dns.Name.Equiv r.name c := by
  intro r hr hrc hrt
  by_cases hxn : x.type.val = Dns.RRType.ns
  · simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · obtain ⟨⟨q, hq, hqk, hqb, hqn, hqe⟩, hall⟩ := (mem_cutsOf_iff origin rs r.name).mp (h r hr hrc hrt)
      refine (mem_cutsOf_iff origin _ r.name).mpr ⟨⟨q, List.mem_append_left _ hq, hqk, hqb, hqn, hqe⟩,
        fun q' hq' hqk' hqb' hqn' hab => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hq'
      rcases hq' with hq' | rfl
      · exact hall q' hq' hqk' hqb' hqn' hab
      · by_contra hne
        exact hx.noOcclude hxn hqb' hqn' r hr hrt ⟨hab, hne⟩
    · rw [hxn] at hrt; simp [Dns.RRType.ns] at hrt
  · rw [cutsOf_snoc_of_not_ns origin rs x hxn]
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact h r hr hrc hrt
    · exact hx.atCut hrt

/-! ## A zone's rules after one more RR -/

theorem structureSans_of (origin : Dns.Name) (cls : Fin (2 ^ 16)) (rs : List Dns.RR)
    (hv : Dns.Name.Valid origin)
    (hsoa : ∃ s ∈ rs, Dns.Name.Equiv s.name origin ∧ s.rclass = cls ∧ s.type.val = Dns.RRType.soa ∧
      ∀ r ∈ rs, (⟨origin, cutsOf origin rs⟩ : Dns.Zone).Contains r.name → r.rclass = cls →
        r.type.val = Dns.RRType.soa → Dns.SameRR s r)
    (hrr : ∀ r ∈ rs, Dns.Name.Valid r.name ∧ r.rclass = cls) (hnxt : Dns.ZoneNxtUnique rs)
    (hds : ∀ r ∈ rs, r.rclass = cls → r.type.val = 43 →
      ∃ c ∈ cutsOf origin rs, Dns.Name.Equiv r.name c) :
    StructureSans ⟨origin, cutsOf origin rs⟩ cls rs := by
  obtain ⟨hmem, hpw, hcov⟩ := cutsOf_props origin rs
  refine ⟨hv, hsoa, ?_, hpw, ?_, hnxt, hds⟩
  · intro c hc
    obtain ⟨r, hr, hk, hb, hne, rfl⟩ := hmem c hc
    exact ⟨(hrr r hr).1, hb, hne, r, hr, eqv_refl _, (hrr r hr).2, hk⟩
  · intro r hr _ hk hb hne
    exact hcov r hr hk hb hne

theorem zoneStructure_of (origin : Dns.Name) (cls : Fin (2 ^ 16)) (rs : List Dns.RR)
    (hv : Dns.Name.Valid origin)
    (hns : ∃ r ∈ rs, Dns.Name.Equiv r.name origin ∧ r.rclass = cls ∧ r.type.val = Dns.RRType.ns)
    (hsoa : ∃ s ∈ rs, Dns.Name.Equiv s.name origin ∧ s.rclass = cls ∧ s.type.val = Dns.RRType.soa ∧
      ∀ r ∈ rs, (⟨origin, cutsOf origin rs⟩ : Dns.Zone).Contains r.name → r.rclass = cls →
        r.type.val = Dns.RRType.soa → Dns.SameRR s r)
    (hrr : ∀ r ∈ rs, Dns.Name.Valid r.name ∧ r.rclass = cls) (hnxt : Dns.ZoneNxtUnique rs)
    (hds : ∀ r ∈ rs, r.rclass = cls → r.type.val = 43 →
      ∃ c ∈ cutsOf origin rs, Dns.Name.Equiv r.name c) :
    Dns.ZoneStructure ⟨origin, cutsOf origin rs⟩ cls rs :=
  (zoneStructure_iff _ _ _).mpr ⟨hns, structureSans_of origin cls rs hv hsoa hrr hnxt hds⟩

/-- What the code checks of a new RR `x` against the zone's RRs `rs`. -/
structure NewRR (rs : List Dns.RR) (x : Dns.RR) : Prop where
  cname : x.type.val = Dns.RRType.cname → ∀ b ∈ rs, Dns.Name.Equiv b.name x.name → Beside b.type.val
  noCname : x.type.val ≠ Dns.RRType.cname → ¬ Beside x.type.val →
    ∀ a ∈ rs, a.type.val = Dns.RRType.cname → ¬ Dns.Name.Equiv a.name x.name
  dnameAbove : ∀ d ∈ rs, d.type.val = 39 →
    ¬ (Dns.Name.AtOrBelow x.name d.name ∧ ¬ Dns.Name.Equiv x.name d.name)
  dname : x.type.val = 39 → (∀ r ∈ rs, ¬ (Dns.Name.AtOrBelow r.name x.name ∧
    ¬ Dns.Name.Equiv r.name x.name)) ∧ ∀ d ∈ rs, d.type.val = 39 → ¬ Dns.Name.Equiv d.name x.name
  nxt : x.type.val = 30 → ∀ b ∈ rs, b.type.val = 30 → ¬ Dns.Name.Equiv b.name x.name
  notSoa : x.type.val ≠ Dns.RRType.soa

theorem nxt_snoc (rs : List Dns.RR) (x : Dns.RR) (h : Dns.ZoneNxtUnique rs) (hx : NewRR rs x) :
    Dns.ZoneNxtUnique (rs ++ [x]) := by
  intro a ha hat b hb hab
  obtain ⟨hn, hc, ht⟩ := hab
  simp only [List.mem_append, List.mem_singleton] at ha hb
  rcases ha with ha | rfl <;> rcases hb with hb | rfl
  · exact h a ha hat b hb ⟨hn, hc, ht⟩
  · exact absurd hn (hx.nxt (by rw [← ht]; exact hat) a ha hat)
  · exact absurd (eqv_symm hn) (hx.nxt hat b hb (by rw [← ht]; exact hat))
  · rfl

theorem cname_snoc (rs : List Dns.RR) (x : Dns.RR) (h : Dns.CnameExclusive rs) (hx : NewRR rs x) :
    Dns.CnameExclusive (rs ++ [x]) := by
  intro a ha hac b hb hbn hbc
  simp only [List.mem_append, List.mem_singleton] at ha hb
  have hbes : ∀ k, Beside k → k = 24 ∨ k = 25 ∨ k = 30 ∨ k = 46 ∨ k = 47 := fun k hk => hk
  rcases ha with ha | rfl <;> rcases hb with hb | rfl
  · exact h a ha hac b hb hbn hbc
  · by_cases hxc : b.type.val = Dns.RRType.cname
    · have := hx.cname hxc a ha (eqv_symm hbn)
      rw [hac] at this; unfold Beside at this; simp [Dns.RRType.cname] at this
    · by_cases hxb : Beside b.type.val
      · rcases hbes _ hxb with h1 | h1 | h1 | h1 | h1 <;> simp [h1]
      · exact absurd (eqv_symm hbn) (hx.noCname hxc hxb a ha hac)
  · have := hx.cname hac b hb hbn
    rcases hbes _ this with h1 | h1 | h1 | h1 | h1 <;> simp [h1]
  · right; right; right; right; right; exact ⟨hac, rfl⟩

theorem dname_snoc (rs : List Dns.RR) (x : Dns.RR) (h : DnameRules rs) (hx : NewRR rs x) :
    DnameRules (rs ++ [x]) := by
  intro d hd hdt
  simp only [List.mem_append, List.mem_singleton] at hd
  rcases hd with hd | rfl
  · obtain ⟨h1, h2⟩ := h d hd hdt
    refine ⟨fun r hr hab => ?_, fun d' hd' hdt' he => ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact h1 r hr hab
      · by_contra hne; exact hx.dnameAbove d hd hdt ⟨hab, hne⟩
    · simp only [List.mem_append, List.mem_singleton] at hd'
      rcases hd' with hd' | rfl
      · exact h2 d' hd' hdt' he
      · exact absurd (eqv_symm he) ((hx.dname hdt').2 d hd hdt)
  · obtain ⟨h1, h2⟩ := hx.dname hdt
    refine ⟨fun r hr hab => ?_, fun d' hd' hdt' he => ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · by_contra hne; exact h1 r hr ⟨hab, hne⟩
      · exact eqv_refl _
    · simp only [List.mem_append, List.mem_singleton] at hd'
      rcases hd' with hd' | rfl
      · exact absurd he (h2 d' hd' hdt')
      · rfl

theorem below_antisymm {a b : Dns.Name} (h1 : Dns.Name.AtOrBelow a b) (h2 : Dns.Name.AtOrBelow b a) :
    Dns.Name.Equiv a b := by
  have l1 := DnsResponderNames.atOrBelow_length h1
  have l2 := DnsResponderNames.atOrBelow_length h2
  exact DnsResponderNames.atOrBelow_equiv_of_length h1 (by omega)

/-- An NS RR for a zone, at its origin or where it already holds NS RRs, meets
the code's checks against that zone. -/
theorem newRR_ns (origin : Dns.Name) (cls : Fin (2 ^ 16)) (rs : List Dns.RR)
    (h : RulesSans ⟨origin, cutsOf origin rs⟩ cls rs) (x : Dns.RR) (hxt : x.type.val = 2)
    (hcase : Dns.Name.Equiv origin x.name ∨ ∃ y ∈ rs, y.type.val = 2 ∧ Dns.Name.Equiv y.name x.name) :
    NewRR rs x := by
  obtain ⟨⟨-, ⟨s0, hs0, hs1, hs2, hs3, -⟩, -⟩, hcn, hdn, -, hcl⟩ := h
  refine ⟨fun hc => by rw [hxt] at hc; simp [Dns.RRType.cname] at hc, fun _ _ a ha hac he => ?_,
    fun d hd hdt ⟨hab, hne⟩ => ?_, fun hd => by rw [hxt] at hd; simp at hd,
    fun hn => by rw [hxt] at hn; simp at hn, by rw [hxt]; simp [Dns.RRType.soa]⟩
  · rcases hcase with he2 | ⟨y, hy, hyt, hye⟩
    · have := hcn a ha hac s0 hs0 (eqv_trans hs1 (eqv_trans he2 (eqv_symm he)))
        (by rw [(hcl s0 hs0).1, (hcl a ha).1])
      rw [hs3] at this; simp [Dns.RRType.soa, Dns.RRType.cname] at this
    · have := hcn a ha hac y hy (eqv_trans hye (eqv_symm he)) (by rw [(hcl y hy).1, (hcl a ha).1])
      rw [hyt] at this; simp [Dns.RRType.cname] at this
  · rcases hcase with he2 | ⟨y, hy, hyt, hye⟩
    · have hdo := (hcl d hd).2
      have h1 : Dns.Name.AtOrBelow origin d.name := below_congr (eqv_symm he2) (eqv_refl _) hab
      exact hne (eqv_trans (eqv_symm he2) (below_antisymm h1 hdo))
    · have := (hdn d hd hdt).1 y hy (below_congr (eqv_symm hye) (eqv_refl _) hab)
      exact hne (eqv_trans (eqv_symm hye) this)

/-- An NS RR for a zone, at its origin or where it already holds NS RRs, meets
RFC 4034 5 against that zone. -/
theorem newDS_ns (origin : Dns.Name) (cls : Fin (2 ^ 16)) (rs : List Dns.RR)
    (h : RulesSans ⟨origin, cutsOf origin rs⟩ cls rs) (x : Dns.RR) (hxt : x.type.val = 2)
    (hcase : Dns.Name.Equiv origin x.name ∨ ∃ y ∈ rs, y.type.val = 2 ∧ Dns.Name.Equiv y.name x.name) :
    NewDS origin rs x := by
  obtain ⟨⟨-, -, -, -, -, -, hds⟩, -, -, -, hcl⟩ := h
  refine ⟨fun h43 => by rw [hxt] at h43; simp at h43, fun _ hb hne d hd hdt ⟨hab, hne2⟩ => ?_⟩
  rcases hcase with he | ⟨y, hy, hyt, hye⟩
  · exact hne (eqv_symm he)
  · obtain ⟨-, hall⟩ := (mem_cutsOf_iff origin rs d.name).mp (hds d hd (hcl d hd).1 hdt)
    have hyb : Dns.Name.AtOrBelow y.name origin := below_congr (eqv_symm hye) (eqv_refl _) hb
    have hyn : ¬ Dns.Name.Equiv y.name origin := fun h => hne (eqv_trans (eqv_symm hye) h)
    have := hall y hy (by rw [hyt]; rfl) hyb hyn (below_congr (eqv_refl _) (eqv_symm hye) hab)
    exact hne2 (eqv_trans this hye)

/-- A zone's rules but its apex NS RRs after one more RR the code accepted. -/
theorem rulesSans_snoc (origin : Dns.Name) (cls : Fin (2 ^ 16)) (rs : List Dns.RR) (x : Dns.RR)
    (h : RulesSans ⟨origin, cutsOf origin rs⟩ cls rs) (hvalid : ∀ r ∈ rs, Dns.Name.Valid r.name)
    (hxv : Dns.Name.Valid x.name) (hxc : x.rclass = cls) (hxb : Dns.Name.AtOrBelow x.name origin)
    (hx : NewRR rs x) (hxds : NewDS origin rs x)
    (httl : ∀ a ∈ rs ++ [x], ∀ b ∈ rs ++ [x], Dns.SameRRSet a b → a.ttlRaw = b.ttlRaw) :
    RulesSans ⟨origin, cutsOf origin (rs ++ [x])⟩ cls (rs ++ [x]) := by
  obtain ⟨hzs, hcn, hdn, ⟨hnx, -⟩, hcl⟩ := h
  obtain ⟨hv, ⟨s0, hs0, hs1, hs2, hs3, hs4⟩, -, -, -, -, hds⟩ := hzs
  have hnx' := nxt_snoc rs x hnx hx
  refine ⟨?_, cname_snoc rs x hcn hx, dname_snoc rs x hdn hx, ⟨hnx', httl⟩, ?_⟩
  · apply structureSans_of origin cls _ hv
    · refine ⟨s0, List.mem_append_left _ hs0, hs1, hs2, hs3, fun r hr hc hrc hrt => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · refine hs4 r hr ⟨hc.1, fun c hcm hrb => ?_⟩ hrc hrt
        obtain ⟨hmem, -, -⟩ := cutsOf_props origin rs
        obtain ⟨-, -, hcov2⟩ := cutsOf_props origin (rs ++ [x])
        obtain ⟨q, hq, hqk, hqb, hqn, rfl⟩ := hmem c hcm
        obtain ⟨c', hc', hqc'⟩ := hcov2 q (List.mem_append_left _ hq) hqk hqb hqn
        exact hc.2 c' hc' (below_trans hrb hqc')
      · exact absurd hrt hx.notSoa
    · intro r hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact ⟨hvalid r hr, (hcl r hr).1⟩
      · exact ⟨hxv, hxc⟩
    · exact hnx'
    · exact ds_snoc origin cls rs x hds hxds
  · intro r hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact hcl r hr
    · exact ⟨hxc, hxb⟩

theorem apexNs_snoc {z z' : Dns.Zone} {cls : Fin (2 ^ 16)} {rs : List Dns.RR} (x : Dns.RR)
    (h : ApexNs z cls rs) (ho : z'.origin = z.origin) : ApexNs z' cls (rs ++ [x]) := by
  obtain ⟨r, hr, h1⟩ := h
  exact ⟨r, List.mem_append_left _ hr, by rw [ho]; exact h1⟩

/-- A zone's rules after one more RR the code accepted. -/
theorem zoneRules_snoc (origin : Dns.Name) (cls : Fin (2 ^ 16)) (rs : List Dns.RR) (x : Dns.RR)
    (h : ZoneRules ⟨origin, cutsOf origin rs⟩ cls rs) (hvalid : ∀ r ∈ rs, Dns.Name.Valid r.name)
    (hxv : Dns.Name.Valid x.name) (hxc : x.rclass = cls) (hxb : Dns.Name.AtOrBelow x.name origin)
    (hx : NewRR rs x) (hxds : NewDS origin rs x)
    (httl : ∀ a ∈ rs ++ [x], ∀ b ∈ rs ++ [x], Dns.SameRRSet a b → a.ttlRaw = b.ttlRaw) :
    ZoneRules ⟨origin, cutsOf origin (rs ++ [x])⟩ cls (rs ++ [x]) := by
  obtain ⟨ha, hs⟩ := (zoneRules_iff _ _ _).mp h
  exact (zoneRules_iff _ _ _).mpr ⟨apexNs_snoc x ha rfl,
    rulesSans_snoc origin cls rs x hs hvalid hxv hxc hxb hx hxds httl⟩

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
    {w : Option Nat} (hg : StoreGoodW MI w config s) (hz : DnsResponderRun.zoneRows MI s' = DnsResponderRun.zoneRows MI s)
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

/-- Writing octets past the mark and moving the mark keeps the invariant. -/
theorem good_of_octets {config : responder.Config} {s : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s) (t : O) (n : Usize)
    (hf : Frame (octetsOf MI s)
      (octetsOf MI { s with octets_len := n, arenas := { s.arenas with octets := t } })
      s.octets_len.val)
    (hn : s.octets_len.val ≤ n.val)
    (hl : (octetsOf MI { s with octets_len := n, arenas := { s.arenas with octets := t } }).length =
      (octetsOf MI s).length)
    (hn' : n.val ≤ (octetsOf MI s).length) :
    StoreGoodW MI w config { s with octets_len := n, arenas := { s.arenas with octets := t } } := by
  obtain ⟨hrr, -, hzo, hd⟩ := dataOf_frame MI (s := s)
    (s' := { s with octets_len := n, arenas := { s.arenas with octets := t } }) hg rfl rfl hf
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, sec, st, hsec0, hst0, h7, h8, h9, hhead⟩, hrows, hzrows, hzones,
    httl, horig, hbl, hapex⟩ := hg
  refine ⟨⟨h1, h2, h3, h4, h5, by rw [hl]; exact hn', sec, st, hsec0, hst0, h7, h8,
    by rw [hl]; exact h9, hhead⟩, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp hw => ?_⟩
  · intro r hr
    obtain ⟨x, hx⟩ := hrows r hr
    exact ⟨x, rowOk_frame hx hf hn⟩
  · intro z hz
    obtain ⟨⟨o, ho⟩, hc, hsoa⟩ := hzrows z hz
    exact ⟨⟨o, nameAt_frame ho hf hn⟩, hc, hsoa⟩
  · rw [hd]; exact hzones
  · rw [hd]; exact httl
  · intro i j hi hj hij hc
    have := horig i j hi hj hij hc
    rw [hzo i _ (List.getElem_mem hi), hzo j _ (List.getElem_mem hj)]
    exact this
  · intro b hb
    obtain ⟨m, hm, hno⟩ := hbl b hb
    exact ⟨m, nameAt_frame hm hf hn, by rw [hd]; exact hno⟩
  · rw [hzo p _ (List.getElem_mem hp)]
    exact hapex p hp hw

end Frame

/-! ## Loops over the rows -/

/-- A loop that answers true at the first index where `P` holds and false
past `len`. -/
theorem scan_true (len : Nat) (f : Usize → Result Bool) (P : Nat → Prop)
    (hstep : ∀ i : Usize, i.val < len →
      (P i.val ∧ f i = ok true) ∨ (¬ P i.val ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ f i = f i1))
    (hend : ∀ i : Usize, len ≤ i.val → f i = ok false) :
    ∀ k (i : Usize), len - i.val ≤ k →
      ∃ b, f i = ok b ∧ (b = true ↔ ∃ j, i.val ≤ j ∧ j < len ∧ P j) := by
  intro k
  induction k with
  | zero =>
    intro i hk
    refine ⟨false, hend i (by omega), ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j h1 h2; omega
  | succ k ih =>
    intro i hk
    by_cases hi : i.val < len
    · rcases hstep i hi with ⟨hp, hf⟩ | ⟨hp, i1, hi1, hf⟩
      · exact ⟨true, hf, by simp only [true_iff]; exact ⟨i.val, le_refl _, hi, hp⟩⟩
      · obtain ⟨b, hb, hiff⟩ := ih i1 (by omega)
        refine ⟨b, hf.trans hb, ?_⟩
        rw [hiff]
        constructor
        · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, by omega, h2, h3⟩
        · rintro ⟨j, h1, h2, h3⟩
          refine ⟨j, ?_, h2, h3⟩
          by_cases hj : j = i.val
          · subst hj; exact absurd h3 hp
          · omega
    · refine ⟨false, hend i (by omega), ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro j h1 h2; omega

/-- A loop that stops with a value other than `miss` at the first index
where `P` holds, and returns `miss` past `len`. -/
theorem scan_gen {α : Type} (len : Nat) (f : Usize → Result α) (miss : α) (P : Nat → Prop)
    (hstep : ∀ i : Usize, i.val < len →
      (P i.val ∧ ∃ v, f i = ok v ∧ v ≠ miss) ∨
        (¬ P i.val ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ f i = f i1))
    (hend : ∀ i : Usize, len ≤ i.val → f i = ok miss) :
    ∀ k (i : Usize), len - i.val ≤ k →
      ∃ v, f i = ok v ∧ (v = miss ↔ ∀ j, i.val ≤ j → j < len → ¬ P j) := by
  intro k
  induction k with
  | zero =>
    intro i hk
    exact ⟨miss, hend i (by omega), by simp only [true_iff]; intro j h1 h2; omega⟩
  | succ k ih =>
    intro i hk
    by_cases hi : i.val < len
    · rcases hstep i hi with ⟨hp, v, hf, hv⟩ | ⟨hp, i1, hi1, hf⟩
      · refine ⟨v, hf, ?_⟩
        simp only [hv, false_iff, not_forall]
        exact ⟨i.val, le_refl _, hi, by simpa using hp⟩
      · obtain ⟨v, hv, hiff⟩ := ih i1 (by omega)
        refine ⟨v, hf.trans hv, ?_⟩
        rw [hiff]
        constructor
        · intro hall j h1 h2
          by_cases hj : j = i.val
          · subst hj; exact hp
          · exact hall j (by omega) h2
        · intro hall j h1 h2; exact hall j (by omega) h2
    · exact ⟨miss, hend i (by omega), by simp only [true_iff]; intro j h1 h2; omega⟩

/-- `scan_gen` that also says what the value at a stop holds. -/
theorem scan_hit {α : Type} (len : Nat) (f : Usize → Result α) (miss : α) (P : Nat → Prop)
    (H : Nat → α → Prop)
    (hstep : ∀ i : Usize, i.val < len →
      (P i.val ∧ ∃ v, f i = ok v ∧ v ≠ miss ∧ H i.val v) ∨
        (¬ P i.val ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ f i = f i1))
    (hend : ∀ i : Usize, len ≤ i.val → f i = ok miss) :
    ∀ k (i : Usize), len - i.val ≤ k →
      ∃ v, f i = ok v ∧ (v = miss ↔ ∀ j, i.val ≤ j → j < len → ¬ P j) ∧
        (v ≠ miss → ∃ j, i.val ≤ j ∧ j < len ∧ H j v) := by
  intro k
  induction k with
  | zero =>
    intro i hk
    exact ⟨miss, hend i (by omega), by simp only [true_iff]; intro j h1 h2; omega,
      fun h => absurd rfl h⟩
  | succ k ih =>
    intro i hk
    by_cases hi : i.val < len
    · rcases hstep i hi with ⟨hp, v, hf, hv, hh⟩ | ⟨hp, i1, hi1, hf⟩
      · refine ⟨v, hf, ?_, fun _ => ⟨i.val, le_refl _, hi, hh⟩⟩
        simp only [hv, false_iff, not_forall]
        exact ⟨i.val, le_refl _, hi, by simpa using hp⟩
      · obtain ⟨v, hv, hiff, hhit⟩ := ih i1 (by omega)
        refine ⟨v, hf.trans hv, ?_, fun hn => ?_⟩
        · rw [hiff]
          constructor
          · intro hall j h1 h2
            by_cases hj : j = i.val
            · subst hj; exact hp
            · exact hall j (by omega) h2
          · intro hall j h1 h2; exact hall j (by omega) h2
        · obtain ⟨j, h1, h2, h3⟩ := hhit hn
          exact ⟨j, by omega, h2, h3⟩
    · exact ⟨miss, hend i (by omega), by simp only [true_iff]; intro j h1 h2; omega,
        fun h => absurd rfl h⟩

/-- A loop that returns `miss` from `i`: no index from `i` on has `P`. -/
theorem scan_miss {α : Type} (len : Nat) (f : Usize → Result α) (miss : α) (P : Nat → Prop)
    (hstep : ∀ i : Usize, i.val < len → f i = ok miss →
      ¬ P i.val ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ f i1 = ok miss) :
    ∀ k (i : Usize), len - i.val ≤ k → f i = ok miss → ∀ j, i.val ≤ j → j < len → ¬ P j := by
  intro k
  induction k with
  | zero => intro i hk _ j h1 h2; omega
  | succ k ih =>
    intro i hk hf j h1 h2
    obtain ⟨hp, i1, hi1, hf1⟩ := hstep i (by omega) hf
    by_cases hj : j = i.val
    · subst hj; exact hp
    · exact ih i1 (by omega) hf1 j (by omega) h2

section Rows

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

theorem record_ok_row (hlaw : DnsResponderArena.MemoryLawful MI) (s : responder.Server M Z R B O S X)
    (hsz : s.records_len.val ≤
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (i : Usize) (hi : i.val < s.records_len.val) :
    ∃ h : i.val < (recordRows MI s).length,
      responder.store.Server.record MI s i = ok ((recordRows MI s)[i.val]'h) := by
  obtain ⟨rows, hrows⟩ := ref_ok hlaw.2.1 s.arenas.records
  have hl := listOf_ok _ _ _ hrows
  have hlen : i.val < rows.length := by rw [hl] at hsz; simp only [Slice.length]; omega
  refine ⟨by simp [recordRows]; omega, ?_⟩
  unfold responder.store.Server.record
  have hlt : i < Slice.len rows := by simpa using hlen
  simp only [hrows, bind_ok, hlt, ↓reduceIte, index_ok rows i hlen]
  congr 1
  simp only [recordRows, hl, List.getElem_take]

theorem octets_ok (hlaw : DnsResponderArena.MemoryLawful MI) (s : responder.Server M Z R B O S X) :
    ∃ oc, responder.store.Server.octets MI s = ok oc ∧ octetsOf MI s = wireOf oc.val := by
  obtain ⟨oc, hoc⟩ := ref_ok hlaw.2.2.2.1 s.arenas.octets
  refine ⟨oc, hoc, ?_⟩
  simp only [octetsOf]; rw [listOf_ok _ _ _ hoc]

/-- A name in line, read as `zones_below_rfc` asks. -/
theorem drop_of_nameAt {o : Dns.Bytes} {lim a l : Nat} {n : Dns.Name} (oc : Slice U8)
    (ho : o = wireOf oc.val) (h : NameAt o lim a l n) :
    (oc.val.drop a).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ o.drop (a + l) := by
  obtain ⟨-, hl, -, hs⟩ := h
  have : (oc.val.drop a).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = o.drop a := by
    rw [ho]; simp [wireOf, List.map_drop]
  rw [this, ← hs, Dns.slice, ← List.drop_drop]
  exact (List.take_append_drop _ _).symm

theorem recordRows_length {config : responder.Config} {s : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s) : (recordRows MI s).length = s.records_len.val := by
  simp only [recordRows, List.length_take]; have := hg.sizes.records; omega

theorem zoneRows_length {config : responder.Config} {s : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s) : (DnsResponderRun.zoneRows MI s).length = s.zones_len.val := by
  simp only [DnsResponderRun.zoneRows, List.length_take]; have := hg.sizes.zones; omega

/-- The RR of each row in use. -/
theorem held_iff (s : responder.Server M Z R B O S X) (Q : Dns.RR → Prop) :
    (∃ y ∈ (dataOf MI s).held, Q y) ↔
      ∃ j, ∃ h : j < (recordRows MI s).length, ∃ y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'h) = some y ∧ Q y := by
  simp only [dataOf, List.mem_filterMap]
  constructor
  · rintro ⟨y, ⟨r, hr, hry⟩, hq⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    exact ⟨j, hj, y, hry, hq⟩
  · rintro ⟨j, hj, y, hry, hq⟩
    exact ⟨y, ⟨_, List.getElem_mem hj, hry⟩, hq⟩

/-- `any_data_below`: whether any record held is at or below the name. -/
theorem any_data_below_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x : Slice U8)
    (n : Dns.Name) (hv : Dns.Name.Valid n) (hx : wireOf x.val = n.flat) :
    ∃ b, responder.store.Server.any_data_below MI s x = ok b ∧
      (b = true ↔ ∃ y ∈ (dataOf MI s).held, Dns.Name.AtOrBelow y.name n) := by
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  have hlen := recordRows_length MI hg
  have hy : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by
    simpa [wireOf] using hx
  obtain ⟨b, hb, hiff⟩ := scan_true s.records_len.val
    (responder.store.Server.any_data_below_loop MI s x)
    (fun j => ∃ h : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'h) = some y ∧ Dns.Name.AtOrBelow y.name n)
    (by
      intro i hi
      obtain ⟨hil, hrec⟩ := record_ok_row MI hlaw s hg.sizes.records i hi
      obtain ⟨y, hy0⟩ := hg.rows _ (List.getElem_mem hil)
      obtain ⟨res, hres, hresv⟩ := DnsEngineNames.zones_below_rfc oc x
        ((recordRows MI s)[i.val]'hil).owner 0#usize y.name n _ _ hy0.owner.1 hv
        (drop_of_nameAt oc hov hy0.owner) hy
      rw [responder.store.Server.any_data_below_loop]
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, hoc, hres, bind_ok]
      cases res
      · right
        refine ⟨?_, ?_⟩
        · rintro ⟨h, y', hy', hab⟩
          rw [hy0.rr, Option.some.injEq] at hy'
          subst hy'
          exact absurd (hresv.mpr hab) (by simp)
        · obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize)
            (by scalar_tac))
          refine ⟨i1, by scalar_tac, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, hi1, bind_ok]
      · left
        exact ⟨⟨hil, y, hy0.rr, hresv.mp rfl⟩, by simp⟩)
    (by
      intro i hi
      rw [responder.store.Server.any_data_below_loop]
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp [this])
    (s.records_len.val + 1) 0#usize (by omega)
  refine ⟨b, hb, ?_⟩
  rw [hiff, held_iff MI s]
  constructor
  · rintro ⟨j, -, hj, h, y, hy', hab⟩
    exact ⟨j, h, y, hy', hab⟩
  · rintro ⟨j, h, y, hy', hab⟩
    exact ⟨j, by simp, by omega, h, y, hy', hab⟩

/-- Row `i` in use, and the RR it reads as. -/
theorem row_view (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (i : Usize)
    (hi : i.val < s.records_len.val) :
    ∃ (hil : i.val < (recordRows MI s).length) (y : Dns.RR),
      responder.store.Server.record MI s i = ok ((recordRows MI s)[i.val]'hil) ∧
      RowOk (octetsOf MI s) s.octets_len.val (DnsResponderRun.zoneRows MI s)
        ((recordRows MI s)[i.val]'hil) y := by
  obtain ⟨hil, hrec⟩ := record_ok_row MI hlaw s hg.sizes.records i hi
  obtain ⟨y, hy⟩ := hg.rows _ (List.getElem_mem hil)
  exact ⟨hil, y, hrec, hy⟩

/-- `owned_by`: whether row `i`'s owner is the name. -/
theorem owned_by_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (i : Usize)
    (hi : i.val < s.records_len.val) (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes)
    (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) :
    ∃ (hil : i.val < (recordRows MI s).length) (y : Dns.RR) (b : Bool),
      responder.store.Server.record MI s i = ok ((recordRows MI s)[i.val]'hil) ∧
      RowOk (octetsOf MI s) s.octets_len.val (DnsResponderRun.zoneRows MI s)
        ((recordRows MI s)[i.val]'hil) y ∧
      responder.store.Server.owned_by MI s i x a = ok b ∧ (b = true ↔ Dns.Name.Equiv y.name n) := by
  obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨b, hb, hbv⟩ := DnsEngineNames.zones_same_name_rfc oc x _ a y.name n _ _ hy.owner.1 hv
    (drop_of_nameAt oc hov hy.owner) hx
  refine ⟨hil, y, b, hrec, hy, ?_, hbv⟩
  unfold responder.store.Server.owned_by
  simp only [hrec, hoc, bind_ok, hb]

theorem lt_records {config : responder.Config} {s : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s) {j : Nat} (hj : j < (recordRows MI s).length) :
    j < s.records_len.val := by
  rw [recordRows_length MI hg] at hj; exact hj

/-- `first_at`: none exactly when no row of zone `z` (of TYPE `k` when given)
is owned by the name. -/
theorem first_at_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize) (x : Slice U8)
    (a : Usize) (k : Option U16) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) :
    ∃ o, responder.store.Server.first_at MI s z x a k = ok o ∧
      (o = none ↔ ∀ j (hj : j < (recordRows MI s).length) y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
        ((recordRows MI s)[j]'hj).zone = z → (∀ kk, k = some kk → ((recordRows MI s)[j]'hj).kind = kk) →
        ¬ Dns.Name.Equiv y.name n) := by
  obtain ⟨o, ho, hiff⟩ := scan_gen s.records_len.val
    (responder.store.Server.first_at_loop MI s z x a k) none
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ (∀ kk, k = some kk → ((recordRows MI s)[j]'hj).kind = kk) ∧
      Dns.Name.Equiv y.name n)
    (by
      intro i hi
      obtain ⟨hil, y, b, hrec, hy, hown, hb⟩ := owned_by_spec MI hlaw hg i hi x a n rest hv hx
      have hf := responder.store.Server.first_at_loop.eq_1 MI s z x a k i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at hf
      rw [hf]
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hnext : ∃ i2 : Usize, i2.val = i.val + 1 ∧
          (do let i3 ← i + 1#usize; responder.store.Server.first_at_loop MI s z x a k i3) =
            responder.store.Server.first_at_loop MI s z x a k i2 :=
        ⟨i1, by scalar_tac, by simp only [hi1, bind_ok]⟩
      by_cases hz : ((recordRows MI s)[i.val]'hil).zone = z
      · rw [ite_t hz]
        cases k with
        | none =>
          simp only [bind_ok, hown, Bool.true_and]
          cases b
          · right
            refine ⟨?_, hnext⟩
            rintro ⟨h, y', hy', -, -, he⟩
            rw [hy.rr, Option.some.injEq] at hy'; subst hy'
            exact absurd (hb.mpr he) (by simp)
          · left
            exact ⟨⟨hil, y, hy.rr, hz, by simp, hb.mp rfl⟩, some i, by simp, by simp⟩
        | some kk =>
          simp only [bind_ok, hown]
          by_cases hk : ((recordRows MI s)[i.val]'hil).kind = kk
          · simp only [show (((recordRows MI s)[i.val]'hil).kind = kk) = True from eq_true hk,
              decide_true, Bool.true_and]
            cases b
            · right
              refine ⟨?_, hnext⟩
              rintro ⟨h, y', hy', -, -, he⟩
              rw [hy.rr, Option.some.injEq] at hy'; subst hy'
              exact absurd (hb.mpr he) (by simp)
            · left
              exact ⟨⟨hil, y, hy.rr, hz, by simp [hk], hb.mp rfl⟩, some i, by simp, by simp⟩
          · simp only [show (((recordRows MI s)[i.val]'hil).kind = kk) = False from eq_false hk,
              decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            right
            refine ⟨?_, hnext⟩
            rintro ⟨h, y', -, -, hkk, -⟩
            exact hk (hkk kk rfl)
      · rw [ite_f hz]
        right
        refine ⟨?_, hnext⟩
        rintro ⟨h, y', -, hz', -⟩
        exact hz hz')
    (by
      intro i hi
      rw [responder.store.Server.first_at_loop]
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp [this])
    (s.records_len.val + 1) 0#usize (by omega)
  refine ⟨o, ho, ?_⟩
  rw [hiff]
  constructor
  · intro hall j hj y hy hz hk he
    exact hall j (by simp) (lt_records MI hg hj) ⟨hj, y, hy, hz, hk, he⟩
  · rintro hall j - hj ⟨h, y, hy, hz, hk, he⟩
    exact hall j h y hy hz hk he

theorem next_ok {α : Type} (f : Usize → Result α) (i : Usize) (hi : i.val + 1 ≤ Usize.max) :
    ∃ i1 : Usize, i1.val = i.val + 1 ∧ (do let i2 ← i + 1#usize; f i2) = f i1 := by
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize)
    (by scalar_tac))
  exact ⟨i1, by scalar_tac, by simp only [hi1, bind_ok]⟩

theorem records_room {i n : Usize} (hi : i.val < n.val) :
    i.val + 1 ≤ Usize.max := by scalar_tac

/-- Zone row `i` in use. -/
theorem zone_view (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (i : Usize)
    (hi : i.val < s.zones_len.val) :
    ∃ hil : i.val < (DnsResponderRun.zoneRows MI s).length,
      responder.store.Server.zone MI s i = ok ((DnsResponderRun.zoneRows MI s)[i.val]'hil) := by
  obtain ⟨rows, hrows⟩ := ref_ok hlaw.1 s.arenas.zones
  have hl := listOf_ok _ _ _ hrows
  have hsz := hg.sizes.zones
  have hlen : i.val < rows.length := by rw [hl] at hsz; simp only [Slice.length]; omega
  refine ⟨by rw [zoneRows_length MI hg]; exact hi, ?_⟩
  unfold responder.store.Server.zone
  have hlt : i < Slice.len rows := by simpa using hlen
  simp only [hrows, bind_ok, hlt, ↓reduceIte, index_ok rows i hlen]
  congr 1
  simp only [DnsResponderRun.zoneRows, hl, List.getElem_take]

/-- `dname_above`: none exactly when no DNAME of zone `z` has the name
strictly below its owner. -/
theorem dname_above_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize) (x : Slice U8)
    (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) :
    ∃ o, responder.store.Server.dname_above MI s z x a = ok o ∧
      (o = none → ∀ j (hj : j < (recordRows MI s).length) y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
        ((recordRows MI s)[j]'hj).zone = z → ((recordRows MI s)[j]'hj).kind = responder.store.DNAME →
        ¬ (Dns.Name.AtOrBelow n y.name ∧ ¬ Dns.Name.Equiv n y.name)) := by
  obtain ⟨o, ho, hiff, -⟩ := scan_hit s.records_len.val
    (responder.store.Server.dname_above_loop MI s z x a) none
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ ((recordRows MI s)[j]'hj).kind = responder.store.DNAME ∧
      Dns.Name.AtOrBelow n y.name ∧ ¬ Dns.Name.Equiv n y.name) (fun _ _ => True)
    (by
      intro i hi
      obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      have hf := responder.store.Server.dname_above_loop.eq_1 MI s z x a i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at hf
      obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.dname_above_loop MI s z x a) i
        (records_room hi)
      split at hf
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨b, hb, hbv⟩ := DnsResponderNames.strictly_below_rfc x oc a _ n y.name _ _ hv
          hy.owner.1 hx (drop_of_nameAt oc hov hy.owner)
        simp only [hoc, hb, bind_ok] at hf
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hf
          right
          refine ⟨?_, i1, hi1, hf.trans hnext⟩
          rintro ⟨h, y', hy', -, -, he⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hbv.mpr he) (by simp)
        · simp only [↓reduceIte] at hf
          left
          exact ⟨⟨hil, y, hy.rr, hc.1, hc.2, hbv.mp rfl⟩, some i, hf, by simp, trivial⟩
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
        right
        refine ⟨?_, i1, hi1, hf.trans hnext⟩
        rintro ⟨h, y', -, hz, hk, -⟩
        exact hc hz hk)
    (by
      intro i hi
      have hf := responder.store.Server.dname_above_loop.eq_1 MI s z x a i
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp only [this, ↓reduceIte] at hf
      exact hf)
    (s.records_len.val + 1) 0#usize (by omega)
  refine ⟨o, ho, fun hn j hj y hy hz hk he => ?_⟩
  exact (hiff.mp hn) j (by simp) (lt_records MI hg hj) ⟨hj, y, hy, hz, hk, he⟩

/-- `below_owner`: false exactly when no row of zone `z` is strictly below the
name. -/
theorem below_owner_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize) (x : Slice U8)
    (n : Dns.Name) (hv : Dns.Name.Valid n) (hx : wireOf x.val = n.flat) :
    ∃ b, responder.store.Server.below_owner MI s z x = ok b ∧
      (b = false → ∀ j (hj : j < (recordRows MI s).length) y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
        ((recordRows MI s)[j]'hj).zone = z →
        ¬ (Dns.Name.AtOrBelow y.name n ∧ ¬ Dns.Name.Equiv y.name n)) := by
  have hy0 : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by
    simpa [wireOf] using hx
  obtain ⟨o, ho, hiff, -⟩ := scan_hit s.records_len.val
    (responder.store.Server.below_owner_loop MI s z x) false
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧
      Dns.Name.AtOrBelow y.name n ∧ ¬ Dns.Name.Equiv y.name n) (fun _ _ => True)
    (by
      intro i hi
      obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      have hf := responder.store.Server.below_owner_loop.eq_1 MI s z x i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at hf
      obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.below_owner_loop MI s z x) i
        (records_room hi)
      split at hf
      · rename_i hc
        obtain ⟨b, hb, hbv⟩ := DnsResponderNames.strictly_below_rfc oc x _ 0#usize y.name n _ _
          hy.owner.1 hv (drop_of_nameAt oc hov hy.owner) hy0
        simp only [hoc, hb, bind_ok] at hf
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hf
          right
          refine ⟨?_, i1, hi1, hf.trans hnext⟩
          rintro ⟨h, y', hy', -, he⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hbv.mpr he) (by simp)
        · simp only [↓reduceIte] at hf
          left
          exact ⟨⟨hil, y, hy.rr, hc, hbv.mp rfl⟩, true, hf, by simp, trivial⟩
      · rename_i hc
        right
        refine ⟨?_, i1, hi1, hf.trans hnext⟩
        rintro ⟨h, y', -, hz, -⟩
        exact hc hz)
    (by
      intro i hi
      have hf := responder.store.Server.below_owner_loop.eq_1 MI s z x i
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp only [this, ↓reduceIte] at hf
      exact hf)
    (s.records_len.val + 1) 0#usize (by omega)
  refine ⟨o, ho, fun hn j hj y hy hz he => ?_⟩
  exact (hiff.mp hn) j (by simp) (lt_records MI hg hj) ⟨hj, y, hy, hz, he⟩


theorem beside_cname_eq (k : U16) :
    responder.store.beside_cname k = ok (decide (Beside k.val)) := by
  unfold responder.store.beside_cname responder.store.NXT
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.eq_equiv]
  unfold Beside
  constructor <;> intro h <;> scalar_tac

/-- `other_than_cname`: false exactly when no row of zone `z` of a TYPE that
may not be beside a CNAME, CNAME aside, is owned by the name. -/
theorem other_than_cname_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize) (x : Slice U8)
    (n : Dns.Name) (hv : Dns.Name.Valid n) (hx : wireOf x.val = n.flat) :
    ∃ b, responder.store.Server.other_than_cname MI s z x = ok b ∧
      (b = false → ∀ j (hj : j < (recordRows MI s).length) y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
        ((recordRows MI s)[j]'hj).zone = z → ¬ Beside ((recordRows MI s)[j]'hj).kind.val →
        ((recordRows MI s)[j]'hj).kind ≠ responder.store.CNAME → ¬ Dns.Name.Equiv y.name n) := by
  have hy0 : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by
    simpa [wireOf] using hx
  obtain ⟨o, ho, hiff, -⟩ := scan_hit s.records_len.val
    (responder.store.Server.other_than_cname_loop MI s z x) false
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ ¬ Beside ((recordRows MI s)[j]'hj).kind.val ∧
      ((recordRows MI s)[j]'hj).kind ≠ responder.store.CNAME ∧ Dns.Name.Equiv y.name n)
    (fun _ _ => True)
    (by
      intro i hi
      obtain ⟨hil, y, b, hrec, hy, hown, hb⟩ := owned_by_spec MI hlaw hg i hi x 0#usize n [] hv hy0
      have hf := responder.store.Server.other_than_cname_loop.eq_1 MI s z x i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok, beside_cname_eq] at hf
      obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.other_than_cname_loop MI s z x) i
        (records_room hi)
      split at hf
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
          bne_iff_ne, ne_eq] at hc
        simp only [hown, bind_ok] at hf
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hf
          right
          refine ⟨?_, i1, hi1, hf.trans hnext⟩
          rintro ⟨h, y', hy', -, -, -, he⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hb.mpr he) (by simp)
        · simp only [↓reduceIte] at hf
          left
          exact ⟨⟨hil, y, hy.rr, hc.1.1, hc.1.2, hc.2, hb.mp rfl⟩, true, hf, by simp, trivial⟩
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
          bne_iff_ne, ne_eq, not_and, not_not] at hc
        right
        refine ⟨?_, i1, hi1, hf.trans hnext⟩
        rintro ⟨h, y', -, hz, hk, hc5, -⟩
        exact hc5 (hc ⟨hz, hk⟩))
    (by
      intro i hi
      have hf := responder.store.Server.other_than_cname_loop.eq_1 MI s z x i
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp only [this, ↓reduceIte] at hf
      exact hf)
    (s.records_len.val + 1) 0#usize (by omega)
  refine ⟨o, ho, fun hn j hj y hy hz hk hc he => ?_⟩
  exact (hiff.mp hn) j (by simp) (lt_records MI hg hj) ⟨hj, y, hy, hz, hk, hc, he⟩

theorem nameAt_unique {o : Dns.Bytes} {lim lim' a l : Nat} {m m' : Dns.Name}
    (h : NameAt o lim a l m) (h' : NameAt o lim' a l m') : m = m' := by
  have e1 := nameAt_of h
  have e2 := nameAt_of h'
  rw [e1] at e2; exact Option.some.inj e2

/-- `is_blocked`: false exactly when the name is at or below no blocked
name. -/
theorem is_blocked_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x : Slice U8)
    (n : Dns.Name) (hv : Dns.Name.Valid n) (hx : wireOf x.val = n.flat) :
    ∃ b, responder.store.Server.is_blocked MI s x 0#usize = ok b ∧
      (b = false → ∀ br ∈ blockedRows MI s, ∀ m,
        NameAt (octetsOf MI s) s.octets_len.val br.name.val br.len.val m →
        ¬ Dns.Name.AtOrBelow n m) := by
  have hy0 : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by
    simpa [wireOf] using hx
  obtain ⟨rows, hrows⟩ := ref_ok hlaw.2.2.1 s.arenas.blocked
  have hl := listOf_ok _ _ _ hrows
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  have hbr : ∀ j (hj : j < s.blocked_len.val) (hjr : j < rows.length),
      rows.val[j]'hjr ∈ blockedRows MI s := by
    intro j hj hjr
    simp only [blockedRows, hl]
    exact List.mem_iff_getElem.mpr ⟨j, by simp only [List.length_take]; simp only [Slice.length] at hjr; omega, by simp⟩
  obtain ⟨o, ho, hiff, -⟩ := scan_hit s.blocked_len.val
    (responder.store.Server.is_blocked_loop MI s.zones_len s.records_len s.blocked_len s.octets_len
      s.config s.truncate s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage
      s.arenas.sections s.scratch x 0#usize rows) false
    (fun j => ∃ hj : j < rows.length, ∃ m,
      NameAt (octetsOf MI s) s.octets_len.val (rows.val[j]'hj).name.val (rows.val[j]'hj).len.val m ∧
      Dns.Name.AtOrBelow n m) (fun _ _ => True)
    (by
      intro i hi
      have hf := responder.store.Server.is_blocked_loop.eq_1 MI s.zones_len s.records_len
        s.blocked_len s.octets_len s.config s.truncate s.arenas.zones s.arenas.records s.arenas.blocked
        s.arenas.octets s.arenas.stage s.arenas.sections s.scratch x 0#usize rows i
      have hlt : i < s.blocked_len := by simpa using hi
      simp only [hlt, ↓reduceIte] at hf
      obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.is_blocked_loop MI s.zones_len
        s.records_len s.blocked_len s.octets_len s.config s.truncate s.arenas.zones s.arenas.records
        s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections s.scratch x 0#usize rows) i
        (records_room hi)
      split at hf
      · rename_i hc
        have hil : i.val < rows.length := by simpa using hc
        obtain ⟨m, hm, -⟩ := hg.blocked _ (hbr i.val hi hil)
        have hoc' : MI.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref s.arenas.octets = ok oc := hoc
        obtain ⟨b, hb, hbv⟩ := DnsEngineNames.zones_below_rfc x oc 0#usize _ n m _ _ hv hm.1 hy0
          (drop_of_nameAt oc hov hm)
        simp only [index_ok rows i hil, responder.store.Server.octets, hoc', hb, bind_ok] at hf
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hf
          right
          refine ⟨?_, i1, hi1, hf.trans hnext⟩
          rintro ⟨h, m', hm', he⟩
          rw [nameAt_unique hm' hm] at he
          exact absurd (hbv.mpr he) (by simp)
        · simp only [↓reduceIte] at hf
          left
          exact ⟨⟨hil, m, hm, hbv.mp rfl⟩, true, hf, by simp, trivial⟩
      · rename_i hc
        right
        refine ⟨?_, i1, hi1, hf.trans hnext⟩
        rintro ⟨h, -⟩
        exact hc (by simpa using h))
    (by
      intro i hi
      have hf := responder.store.Server.is_blocked_loop.eq_1 MI s.zones_len s.records_len
        s.blocked_len s.octets_len s.config s.truncate s.arenas.zones s.arenas.records s.arenas.blocked
        s.arenas.octets s.arenas.stage s.arenas.sections s.scratch x 0#usize rows i
      have : ¬ i < s.blocked_len := by simp only [UScalar.lt_equiv]; omega
      simp only [this, ↓reduceIte] at hf
      exact hf)
    (s.blocked_len.val + 1) 0#usize (by omega)
  refine ⟨o, ?_, ?_⟩
  · unfold responder.store.Server.is_blocked
    simp only [hrows, bind_ok]
    exact ho
  · intro hn br hbm m hm he
    simp only [blockedRows, hl] at hbm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbm
    simp only [List.length_take] at hj
    have hjr : j < rows.length := by simp only [Slice.length]; omega
    exact (hiff.mp hn) j (by simp) (by omega) ⟨hjr, m, by simpa using hm, he⟩

theorem octet_spec (x : Slice U8) (a : Usize) :
    ∃ c, responder.names.octet x a = ok c ∧ c.val = Dns.octet (wireOf x.val) a.val := by
  unfold responder.names.octet
  by_cases h : a < Slice.len x
  · have hl : a.val < x.length := by simpa using h
    refine ⟨_, by simp only [h, ↓reduceIte]; exact index_ok x a hl, ?_⟩
    simp [Dns.octet, wireOf, List.getD_eq_getElem?_getD, hl]
  · refine ⟨0#u8, by simp [h], ?_⟩
    have hl : x.length ≤ a.val := by simp only [UScalar.lt_equiv, Slice.len_val, not_lt] at h; exact h
    simp [Dns.octet, wireOf, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp only [Slice.length] at hl; omega)]
    rfl

theorem octet_congr (x x' : Slice U8) (a a' : Usize)
    (h : Dns.octet (wireOf x.val) a.val = Dns.octet (wireOf x'.val) a'.val) :
    responder.names.octet x a = responder.names.octet x' a' := by
  obtain ⟨c, hc, hcv⟩ := octet_spec x a
  obtain ⟨c', hc', hcv'⟩ := octet_spec x' a'
  rw [hc, hc']
  congr 1
  apply UScalar.eq_of_val_eq; rw [hcv, hcv', h]

/-- `covered` reads only the TYPE and the first two RDATA octets. -/
theorem covered_congr (k : U16) (x x' : Slice U8) (d d' : Usize)
    (hd : d.val + 1 ≤ Usize.max) (hd' : d'.val + 1 ≤ Usize.max)
    (h1 : Dns.octet (wireOf x.val) d.val = Dns.octet (wireOf x'.val) d'.val)
    (h2 : Dns.octet (wireOf x.val) (d.val + 1) = Dns.octet (wireOf x'.val) (d'.val + 1)) :
    responder.store.covered k x d = responder.store.covered k x' d' := by
  unfold responder.store.covered
  split
  · rw [octet_congr x x' d d' h1]
    obtain ⟨e, he, hev⟩ := Library.ok_of_spec (UScalar.add_spec (x := d) (y := 1#usize)
      (by scalar_tac))
    obtain ⟨e', he', hev'⟩ := Library.ok_of_spec (UScalar.add_spec (x := d') (y := 1#usize)
      (by scalar_tac))
    simp only [he, he', bind_ok]
    rw [octet_congr x x' e e' (by rw [show e.val = d.val + 1 by scalar_tac,
      show e'.val = d'.val + 1 by scalar_tac]; exact h2)]
  · rfl

/-- `ttl_ok` accepts: no record of the class, TYPE and owner whose
`covered` is the new one's has another TTL. -/
theorem ttl_ok_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (cls kind : U16) (x : Slice U8)
    (ttl : U32) (data : Slice U8) (n : Dns.Name) (hv : Dns.Name.Valid n) (hx : wireOf x.val = n.flat)
    (h : responder.store.Server.ttl_ok MI s cls x kind ttl data = ok (.Ok ())) :
    ∃ cover, responder.store.covered kind data 0#usize = ok cover ∧
      ∀ j (hj : j < (recordRows MI s).length) y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
        ((recordRows MI s)[j]'hj).class = cls → ((recordRows MI s)[j]'hj).kind = kind →
        Dns.Name.Equiv y.name n →
        (∀ oc, responder.store.Server.octets MI s = ok oc →
          responder.store.covered kind oc ((recordRows MI s)[j]'hj).data = ok cover) →
        ((recordRows MI s)[j]'hj).ttl = ttl := by
  have hy0 : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by
    simpa [wireOf] using hx
  unfold responder.store.Server.ttl_ok at h
  obtain ⟨cover, hcov, h⟩ := bind_eq_ok h
  refine ⟨cover, hcov, ?_⟩
  have hall := scan_miss s.records_len.val
    (responder.store.Server.ttl_ok_loop MI s cls x kind ttl cover) (.Ok ())
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).class = cls ∧ ((recordRows MI s)[j]'hj).kind = kind ∧
      Dns.Name.Equiv y.name n ∧
      (∀ oc, responder.store.Server.octets MI s = ok oc →
        responder.store.covered kind oc ((recordRows MI s)[j]'hj).data = ok cover) ∧
      ((recordRows MI s)[j]'hj).ttl ≠ ttl)
    (by
      intro i hi hfi
      obtain ⟨hil, y, b, hrec, hy, hown, hb⟩ := owned_by_spec MI hlaw hg i hi x 0#usize n [] hv hy0
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      have hf := responder.store.Server.ttl_ok_loop.eq_1 MI s cls x kind ttl cover i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at hf
      rw [hf] at hfi
      obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.ttl_ok_loop MI s cls x kind ttl cover) i
        (records_room hi)
      split at hfi
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
        simp only [hoc, hown, bind_ok] at hfi
        obtain ⟨c, hcv, hfi⟩ := bind_eq_ok hfi
        split at hfi
        · simp at hfi
        · rename_i hc2
          refine ⟨?_, i1, hi1, hnext ▸ hfi⟩
          rintro ⟨h, y', hy', -, -, he, hcv', -⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          have := hcv' oc hoc
          rw [hc.1.2] at hcv
          rw [hcv, ok.injEq] at this
          exact hc2 (by simp [hb.mpr he, this])
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_and, not_not] at hc
        refine ⟨?_, i1, hi1, hnext ▸ hfi⟩
        rintro ⟨h, y', -, h1, h2, -, -, h3⟩
        exact h3 (hc ⟨h1, h2⟩))
    (s.records_len.val + 1) 0#usize (by omega) h
  intro j hj y hy hc hk he hcv
  by_contra hne
  exact hall j (by simp) (lt_records MI hg hj) ⟨hj, y, hy, hc, hk, he, hcv, hne⟩

/-- `delegating`: a zone it names holds an NS record of the zone's class
owned by the zone's origin; none, no other zone holds one. -/
theorem delegating_cases (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (hz : zone.val < s.zones_len.val) (o : Option Usize)
    (h : responder.store.Server.delegating MI s zone = ok o) :
    (∀ w, o = some w → ∃ (hzl : zone.val < (DnsResponderRun.zoneRows MI s).length)
      (j : Nat) (hj : j < (recordRows MI s).length) (y : Dns.RR) (on : Dns.Name),
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = w ∧ w ≠ zone ∧
      ((recordRows MI s)[j]'hj).kind = responder.store.NS ∧
      ((recordRows MI s)[j]'hj).class = ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).class ∧
      NameAt (octetsOf MI s) s.octets_len.val
        ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).origin.val
        ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).origin_len.val on ∧
      Dns.Name.Equiv y.name on) ∧
    (o = none → ∀ (hzl : zone.val < (DnsResponderRun.zoneRows MI s).length)
      (j : Nat) (hj : j < (recordRows MI s).length) (y : Dns.RR) (on : Dns.Name),
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
      ((recordRows MI s)[j]'hj).zone ≠ zone →
      ((recordRows MI s)[j]'hj).kind = responder.store.NS →
      ((recordRows MI s)[j]'hj).class = ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).class →
      NameAt (octetsOf MI s) s.octets_len.val
        ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).origin.val
        ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).origin_len.val on →
      ¬ Dns.Name.Equiv y.name on) := by
  obtain ⟨hzl, hzr⟩ := zone_view MI hlaw hg zone hz
  unfold responder.store.Server.delegating at h
  rw [hzr, bind_ok] at h
  set zr := (DnsResponderRun.zoneRows MI s)[zone.val]'hzl with hzrdef
  obtain ⟨on, hon⟩ := (hg.zoneRowsOk zone.val hzl).origin
  rw [← hzrdef] at hon
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨v, hv, hmiss, hhit⟩ := scan_hit s.records_len.val
    (responder.store.Server.delegating_loop MI s zone zr) none
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone ≠ zone ∧
      ((recordRows MI s)[j]'hj).kind = responder.store.NS ∧
      ((recordRows MI s)[j]'hj).class = zr.class ∧ Dns.Name.Equiv y.name on)
    (fun j v => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      v = some ((recordRows MI s)[j]'hj).zone ∧ ((recordRows MI s)[j]'hj).zone ≠ zone ∧
      ((recordRows MI s)[j]'hj).kind = responder.store.NS ∧
      ((recordRows MI s)[j]'hj).class = zr.class ∧ Dns.Name.Equiv y.name on)
    (by
      intro i hi
      obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
      have hf := responder.store.Server.delegating_loop.eq_1 MI s zone zr i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at hf
      obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.delegating_loop MI s zone zr) i
        (records_room hi)
      split at hf
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
        obtain ⟨b, hb, hbv⟩ := DnsEngineNames.zones_same_name_rfc oc oc _ _ y.name on _ _
          hy.owner.1 hon.1 (drop_of_nameAt oc hov hy.owner) (drop_of_nameAt oc hov hon)
        simp only [hoc, hb, bind_ok] at hf
        cases b
        · try simp only [Bool.false_eq_true, ↓reduceIte] at hf
          refine Or.inr ⟨?_, i1, hi1, hf.trans hnext⟩
          rintro ⟨h, y', hy', -, -, -, he⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hbv.mpr he) (by simp)
        · try simp only [↓reduceIte] at hf
          exact Or.inl ⟨⟨hil, y, hy.rr, hc.1.1, hc.1.2, hc.2, hbv.mp rfl⟩, _, hf, by simp,
            hil, y, hy.rr, rfl, hc.1.1, hc.1.2, hc.2, hbv.mp rfl⟩
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_and] at hc
        refine Or.inr ⟨?_, i1, hi1, hf.trans hnext⟩
        rintro ⟨h, y', -, h1, h2, h3, -⟩
        exact hc ⟨h1, h2⟩ h3)
    (by
      intro i hi
      have hf := responder.store.Server.delegating_loop.eq_1 MI s zone zr i
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp only [this, ↓reduceIte] at hf
      exact hf)
    (s.records_len.val + 1) 0#usize (by omega)
  rw [hv, ok.injEq] at h
  subst h
  refine ⟨fun w hw => ?_, fun hn _hzl2 j hj y on' hy hne hk hc hon' he => ?_⟩
  · obtain ⟨j, -, -, hj, y, hy, hvw, hne, hk, hc, he⟩ := hhit (by rw [hw]; simp)
    rw [hw, Option.some.injEq] at hvw
    exact ⟨hzl, j, hj, y, on, hy, hvw.symm, hvw ▸ hne, hk, hc, hon, he⟩
  · rw [nameAt_unique hon' hon] at he
    exact hmiss.mp hn j (by simp) (lt_records MI hg hj) ⟨hj, y, hy, hne, hk, hc, he⟩

/-- `delegating`: a zone it names holds an NS record of the zone's class
owned by the zone's origin. -/
theorem delegating_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (hz : zone.val < s.zones_len.val) (o : Option Usize)
    (h : responder.store.Server.delegating MI s zone = ok o) :
    ∀ w, o = some w → ∃ (hzl : zone.val < (DnsResponderRun.zoneRows MI s).length)
      (j : Nat) (hj : j < (recordRows MI s).length) (y : Dns.RR) (on : Dns.Name),
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = w ∧ w ≠ zone ∧
      ((recordRows MI s)[j]'hj).kind = responder.store.NS ∧
      ((recordRows MI s)[j]'hj).class = ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).class ∧
      NameAt (octetsOf MI s) s.octets_len.val
        ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).origin.val
        ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).origin_len.val on ∧
      Dns.Name.Equiv y.name on :=
  (delegating_cases MI hlaw hg zone hz o h).1

/-- `best_zone` names a zone in use of the class. -/
theorem best_zone_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x : Slice U8) (a : Usize)
    (cls : U16) :
    ∀ k (best : Option Usize) (bl i : Usize) r, s.zones_len.val - i.val ≤ k →
      (∀ b, best = some b → ∃ hb : b.val < (DnsResponderRun.zoneRows MI s).length,
        ((DnsResponderRun.zoneRows MI s)[b.val]'hb).class = cls) →
      responder.store.Server.best_zone_loop MI s x a cls best bl i = ok r →
      ∀ b, r = some b → ∃ hb : b.val < (DnsResponderRun.zoneRows MI s).length,
        ((DnsResponderRun.zoneRows MI s)[b.val]'hb).class = cls := by
  intro k
  induction k with
  | zero =>
    intro best bl i r hk hbest h
    rw [responder.store.Server.best_zone_loop] at h
    have : ¬ i < s.zones_len := by simp only [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h; exact hbest
  | succ k ih =>
    intro best bl i r hk hbest h
    rw [responder.store.Server.best_zone_loop] at h
    by_cases hlt : i < s.zones_len
    swap
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h; exact hbest
    have hi : i.val < s.zones_len.val := by simpa using hlt
    obtain ⟨hil, hzr⟩ := zone_view MI hlaw hg i hi
    simp only [hlt, ↓reduceIte, hzr, bind_ok] at h
    obtain ⟨⟨b1, l1⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have hi1v := add_val hi1
    refine ih b1 l1 i1 r (by simp at hi1v; omega) ?_ h
    intro b hb
    split at hp
    · rename_i hc
      obtain ⟨o1, -, hp⟩ := bind_eq_ok hp
      obtain ⟨c1, -, hp⟩ := bind_eq_ok hp
      split at hp
      · obtain ⟨l2, -, hp⟩ := bind_eq_ok hp
        obtain ⟨bt, -, hp⟩ := bind_eq_ok hp
        split at hp
        · rw [ok.injEq, Prod.mk.injEq] at hp
          rw [← hp.1, Option.some.injEq] at hb
          subst hb
          exact ⟨hil, by simpa using hc⟩
        · rw [ok.injEq, Prod.mk.injEq] at hp
          exact hbest b (hp.1 ▸ hb)
      · rw [ok.injEq, Prod.mk.injEq] at hp
        exact hbest b (hp.1 ▸ hb)
    · rw [ok.injEq, Prod.mk.injEq] at hp
      exact hbest b (hp.1 ▸ hb)

theorem NS_val : responder.store.NS.val = 2 := by unfold responder.store.NS; rfl
theorem CNAME_val : responder.store.CNAME.val = 5 := by unfold responder.store.CNAME; rfl
theorem SOA_val : responder.store.SOA.val = 6 := by unfold responder.store.SOA; rfl
theorem DNAME_val : responder.store.DNAME.val = 39 := by unfold responder.store.DNAME; rfl
theorem DS_val : responder.store.DS.val = 43 := by unfold responder.store.DS; rfl
theorem NXT_val : responder.store.NXT.val = 30 := by unfold responder.store.NXT; rfl

/-- A row of zone `z` of a TYPE `K` allows, owned by `n`. -/
def AtIn (s : responder.Server M Z R B O S X) (z : Usize) (n : Dns.Name) (K : U16 → Prop) : Prop :=
  ∃ j, ∃ hj : j < (recordRows MI s).length, ∃ y,
    rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
    ((recordRows MI s)[j]'hj).zone = z ∧ K ((recordRows MI s)[j]'hj).kind ∧ Dns.Name.Equiv y.name n

/-- What `rules_ok` accepting says (RFC 1034 3.6.2, RFC 2181 10.1 and 5.3.2,
RFC 6672 2.4). -/
structure RulesOk (s : responder.Server M Z R B O S X) (z : Usize) (n : Dns.Name) (kind : U16) :
    Prop where
  dnameAbove : ∀ j (hj : j < (recordRows MI s).length) y,
    rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
    ((recordRows MI s)[j]'hj).zone = z → ((recordRows MI s)[j]'hj).kind = responder.store.DNAME →
    ¬ (Dns.Name.AtOrBelow n y.name ∧ ¬ Dns.Name.Equiv n y.name)
  dname : kind = responder.store.DNAME → ¬ AtIn MI s z n (· = responder.store.DNAME) ∧
    ∀ j (hj : j < (recordRows MI s).length) y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
      ((recordRows MI s)[j]'hj).zone = z →
      ¬ (Dns.Name.AtOrBelow y.name n ∧ ¬ Dns.Name.Equiv y.name n)
  cname : kind = responder.store.CNAME →
    ¬ AtIn MI s z n (fun k => ¬ Beside k.val ∧ k ≠ responder.store.CNAME) ∧
    ¬ AtIn MI s z n (· = responder.store.CNAME)
  other : kind ≠ responder.store.CNAME → ¬ Beside kind.val →
    ¬ AtIn MI s z n (· = responder.store.CNAME)
  nxt : kind = responder.store.NXT → ¬ AtIn MI s z n (· = responder.store.NXT)

theorem not_atIn_of_first (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize) (x : Slice U8)
    (kk : U16) (n : Dns.Name) (hv : Dns.Name.Valid n) (hx : wireOf x.val = n.flat) :
    ∃ o, responder.store.Server.first_at MI s z x 0#usize (some kk) = ok o ∧
      (o = none → ¬ AtIn MI s z n (· = kk)) := by
  have hy0 : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by
    simpa [wireOf] using hx
  obtain ⟨o, ho, hiff⟩ := first_at_spec MI hlaw hg z x 0#usize (some kk) n [] hv hy0
  refine ⟨o, ho, fun hn => ?_⟩
  rintro ⟨j, hj, y, hy, hz, hk, he⟩
  exact (hiff.mp hn) j hj y hy hz (fun k' hk' => by cases hk'; exact hk) he

theorem rules_ok_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize) (x : Slice U8)
    (kind : U16) (n : Dns.Name) (hv : Dns.Name.Valid n) (hx : wireOf x.val = n.flat)
    (h : responder.store.Server.rules_ok MI s z x kind = ok (.Ok ())) : RulesOk MI s z n kind := by
  have hy0 : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by
    simpa [wireOf] using hx
  obtain ⟨o1, ho1, hn1⟩ := dname_above_spec MI hlaw hg z x 0#usize n [] hv hy0
  obtain ⟨od, hod, hnd⟩ := not_atIn_of_first MI hlaw hg z x responder.store.DNAME n hv hx
  obtain ⟨oc, hoc, hnc⟩ := not_atIn_of_first MI hlaw hg z x responder.store.CNAME n hv hx
  obtain ⟨ox, hox, hnx⟩ := not_atIn_of_first MI hlaw hg z x responder.store.NXT n hv hx
  obtain ⟨b2, hb2, hnb2⟩ := below_owner_spec MI hlaw hg z x n hv hx
  obtain ⟨b3, hb3, hnb3⟩ := other_than_cname_spec MI hlaw hg z x n hv hx
  unfold responder.store.Server.rules_ok at h
  simp only [ho1, hod, hoc, hox, hb2, hb3, bind_ok, beside_cname_eq] at h
  have hother : b3 = false → ¬ AtIn MI s z n (fun k => ¬ Beside k.val ∧ k ≠ responder.store.CNAME) := by
    rintro hb ⟨j, hj, y, hy, hz, ⟨hk1, hk2⟩, he⟩
    exact hnb3 hb j hj y hy hz hk1 hk2 he
  cases o1
  swap
  · simp at h
  try simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
  refine ⟨hn1 rfl, ?_, ?_, ?_, ?_⟩
  · intro hk
    simp only [hk, ↓reduceIte] at h
    cases od
    swap
    · simp at h
    cases b2
    swap
    · simp at h
    exact ⟨hnd rfl, hnb2 rfl⟩
  · intro hk
    have hkd : kind ≠ responder.store.DNAME := by
      intro he; rw [he] at hk; have := congrArg UScalar.val hk; rw [DNAME_val, CNAME_val] at this; omega
    simp only [hkd, hk, ↓reduceIte] at h
    cases b3
    swap
    · simp at h
    cases oc
    swap
    · simp at h
    exact ⟨hother rfl, hnc rfl⟩
  · intro hk hb
    by_cases hkd : kind = responder.store.DNAME
    · simp only [hkd, ↓reduceIte] at h
      cases od
      swap
      · simp at h
      cases b2
      swap
      · simp at h
      rw [← hkd] at h
      simp only [hk, ↓reduceIte, hb, decide_false, Bool.false_eq_true] at h
      cases oc
      swap
      · simp at h
      exact hnc rfl
    · simp only [hkd, hk, ↓reduceIte, hb, decide_false, Bool.false_eq_true] at h
      cases oc
      swap
      · simp at h
      exact hnc rfl
  · intro hk
    have hkd : kind ≠ responder.store.DNAME := by
      intro he; rw [he] at hk; have := congrArg UScalar.val hk; rw [DNAME_val, NXT_val] at this; omega
    have hkc : kind ≠ responder.store.CNAME := by
      intro he; rw [he] at hk; have := congrArg UScalar.val hk; rw [CNAME_val, NXT_val] at this; omega
    have hb : Beside kind.val := by rw [hk, NXT_val]; unfold Beside; omega
    simp only [hkd, hkc, ↓reduceIte, hb, decide_true, hk] at h
    cases ox
    swap
    · simp at h
    exact hnx rfl

theorem storable_true (k : U16) (h : responder.store.storable k = ok true) :
    ZoneType k.val ∧ k.val ≠ 6 := by
  unfold responder.store.storable responder.store.SOA at h
  split at h
  · simp at h
  · rename_i hc
    simp only [ok.injEq, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UScalar.eq_equiv] at hc
    unfold ZoneType
    scalar_tac

/-- What `record_ok` accepting says of the record. -/
structure RecordOkFacts (s : responder.Server M Z R B O S X) (zone : Usize)
    (owner : Slice U8) (kind : U16) (ttl : U32) (data : Slice U8) (n : Dns.Name) : Prop where
  valid : Dns.Name.Valid n
  flat : wireOf owner.val = n.flat
  kindOk : ZoneType kind.val ∧ kind.val ≠ 6
  ttlOk : ttl.val < 2 ^ 31
  inZone : ∀ (hz : zone.val < (DnsResponderRun.zoneRows MI s).length) on,
    NameAt (octetsOf MI s) s.octets_len.val
      ((DnsResponderRun.zoneRows MI s)[zone.val]'hz).origin.val
      ((DnsResponderRun.zoneRows MI s)[zone.val]'hz).origin_len.val on →
    Dns.Name.AtOrBelow n on
  notBlocked : ∀ br ∈ blockedRows MI s, ∀ m,
    NameAt (octetsOf MI s) s.octets_len.val br.name.val br.len.val m → ¬ Dns.Name.AtOrBelow n m
  rules : RulesOk MI s zone n kind
  ttls : ∀ (hz : zone.val < (DnsResponderRun.zoneRows MI s).length),
    ∃ cover, responder.store.covered kind data 0#usize = ok cover ∧
      ∀ j (hj : j < (recordRows MI s).length) y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
        ((recordRows MI s)[j]'hj).class = ((DnsResponderRun.zoneRows MI s)[zone.val]'hz).class →
        ((recordRows MI s)[j]'hj).kind = kind → Dns.Name.Equiv y.name n →
        (∀ oc, responder.store.Server.octets MI s = ok oc →
          responder.store.covered kind oc ((recordRows MI s)[j]'hj).data = ok cover) →
        ((recordRows MI s)[j]'hj).ttl = ttl

theorem record_ok_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (hz : zone.val < s.zones_len.val) (owner : Slice U8) (kind : U16) (ttl : U32) (data : Slice U8)
    (h : responder.store.Server.record_ok MI s zone owner kind ttl data = ok (.Ok ())) :
    ∃ n, RecordOkFacts MI s zone owner kind ttl data n := by
  unfold responder.store.Server.record_ok at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b
  · simp at h
  obtain ⟨n, hv, hx⟩ := names_valid_true owner hb
  have hy0 : (owner.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      n.flat ++ [] := by simpa [wireOf] using hx
  simp only [↓reduceIte] at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  cases b1
  · simp at h
  have hst := storable_true kind hb1
  split at h
  · simp at h
  rename_i hc
  have httl : ttl.val < 2 ^ 31 := by
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq, ge_iff_le, UScalar.le_equiv,
      not_le] at hc
    scalar_tac
  obtain ⟨hzl, hzr⟩ := zone_view MI hlaw hg zone hz
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨on, hon⟩ := (hg.zoneRowsOk zone.val hzl).origin
  obtain ⟨bb, hbb, hbbv⟩ := DnsEngineNames.zones_below_rfc owner oc 0#usize _ n on _ _ hv hon.1 hy0
    (drop_of_nameAt oc hov hon)
  simp only [hzr, hoc, hbb, bind_ok] at h
  cases bb
  · simp at h
  simp only [↓reduceIte] at h
  obtain ⟨bl, hbl, hblv⟩ := is_blocked_spec MI hlaw hg owner n hv hx
  simp only [hbl, bind_ok] at h
  cases bl
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    have hrules := rules_ok_spec MI hlaw hg zone owner kind n hv hx (by cases u; exact hr)
    refine ⟨n, hv, hx, hst, httl, ?_, hblv rfl, hrules, ?_⟩
    · intro hz' on' hon'
      rw [← nameAt_unique hon hon']
      exact hbbv.mp rfl
    · intro hz'
      exact ttl_ok_spec MI hlaw hg _ kind owner ttl data n hv hx h

theorem zone_of_row {config : responder.Config} {s : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s) {j : Nat} (hj : j < (recordRows MI s).length) :
    ∃ hz : ((recordRows MI s)[j]'hj).zone.val < (DnsResponderRun.zoneRows MI s).length,
      ((DnsResponderRun.zoneRows MI s)[((recordRows MI s)[j]'hj).zone.val]'hz).class =
        ((recordRows MI s)[j]'hj).class := by
  obtain ⟨y, hy⟩ := hg.rows _ (List.getElem_mem hj)
  have hzo := hy.zone
  cases hq : (DnsResponderRun.zoneRows MI s)[((recordRows MI s)[j]'hj).zone.val]? with
  | none => rw [hq] at hzo; cases hzo
  | some zr =>
    rw [hq, Option.map_some, Option.some.injEq] at hzo
    obtain ⟨hz, he⟩ := List.getElem?_eq_some_iff.mp hq
    exact ⟨hz, by rw [he]; exact hzo⟩

/-- `cut_partner` naming a second zone: the record is NS, the other zone is in
use, of the zone's class, and either has its origin at the owner or already
holds NS records owned by it. -/
theorem cut_partner_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (hz : zone.val < s.zones_len.val) (owner : Slice U8) (kind : U16) (n : Dns.Name)
    (hv : Dns.Name.Valid n) (hx : wireOf owner.val = n.flat) (other : Usize)
    (h : responder.store.Server.cut_partner MI s zone owner kind = ok (.Ok (some other))) :
    kind = responder.store.NS ∧ other ≠ zone ∧
    ∃ (hzl : zone.val < (DnsResponderRun.zoneRows MI s).length)
      (hol : other.val < (DnsResponderRun.zoneRows MI s).length),
      ((DnsResponderRun.zoneRows MI s)[other.val]'hol).class =
        ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).class ∧
      ((∃ on, NameAt (octetsOf MI s) s.octets_len.val
          ((DnsResponderRun.zoneRows MI s)[other.val]'hol).origin.val
          ((DnsResponderRun.zoneRows MI s)[other.val]'hol).origin_len.val on ∧
          Dns.Name.Equiv on n) ∨
        AtIn MI s other n (· = responder.store.NS)) := by
  have hy0 : (owner.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      n.flat ++ [] := by simpa [wireOf] using hx
  obtain ⟨hzl, hzr⟩ := zone_view MI hlaw hg zone hz
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  unfold responder.store.Server.cut_partner at h
  simp only [hzr, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hbz := best_zone_spec MI hlaw hg owner 0#usize _ (s.zones_len.val + 1) none 0#usize 0#usize o
    (by omega) (by simp) ho
  cases o with
  | none => simp at h
  | some best =>
    obtain ⟨hbl, hbc⟩ := hbz best rfl
    simp only [hoc, bind_ok] at h
    split at h
    · rename_i hne
      simp only [bne_iff_ne, ne_eq] at hne
      have hbv : best.val < s.zones_len.val := by rw [← zoneRows_length MI hg]; exact hbl
      obtain ⟨hbl', hbr⟩ := zone_view MI hlaw hg best hbv
      obtain ⟨on, hon⟩ := (hg.zoneRowsOk best.val hbl).origin
      obtain ⟨b, hb, hbiff⟩ := DnsEngineNames.zones_same_name_rfc oc owner _ 0#usize on n _ _
        hon.1 hv (drop_of_nameAt oc hov hon) hy0
      simp only [hbr, hb, bind_ok] at h
      cases b
      · simp at h
      simp only [↓reduceIte] at h
      obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
      cases o2 with
      | none => simp at h
      | some outer =>
        simp only at h
        split at h
        · unfold responder.store.delegation_data at h
          split at h
          · rename_i hk
            simp only [ok.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at h
            subst h
            exact ⟨hk, hne, hzl, hbl, hbc, Or.inl ⟨on, hon, hbiff.mp rfl⟩⟩
          · split at h <;> simp at h
        · simp at h
    · rename_i heq
      simp only [bne_iff_ne, ne_eq, not_not] at heq
      obtain ⟨on, hon⟩ := (hg.zoneRowsOk zone.val hzl).origin
      obtain ⟨b, hb, hbiff⟩ := DnsEngineNames.zones_same_name_rfc oc owner _ 0#usize on n _ _
        hon.1 hv (drop_of_nameAt oc hov hon) hy0
      simp only [hb, bind_ok] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
        simp only [ok.injEq, core.result.Result.Ok.injEq] at h
        subst h
        obtain ⟨hzl2, j, hj, y, on', hy, hjz, hne, hk, hc2, hon', he⟩ :=
          delegating_spec MI hlaw hg zone hz _ ho2 other rfl
        obtain ⟨hzo, hzoc⟩ := zone_of_row MI hg hj
        rw [hjz] at hzo
        refine ⟨hc.1, hne, hzl, hzo, ?_, Or.inr ⟨j, hj, y, hy, hjz, hk, ?_⟩⟩
        · have := hzoc; simp only [hjz] at this; rw [this, hc2]
        · rw [nameAt_unique hon' hon] at he
          exact eqv_trans he (hbiff.mp hc.2)
      · simp at h


/-- `ds_below`: false exactly when no DS row of zone `z` is strictly below the
name. -/
theorem ds_below_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize)
    (x : Slice U8) (n : Dns.Name) (hv : Dns.Name.Valid n) (hx : wireOf x.val = n.flat) :
    ∃ b, responder.store.Server.ds_below MI s z x = ok b ∧
      (b = false → ∀ j (hj : j < (recordRows MI s).length) y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
        ((recordRows MI s)[j]'hj).zone = z → ((recordRows MI s)[j]'hj).kind = responder.store.DS →
        ¬ (Dns.Name.AtOrBelow y.name n ∧ ¬ Dns.Name.Equiv y.name n)) := by
  have hy0 : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by
    simpa [wireOf] using hx
  obtain ⟨o, ho, hiff, -⟩ := scan_hit s.records_len.val
    (responder.store.Server.ds_below_loop MI s z x) false
    (fun j => ∃ hj : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
      ((recordRows MI s)[j]'hj).zone = z ∧ ((recordRows MI s)[j]'hj).kind = responder.store.DS ∧
      Dns.Name.AtOrBelow y.name n ∧ ¬ Dns.Name.Equiv y.name n) (fun _ _ => True)
    (by
      intro i hi
      obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      have hf := responder.store.Server.ds_below_loop.eq_1 MI s z x i
      have hlt : i < s.records_len := by simpa using hi
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at hf
      obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.ds_below_loop MI s z x) i
        (records_room hi)
      split at hf
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨b, hb, hbv⟩ := DnsResponderNames.strictly_below_rfc oc x _ 0#usize y.name n _ _
          hy.owner.1 hv (drop_of_nameAt oc hov hy.owner) hy0
        simp only [hoc, hb, bind_ok] at hf
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hf
          right
          refine ⟨?_, i1, hi1, hf.trans hnext⟩
          rintro ⟨h, y', hy', -, -, he⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hbv.mpr he) (by simp)
        · simp only [↓reduceIte] at hf
          left
          exact ⟨⟨hil, y, hy.rr, hc.1, hc.2, hbv.mp rfl⟩, true, hf, by simp, trivial⟩
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
        right
        refine ⟨?_, i1, hi1, hf.trans hnext⟩
        rintro ⟨h, y', -, hz, hk, -⟩
        exact hc hz hk)
    (by
      intro i hi
      have hf := responder.store.Server.ds_below_loop.eq_1 MI s z x i
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp only [this, ↓reduceIte] at hf
      exact hf)
    (s.records_len.val + 1) 0#usize (by omega)
  refine ⟨o, ho, fun hn j hj y hy hz hk he => ?_⟩
  exact (hiff.mp hn) j (by simp) (lt_records MI hg hj) ⟨hj, y, hy, hz, hk, he⟩

/-- A row of zone `z` that `cut_of` may stop at for the name `n`: an NS row
owned strictly below the origin `on`, with `n` at or below its owner. -/
def CutCand (s : responder.Server M Z R B O S X) (z : Usize) (on n : Dns.Name) (j : Nat) : Prop :=
  ∃ hj : j < (recordRows MI s).length, ∃ y, rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
    ((recordRows MI s)[j]'hj).zone = z ∧ ((recordRows MI s)[j]'hj).kind = responder.store.NS ∧
    Dns.Name.AtOrBelow y.name on ∧ ¬ Dns.Name.Equiv y.name on ∧ Dns.Name.AtOrBelow n y.name

/-- Row `j`'s owner has `l` labels. -/
def RowLabels (s : responder.Server M Z R B O S X) (j l : Nat) : Prop :=
  ∀ (hj : j < (recordRows MI s).length) y, rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
    y.name.length = l

/-- `cut_of_loop`: what it returns is a candidate row with the fewest labels
of every candidate row. -/
theorem cut_of_loop_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (z : Usize)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (origin origin_len : Usize) (on : Dns.Name)
    (hon : NameAt (octetsOf MI s) s.octets_len.val origin.val origin_len.val on) :
    ∀ k (best : Option Usize) (bl i : Usize) r, s.records_len.val - i.val ≤ k →
      (∀ b, best = some b → CutCand MI s z on n b.val ∧ RowLabels MI s b.val bl.val ∧
        ∀ j, j < i.val → CutCand MI s z on n j → ∀ l, RowLabels MI s j l → bl.val ≤ l) →
      (best = none → ∀ j, j < i.val → ¬ CutCand MI s z on n j) →
      responder.store.Server.cut_of_loop MI s z x a origin best bl i = ok r →
      ∀ b, r = some b → CutCand MI s z on n b.val ∧ ∃ lb, RowLabels MI s b.val lb ∧
        ∀ j, CutCand MI s z on n j → ∀ l, RowLabels MI s j l → lb ≤ l := by
  have hlen := recordRows_length MI hg
  have hfin : ∀ (best : Option Usize) (bl i : Usize), s.records_len.val ≤ i.val →
      (∀ b, best = some b → CutCand MI s z on n b.val ∧ RowLabels MI s b.val bl.val ∧
        ∀ j, j < i.val → CutCand MI s z on n j → ∀ l, RowLabels MI s j l → bl.val ≤ l) →
      ∀ b, best = some b → CutCand MI s z on n b.val ∧ ∃ lb, RowLabels MI s b.val lb ∧
        ∀ j, CutCand MI s z on n j → ∀ l, RowLabels MI s j l → lb ≤ l := by
    intro best bl i hi hb b hbe
    obtain ⟨h1, h2, h3⟩ := hb b hbe
    refine ⟨h1, bl.val, h2, fun j hj l hl => h3 j ?_ hj l hl⟩
    obtain ⟨hj', -⟩ := hj
    omega
  intro k
  induction k with
  | zero =>
    intro best bl i r hk hsome hnone h
    rw [responder.store.Server.cut_of_loop] at h
    have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    exact hfin best bl i (by omega) hsome
  | succ k ih =>
    intro best bl i r hk hsome hnone h
    rw [responder.store.Server.cut_of_loop] at h
    by_cases hlt : i < s.records_len
    swap
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      exact hfin best bl i (by simpa using hlt) hsome
    have hi : i.val < s.records_len.val := by simpa using hlt
    obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
    obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
    simp only [hlt, ↓reduceIte, hrec, bind_ok] at h
    obtain ⟨⟨b1, l1⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, hrec⟩ := bind_eq_ok h
    have hi1v := add_val hi1
    have hi1' : i1.val = i.val + 1 := by simpa using hi1v
    have hlab : RowLabels MI s i.val y.name.length := by
      intro hj y' hy'
      have e : ((recordRows MI s)[i.val]'hj) = ((recordRows MI s)[i.val]'hil) := rfl
      rw [e, hy.rr, Option.some.injEq] at hy'; rw [hy']
    have hlab_eq : ∀ l, RowLabels MI s i.val l → l = y.name.length := fun l hl => (hl hil y hy.rr).symm
    -- the row is not a candidate: the state goes on
    have hskip : ¬ CutCand MI s z on n i.val → best = b1 → bl = l1 →
        ∀ b, r = some b → CutCand MI s z on n b.val ∧ ∃ lb, RowLabels MI s b.val lb ∧
          ∀ j, CutCand MI s z on n j → ∀ l, RowLabels MI s j l → lb ≤ l := by
      intro hnc e1 e2
      refine ih b1 l1 i1 r (by omega) ?_ ?_ hrec
      · intro b hb
        rw [← e1] at hb
        obtain ⟨h1, h2, h3⟩ := hsome b hb
        refine ⟨h1, e2 ▸ h2, fun j hj hc l hl => ?_⟩
        by_cases hji : j = i.val
        · subst hji; exact absurd hc hnc
        · exact e2 ▸ h3 j (by omega) hc l hl
      · intro hb j hj hc
        rw [← e1] at hb
        by_cases hji : j = i.val
        · subst hji; exact hnc hc
        · exact hnone hb j (by omega) hc
    split at hp
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨o1, ho1, hp⟩ := bind_eq_ok hp
      rw [hoc, ok.injEq] at ho1
      subst ho1
      obtain ⟨c1, hc1, hp⟩ := bind_eq_ok hp
      obtain ⟨c2, hc2, hp⟩ := bind_eq_ok hp
      obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.strictly_below_rfc oc oc _ origin y.name on _ _
        hy.owner.1 hon.1 (drop_of_nameAt oc hov hy.owner) (drop_of_nameAt oc hov hon)
      obtain ⟨bb, hbb, hbbv⟩ := DnsEngineNames.zones_below_rfc x oc a _ n y.name rest _ hv hy.owner.1 hx
        (drop_of_nameAt oc hov hy.owner)
      rw [hsb, ok.injEq] at hc1; subst hc1
      rw [hbb, ok.injEq] at hc2; subst hc2
      split at hp
      · rename_i hc3
        simp only [Bool.and_eq_true] at hc3
        have hcand : CutCand MI s z on n i.val :=
          ⟨hil, y, hy.rr, hc.1, hc.2, (hsbv.mp hc3.1).1, (hsbv.mp hc3.1).2, hbbv.mp hc3.2⟩
        obtain ⟨lab, hlb, hlbv⟩ := DnsEngineNames.zones_labels_rfc oc _ y.name _ hy.owner.1
          (drop_of_nameAt oc hov hy.owner)
        obtain ⟨l2, hl2, hp⟩ := bind_eq_ok hp
        rw [hlb, ok.injEq] at hl2; subst hl2
        -- taking the row as the new best
        have htake : (∀ j, j < i.val → CutCand MI s z on n j → ∀ l, RowLabels MI s j l → lab.val ≤ l) →
            b1 = some i → l1 = lab → ∀ b, r = some b → CutCand MI s z on n b.val ∧ ∃ lb,
              RowLabels MI s b.val lb ∧ ∀ j, CutCand MI s z on n j → ∀ l, RowLabels MI s j l → lb ≤ l := by
          intro hle e1 e2
          refine ih b1 l1 i1 r (by omega) ?_ (fun hb => by rw [e1] at hb; cases hb) hrec
          intro b hb
          rw [e1, Option.some.injEq] at hb; subst hb
          refine ⟨hcand, by rw [e2, hlbv]; exact hlab, fun j hj hcj l hl => ?_⟩
          rw [e2]
          by_cases hji : j = i.val
          · subst hji; rw [hlab_eq l hl, hlbv]
          · exact hle j (by omega) hcj l hl
        cases best with
        | none =>
          simp only [bind_ok, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hp
          exact htake (fun j hj hcj => absurd hcj (hnone rfl j hj)) hp.1.symm hp.2.symm
        | some b0 =>
          simp only [bind_ok] at hp
          by_cases hbt : lab < bl
          · simp only [hbt, decide_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hp
            have hlt2 : lab.val < bl.val := by simpa using hbt
            refine htake (fun j hj hcj l hl => ?_) hp.1.symm hp.2.symm
            have := (hsome b0 rfl).2.2 j hj hcj l hl
            omega
          · simp only [hbt, decide_false, Bool.false_eq_true, ↓reduceIte, ok.injEq,
              Prod.mk.injEq] at hp
            have hge : bl.val ≤ lab.val := by
              simp only [UScalar.lt_equiv, not_lt] at hbt; exact hbt
            refine ih b1 l1 i1 r (by omega) ?_ (fun hb => by rw [← hp.1] at hb; cases hb) hrec
            intro b hb
            rw [← hp.1] at hb
            obtain ⟨h1, h2, h3⟩ := hsome b hb
            refine ⟨h1, hp.2 ▸ h2, fun j hj hcj l hl => ?_⟩
            rw [← hp.2]
            by_cases hji : j = i.val
            · subst hji; rw [hlab_eq l hl, ← hlbv]; exact hge
            · exact h3 j (by omega) hcj l hl
      · rename_i hc3
        rw [ok.injEq, Prod.mk.injEq] at hp
        refine hskip ?_ hp.1 hp.2
        rintro ⟨hj, y', hy', -, -, hb1, hb2, hb3⟩
        rw [hy.rr, Option.some.injEq] at hy'; subst hy'
        exact hc3 (by simp [hsbv.mpr ⟨hb1, hb2⟩, hbbv.mpr hb3])
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
      rw [ok.injEq, Prod.mk.injEq] at hp
      refine hskip ?_ hp.1 hp.2
      rintro ⟨hj, y', -, hz, hk, -⟩
      exact hc hz hk

end Rows

/-! ## `block` -/

section Block

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

theorem take_set_succ {α : Type} (l : List α) (i : Nat) (a : α) (h : i < l.length) :
    (l.set i a).take (i + 1) = l.take i ++ [a] := by
  rw [List.take_add_one, List.getElem?_set_self h]
  simp [List.take_set_of_le (Nat.le_refl i)]

/-- The octets after `append` of a name: kept below the old mark, the name
there. -/
theorem frame_of_append {o o' : Dns.Bytes} {mark : Nat} {x : Dns.Bytes}
    (h : o' = o.take mark ++ x ++ o.drop (mark + x.length)) (hm : mark + x.length ≤ o.length) :
    Frame o o' mark ∧ o'.length = o.length ∧ Dns.slice o' mark x.length = x := by
  have hl : o'.length = o.length := by
    rw [h]; simp only [List.length_append, List.length_take, List.length_drop]; omega
  refine ⟨⟨by omega, by omega, ?_⟩, hl, ?_⟩
  · rw [h, List.append_assoc, List.take_append_of_le_length (by simp; omega),
      List.take_take, Nat.min_self]
  · rw [h, Dns.slice, List.append_assoc, List.drop_append_of_le_length (by simp; omega)]
    have hm' : (o.take mark).length = mark := by simp; omega
    rw [List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_append_of_le_length (le_refl _),
      List.take_of_length_le (le_refl _)]

/-- `block` keeps the invariant: refused, nothing read changes; accepted,
the name is valid, no record is at or below it, and it is written past the
mark. -/
theorem block_goodW (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (nm : Slice U8) (res : core.result.Result Unit responder.Refusal)
    (h : responder.store.Server.block MI s nm = ok (res, s')) :
    StoreGoodW MI w config s' ∧ DnsResponderRun.zoneRows MI s' = DnsResponderRun.zoneRows MI s ∧
      recordRows MI s' = recordRows MI s ∧ Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val := by
  have hsame : StoreGoodW MI w config s ∧ DnsResponderRun.zoneRows MI s = DnsResponderRun.zoneRows MI s ∧
      recordRows MI s = recordRows MI s ∧ Frame (octetsOf MI s) (octetsOf MI s) s.octets_len.val :=
    ⟨hg, rfl, rfl, hg.sizes.octets, hg.sizes.octets, rfl⟩
  unfold responder.store.Server.block at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hsame
  obtain ⟨n, hv, hx⟩ := names_valid_true nm hb
  simp only [↓reduceIte] at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  obtain ⟨b1', hb1', hiff⟩ := any_data_below_spec MI hlaw hg nm n hv hx
  rw [hb1', ok.injEq] at hb1
  subst hb1
  cases b1'
  swap
  · simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hsame
  have hno : ¬ ∃ y ∈ (dataOf MI s).held, Dns.Name.AtOrBelow y.name n := fun hh =>
    absurd (hiff.mpr hh) (by simp)
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
  by_cases hfull : s.blocked_len ≥ Slice.len sl
  · simp only [hfull, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact hsame
  simp only [hfull, ↓reduceIte] at h
  obtain ⟨⟨r, s1⟩, happ, h⟩ := bind_eq_ok h
  obtain ⟨t, mk, rfl, hlen1, hr⟩ := append_spec MI hlaw.2.2.2.1 s s1 nm r happ
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  have hmark := hg.sizes.octets
  cases r with
  | Err e =>
    obtain ⟨-, rfl, hoq⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨r1, -, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact ⟨good_of_octets MI hg t s.octets_len
      ⟨hmark, by rw [hoq]; exact hmark, by rw [hoq]⟩ (le_refl _) hlen1 hmark, rfl, rfl,
      ⟨hmark, by rw [hoq]; exact hmark, by rw [hoq]⟩⟩
  | Ok at_ =>
    obtain ⟨rfl, hmv, hoq⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    have hroom : s.octets_len.val + nm.length ≤ (octetsOf MI s).length := by
      have := hlen1; rw [hoq] at this
      simp only [List.length_append, List.length_take, List.length_drop, wireOf, List.length_map] at this
      simp only [Slice.length]; omega
    have hoq' : octetsOf MI { s with octets_len := mk, arenas := { s.arenas with octets := t } } =
        (octetsOf MI s).take s.octets_len.val ++ wireOf nm.val ++
          (octetsOf MI s).drop (s.octets_len.val + (wireOf nm.val).length) := by
      rw [hoq]; simp [wireOf, Slice.length]
    obtain ⟨hfr, hlen2, hslice⟩ := frame_of_append hoq'
      (by simp [wireOf]; exact hroom)
    simp only [wireOf, List.length_map] at hslice
    have hg1 := good_of_octets MI hg t mk hfr (by omega) hlen1 (by omega)
    obtain ⟨⟨sb, back⟩, hmb, h⟩ := bind_eq_ok h
    obtain ⟨hsb, hback⟩ := mut_ok hlaw.2.2.1 hmb
    rw [hsl, ok.injEq] at hsb
    subst hsb
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    have hbl : s.blocked_len.val < sl.length := by
      simp only [ge_iff_le, UScalar.le_equiv, Slice.len_val, not_le] at hfull; exact hfull
    obtain ⟨s2', hs2', hs2v⟩ := Library.ok_of_spec (Slice.update_spec sl s.blocked_len
      ({ «name» := s.octets_len, len := Slice.len nm } : responder.BlockedRow) hbl)
    rw [hs2', ok.injEq] at hs2
    subst hs2
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    have hi2v := add_val hi2
    have hl2 : s2'.length = sl.length := by rw [hs2v]; simp [Slice.length]
    have hlist : listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst (back s2') = s2'.val :=
      listOf_ok _ _ _ (hback s2' hl2)
    have hlist0 : listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst s.arenas.blocked =
        sl.val := listOf_ok _ _ _ hsl
    refine ⟨?_, rfl, rfl, hfr⟩
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hrows, hzrows, hzones, httl, horig, hblk, hapex⟩ := hg1
    refine ⟨⟨h1, h2, h3, h4, ?_, h6, h7⟩, hrows, hzrows, hzones, httl, horig, ?_, hapex⟩
    · show i2.val ≤ (listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst (back s2')).length
      rw [hlist]; have e1 := hl2; have e2 := hbl; simp only [Slice.length] at e1 e2
      simp at hi2v; omega
    · intro row hrow
      have hrows' : blockedRows MI { s with octets_len := mk, blocked_len := i2, arenas := { s.arenas with octets := t, blocked := back s2' } } =
          blockedRows MI s ++ [{ «name» := s.octets_len, len := Slice.len nm }] := by
        simp only [blockedRows]; rw [hlist, hlist0, hs2v, Slice.set_val_eq]
        rw [show i2.val = s.blocked_len.val + 1 by simp at hi2v; omega]
        exact take_set_succ _ _ _ hbl
      change row ∈ blockedRows MI { s with octets_len := mk, blocked_len := i2, arenas := { s.arenas with octets := t, blocked := back s2' } } at hrow
      rw [hrows', List.mem_append, List.mem_singleton] at hrow
      rcases hrow with hrow | rfl
      · exact hblk row hrow
      · refine ⟨n, ⟨hv, ?_, ?_, ?_⟩, ?_⟩
        · have := congrArg List.length hx; simp [wireOf] at this; simpa using this
        · simp only [Slice.len_val]; omega
        · show Dns.slice (octetsOf MI { s with octets_len := mk, arenas := { s.arenas with octets := t } }) s.octets_len.val (Slice.len nm).val = n.flat
          rw [← hx]; simpa [wireOf] using hslice
        · obtain ⟨-, -, -, hd⟩ := dataOf_frame MI (s := s)
            (s' := { s with octets_len := mk, arenas := { s.arenas with octets := t } }) hg rfl rfl hfr
          intro y hy hab
          exact hno ⟨y, by rw [← hd]; exact hy, hab⟩


end Block

/-! ## One more record row -/

section Push

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

theorem rrOf_fields {o : Dns.Bytes} {r : responder.RecordRow} {x : Dns.RR} (h : rrOf o r = some x) :
    x.type = fin16 r.kind ∧ x.rclass = fin16 r.class ∧ x.ttlRaw = fin32 r.ttl := by
  unfold rrOf at h
  split at h
  · rename_i n d t hn hd
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  · cases h

theorem mem_zoneRRs (s : responder.Server M Z R B O S X) (z : Nat) (x : Dns.RR) :
    x ∈ zoneRRs MI s z ↔ ∃ j, ∃ hj : j < (recordRows MI s).length,
      ((recordRows MI s)[j]'hj).zone.val = z ∧ rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some x := by
  simp only [zoneRRs, List.mem_filterMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨r, ⟨hr, hz⟩, hx⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    exact ⟨j, hj, hz, hx⟩
  · rintro ⟨j, hj, hz, hx⟩
    exact ⟨_, ⟨List.getElem_mem hj, hz⟩, hx⟩

theorem fin16_inj {a b : U16} (h : fin16 a = fin16 b) : a = b := by
  unfold fin16 at h
  simp only [Fin.mk.injEq] at h
  apply UScalar.eq_of_val_eq
  simpa using h

theorem push_row_spec (hlaw : DnsResponderArena.MemoryLawful MI) (s s' : responder.Server M Z R B O S X)
    (row : responder.RecordRow)
    (hroom : s.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (h : responder.store.Server.push_row MI s row = ok s') :
    ∃ t i1, s' = { s with records_len := i1, arenas := { s.arenas with records := t } } ∧
      i1.val = s.records_len.val + 1 ∧
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst t).length =
        (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length ∧
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst t).take i1.val =
        recordRows MI s ++ [row] := by
  unfold responder.store.Server.push_row at h
  obtain ⟨⟨rows, back⟩, hm, h⟩ := bind_eq_ok h
  obtain ⟨hr, hb⟩ := mut_ok hlaw.2.1 hm
  have hl := listOf_ok _ _ _ hr
  rw [hl] at hroom
  have hlt : s.records_len < Slice.len rows := by simpa using hroom
  change (if s.records_len < Slice.len rows then do
      let rows1 ← Slice.update rows s.records_len row
      let i1 ← s.records_len + 1#usize
      ok { s with records_len := i1, arenas := { s.arenas with records := back rows1 } }
    else ok { s with arenas := { s.arenas with records := back rows } }) = ok s' at h
  rw [ite_t hlt] at h
  have hrl : s.records_len.val < rows.length := by simpa using hroom
  obtain ⟨r1, hr1, hr1v⟩ := Library.ok_of_spec (Slice.update_spec rows s.records_len row hrl)
  rw [hr1, bind_ok] at h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  rw [ok.injEq] at h
  subst h
  have hl1 : r1.length = rows.length := by rw [hr1v]; simp [Slice.length]
  have hl2 := listOf_ok _ _ _ (hb r1 hl1)
  refine ⟨back r1, i1, rfl, by have := add_val hi1; simpa using this, ?_, ?_⟩
  · rw [hl2, hl]; simpa [Slice.length] using hl1
  · rw [hl2, hr1v, Slice.set_val_eq, show i1.val = s.records_len.val + 1 by
      have := add_val hi1; simpa using this]
    rw [take_set_succ _ _ _ hrl]
    simp only [recordRows, hl]

theorem sameRRSet_symm {a b : Dns.RR} (h : Dns.SameRRSet a b) : Dns.SameRRSet b a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨eqv_symm h1, h2.symm, h3.symm, h4.symm, fun ht => (h5 (h3 ▸ ht)).symm⟩

/-- One more row the code accepted, written at the count, keeps the invariant. -/
theorem good_pushed {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (row : responder.RecordRow) (x : Dns.RR)
    (hrow : RowOk (octetsOf MI s) s.octets_len.val (DnsResponderRun.zoneRows MI s) row x)
    (hroom : s.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (hnew : NewRR (zoneRRs MI s row.zone.val) x)
    (hb : ∀ (hz : row.zone.val < (DnsResponderRun.zoneRows MI s).length),
      Dns.Name.AtOrBelow x.name
        (zoneOf MI s row.zone.val ((DnsResponderRun.zoneRows MI s)[row.zone.val]'hz)).1.origin)
    (httl : ∀ a ∈ (dataOf MI s).held, Dns.SameRRSet a x → a.ttlRaw = x.ttlRaw)
    (hblk : ∀ br ∈ blockedRows MI s, ∀ m,
      NameAt (octetsOf MI s) s.octets_len.val br.name.val br.len.val m → ¬ Dns.Name.AtOrBelow x.name m)
    (hds : ∀ (hz : row.zone.val < (DnsResponderRun.zoneRows MI s).length),
      NewDS (zoneOf MI s row.zone.val ((DnsResponderRun.zoneRows MI s)[row.zone.val]'hz)).1.origin
        (zoneRRs MI s row.zone.val) x)
    (t : R) (i1 : Usize) (hs' : s' = { s with records_len := i1, arenas := { s.arenas with records := t } })
    (hi1 : i1.val = s.records_len.val + 1)
    (hlen : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst t).length =
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (htake : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst t).take i1.val =
      recordRows MI s ++ [row]) : StoreGoodW MI w config s' := by
  have hrows' : recordRows MI s' = recordRows MI s ++ [row] := by rw [hs']; exact htake
  have ho' : octetsOf MI s' = octetsOf MI s := by rw [hs']; rfl
  have hzs' : DnsResponderRun.zoneRows MI s' = DnsResponderRun.zoneRows MI s := by rw [hs']; rfl
  have hbs' : blockedRows MI s' = blockedRows MI s := by rw [hs']; rfl
  have hol' : s'.octets_len = s.octets_len := by rw [hs']
  have hzr : ∀ z, zoneRRs MI s' z = zoneRRs MI s z ++ (if row.zone.val = z then [x] else []) := by
    intro z
    simp only [zoneRRs]
    rw [hrows', ho', List.filter_append, List.filterMap_append]
    congr 1
    by_cases hz : row.zone.val = z
    · simp [hz, hrow.rr]
    · simp [hz]
  have hzo : ∀ z zr, zoneOf MI s' z zr =
      (⟨(zoneOf MI s z zr).1.origin, cutsOf (zoneOf MI s z zr).1.origin (zoneRRs MI s' z)⟩,
        fin16 zr.class, zoneRRs MI s' z) := by
    intro z zr; simp only [zoneOf, ho']
  have hheld : (dataOf MI s').held = (dataOf MI s).held ++ [x] := by
    simp only [dataOf]
    rw [hrows', ho', List.filterMap_append]
    simp [hrow.rr]
  have hzones' : (dataOf MI s').zones =
      ((DnsResponderRun.zoneRows MI s).zipIdx.map (fun p => zoneOf MI s' p.2 p.1)) := by
    simp only [dataOf, hzs']
  have hclsx := rrOf_fields hrow.rr
  have hTtl : HeldTtls ((dataOf MI s).held ++ [x]) := by
    intro a ha b hb' hab
    simp only [List.mem_append, List.mem_singleton] at ha hb'
    rcases ha with ha | rfl <;> rcases hb' with hb' | rfl
    · exact hg.ttls a ha b hb' hab
    · exact httl a ha hab
    · exact (httl b hb' (sameRRSet_symm hab)).symm
    · rfl
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hrowsOk, hzrows, hzones, httls, horig, hblks, hapex⟩ := hg
  have hsz : Sizes MI config s' := by
    rw [hs']
    exact ⟨h1, h2, h3, by rw [hi1]; rw [hlen]; omega, h5, h6, h7⟩
  refine ⟨hsz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [hrows', List.mem_append, List.mem_singleton] at hr
    rw [ho', hol', hzs']
    rcases hr with hr | rfl
    · exact hrowsOk r hr
    · exact ⟨x, hrow⟩
  · intro z hz
    rw [hzs'] at hz
    obtain ⟨ho, hc, r, hr, hr1, hr2, hr3, hr4⟩ := hzrows z hz
    simp only [ho', hol', hzs', hrows']
    refine ⟨ho, hc, r, ?_, hr1, hr2, hr3, hr4⟩
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hr
    rw [List.getElem?_append_left hlt]; exact hr
  · intro zd hzd
    rw [hzones', List.mem_map] at hzd
    obtain ⟨⟨zr, z⟩, hp, rfl⟩ := hzd
    obtain ⟨hzl, hzeq⟩ := List.mem_zipIdx' hp
    have hold := hzones (zoneOf MI s z zr) (by
      simp only [dataOf, List.mem_map]; exact ⟨(zr, z), hp, rfl⟩)
    rw [hzo z zr]
    have hold' : RulesSans ⟨(zoneOf MI s z zr).1.origin, cutsOf (zoneOf MI s z zr).1.origin
        (zoneRRs MI s z)⟩ (fin16 zr.class) (zoneRRs MI s z) := hold
    show RulesSans ⟨(zoneOf MI s z zr).1.origin, cutsOf (zoneOf MI s z zr).1.origin
        (zoneRRs MI s' z)⟩ (fin16 zr.class) (zoneRRs MI s' z)
    rw [hzr z]
    by_cases hz : row.zone.val = z
    · rw [ite_t hz]
      subst hz
      have hzr0 := hrow.zone
      rw [List.getElem?_eq_getElem hzl, Option.map_some, Option.some.injEq, ← hzeq] at hzr0
      refine rulesSans_snoc _ _ _ x hold' ?_ hrow.owner.1 ?_ ?_ hnew ?_ ?_
      · intro r hr
        obtain ⟨j, hj, -, hrj⟩ := (mem_zoneRRs MI s _ r).mp hr
        obtain ⟨y, hy⟩ := hrowsOk _ (List.getElem_mem hj)
        rw [hy.rr, Option.some.injEq] at hrj
        rw [← hrj]; exact hy.owner.1
      · rw [hclsx.2.1, hzr0]
      · have := hb hzl
        rw [← hzeq] at this
        exact this
      · have := hds hzl
        rw [← hzeq] at this
        exact this
      · intro a ha b hb' hab
        refine hTtl a ?_ b ?_ hab
        · simp only [List.mem_append, List.mem_singleton] at ha ⊢
          rcases ha with ha | rfl
          · left
            obtain ⟨j, hj, -, hrj⟩ := (mem_zoneRRs MI s _ a).mp ha
            simp only [dataOf, List.mem_filterMap]
            exact ⟨_, List.getElem_mem hj, hrj⟩
          · right; rfl
        · simp only [List.mem_append, List.mem_singleton] at hb' ⊢
          rcases hb' with hb' | rfl
          · left
            obtain ⟨j, hj, -, hrj⟩ := (mem_zoneRRs MI s _ b).mp hb'
            simp only [dataOf, List.mem_filterMap]
            exact ⟨_, List.getElem_mem hj, hrj⟩
          · right; rfl
    · rw [ite_f hz, List.append_nil]
      exact hold'
  · rw [hheld]; exact hTtl
  · intro i j hi hj hij hc
    simp only [hzs'] at hi hj hc ⊢
    rw [hzo, hzo]
    exact horig i j hi hj hij hc
  · intro br hbr
    rw [hbs'] at hbr
    obtain ⟨m, hm, hno⟩ := hblks br hbr
    refine ⟨m, by rw [ho', hol']; exact hm, ?_⟩
    rw [hheld]
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact hno y hy
    · exact hblk br hbr m hm
  · intro p hp hw
    simp only [hzs'] at hp ⊢
    rw [hzo]
    have ha := hapex p hp hw
    show ApexNs ⟨(zoneOf MI s p (DnsResponderRun.zoneRows MI s)[p]).1.origin, _⟩ _ (zoneRRs MI s' p)
    rw [hzr p]
    by_cases hz : row.zone.val = p
    · rw [ite_t hz]; exact apexNs_snoc x ha rfl
    · rw [ite_f hz, List.append_nil]; exact ha

/-- Pushing one more row the code accepted keeps the invariant. -/
theorem good_push_row (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (row : responder.RecordRow) (x : Dns.RR)
    (hrow : RowOk (octetsOf MI s) s.octets_len.val (DnsResponderRun.zoneRows MI s) row x)
    (hroom : s.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (hnew : NewRR (zoneRRs MI s row.zone.val) x)
    (hb : ∀ (hz : row.zone.val < (DnsResponderRun.zoneRows MI s).length),
      Dns.Name.AtOrBelow x.name
        (zoneOf MI s row.zone.val ((DnsResponderRun.zoneRows MI s)[row.zone.val]'hz)).1.origin)
    (httl : ∀ a ∈ (dataOf MI s).held, Dns.SameRRSet a x → a.ttlRaw = x.ttlRaw)
    (hblk : ∀ br ∈ blockedRows MI s, ∀ m,
      NameAt (octetsOf MI s) s.octets_len.val br.name.val br.len.val m → ¬ Dns.Name.AtOrBelow x.name m)
    (hds : ∀ (hz : row.zone.val < (DnsResponderRun.zoneRows MI s).length),
      NewDS (zoneOf MI s row.zone.val ((DnsResponderRun.zoneRows MI s)[row.zone.val]'hz)).1.origin
        (zoneRRs MI s row.zone.val) x)
    (h : responder.store.Server.push_row MI s row = ok s') : StoreGoodW MI w config s' := by
  obtain ⟨t, i1, hs', hi1, hlen, htake⟩ := push_row_spec MI hlaw s s' row hroom h
  exact good_pushed MI hg row x hrow hroom hnew hb httl hblk hds t i1 hs' hi1 hlen htake

theorem fields_of_sig (fmt : Dns.RDataFormat) (hfmt : fmt = .sig ∨ fmt = .rrsig) (rd : Dns.RData)
    (hf : Dns.Wire.RData.Fits fmt rd) : ∃ f ns t, rd = .fields f ns t ∧ f.length = 18 := by
  rcases hfmt with rfl | rfl <;> cases rd <;> simp only [Dns.Wire.RData.Fits] at hf
  all_goals first
    | exact absurd hf (by simp)
    | (rename_i f ns t; exact ⟨f, ns, t, rfl, hf.2.1.1⟩)

theorem covered_eq (k cls : U16) (oc data : Slice U8) (d : Usize)
    (a x : Dns.RR) (hat : a.type = fin16 k) (hxt : x.type = fin16 k)
    (hf : Dns.Wire.RData.Fits (Dns.rdataFormat k.val cls.val) a.rdata)
    (hf' : Dns.Wire.RData.Fits (Dns.rdataFormat k.val cls.val) x.rdata)
    (hsl : Dns.Wire.At (wireOf oc.val) d.val (Dns.flatRData a.rdata))
    (hsl' : wireOf data.val = Dns.flatRData x.rdata) (hcov : a.covered = x.covered) :
    responder.store.covered k oc d = responder.store.covered k data 0#usize := by
  by_cases hk : k.val = 24 ∨ k.val = 46
  · have hfmt : Dns.rdataFormat k.val cls.val = .sig ∨ Dns.rdataFormat k.val cls.val = .rrsig := by
      rcases hk with h | h <;> simp [Dns.rdataFormat, h, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md,
        Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr,
        Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo,
        Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]
    obtain ⟨f, ns, t, hrd, hfl⟩ := fields_of_sig _ hfmt _ hf
    obtain ⟨f', ns', t', hrd', hfl'⟩ := fields_of_sig _ hfmt _ hf'
    have hd1 : d.val + 1 ≤ Usize.max := by
      have hl := Dns.Wire.at_length hsl (by rw [hrd]; simp [Dns.flatRData]; intro h; rw [h] at hfl; simp at hfl)
      rw [hrd] at hl
      simp [Dns.flatRData, wireOf] at hl
      have := oc.property
      scalar_tac
    have hkt : a.type.val = 24 ∨ a.type.val = 46 := by rw [hat]; exact hk
    have hkt' : x.type.val = 24 ∨ x.type.val = 46 := by rw [hxt]; exact hk
    unfold Dns.RR.covered at hcov
    rw [ite_t hkt, ite_t hkt', hrd, hrd'] at hcov
    simp only [Option.some.injEq] at hcov
    have e0 : f[0]'(by omega) = f'[0]'(by omega) := by
      have := congrArg (fun l => l[0]?) hcov
      simp [List.getElem?_take] at this
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have e1 : f[1]'(by omega) = f'[1]'(by omega) := by
      have := congrArg (fun l => l[1]?) hcov
      simp [List.getElem?_take] at this
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    rw [hrd] at hsl
    rw [hrd'] at hsl'
    have hat0 : Dns.Wire.At (wireOf data.val) 0 (Dns.flatRData (.fields f' ns' t')) := by
      rw [← hsl']; exact Dns.Wire.at_whole _
    have hlen : ∀ (g : Dns.Bytes) ns t, 18 ≤ g.length → 2 ≤ (Dns.flatRData (.fields g ns t)).length := by
      intro g ns t hg; simp [Dns.flatRData]; omega
    apply covered_congr k oc data d 0#usize hd1 (by simp; scalar_tac)
    · have h1 := Dns.Wire.at_octet hsl (i := 0) (by have := hlen f ns t (by omega); omega)
      have h2 := Dns.Wire.at_octet hat0 (i := 0) (by have := hlen f' ns' t' (by omega); omega)
      simp only [Nat.add_zero] at h1 h2
      rw [h1, show ((0#usize : Usize).val) = 0 from rfl, h2]
      simp only [Dns.flatRData, List.append_assoc]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), e0]
    · have h1 := Dns.Wire.at_octet hsl (i := 1) (by have := hlen f ns t (by omega); omega)
      have h2 := Dns.Wire.at_octet hat0 (i := 1) (by have := hlen f' ns' t' (by omega); omega)
      rw [h1, show ((0#usize : Usize).val) + 1 = 0 + 1 from rfl, h2]
      simp only [Dns.flatRData, List.append_assoc]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), e1]
  · unfold responder.store.covered
    have hk' : (k = 24#u16 || k = 46#u16) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, UScalar.eq_equiv]; scalar_tac
    simp only [hk', Bool.false_eq_true, ↓reduceIte]

theorem kind_eq_iff (k c : U16) : k = c ↔ k.val = c.val := UScalar.eq_equiv k c

theorem fin16_val (k : U16) : (fin16 k).val = k.val := rfl

/-- The row facts `rules_ok` gives, as the spec's facts on the zone's RRs. -/
theorem newRR_of_rules {s : responder.Server M Z R B O S X} (zone : Usize) (n : Dns.Name) (kind : U16)
    (hr : RulesOk MI s zone n kind) (hsoa : kind.val ≠ 6) (x : Dns.RR) (hxn : x.name = n)
    (hxt : x.type = fin16 kind) : NewRR (zoneRRs MI s zone.val) x := by
  have hzv : ∀ j (hj : j < (recordRows MI s).length), ((recordRows MI s)[j]'hj).zone.val = zone.val →
      ((recordRows MI s)[j]'hj).zone = zone := fun j hj h => UScalar.eq_of_val_eq h
  have hxv : x.type.val = kind.val := by rw [hxt]; rfl
  subst hxn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hc b hb he
    obtain ⟨j, hj, hz, hrj⟩ := (mem_zoneRRs MI s _ b).mp hb
    have hbt := (rrOf_fields hrj).1
    have hkc : kind = responder.store.CNAME := by
      rw [kind_eq_iff, CNAME_val]; rw [hxv] at hc; exact hc
    obtain ⟨h1, h2⟩ := hr.cname hkc
    rw [hbt, fin16_val]
    by_contra hnb
    by_cases hjc : ((recordRows MI s)[j]'hj).kind = responder.store.CNAME
    · exact h2 ⟨j, hj, b, hrj, hzv j hj hz, hjc, he⟩
    · exact h1 ⟨j, hj, b, hrj, hzv j hj hz, ⟨hnb, hjc⟩, he⟩
  · intro hc hb a ha hac he
    obtain ⟨j, hj, hz, hrj⟩ := (mem_zoneRRs MI s _ a).mp ha
    have hat := (rrOf_fields hrj).1
    have hkc : kind ≠ responder.store.CNAME := by
      rw [ne_eq, kind_eq_iff, CNAME_val]; rw [hxv] at hc; exact hc
    rw [hxv] at hb
    refine hr.other hkc hb ⟨j, hj, a, hrj, hzv j hj hz, ?_, he⟩
    beta_reduce
    rw [kind_eq_iff, CNAME_val]; rw [hat, fin16_val] at hac; exact hac
  · intro d hd hdt
    obtain ⟨j, hj, hz, hrj⟩ := (mem_zoneRRs MI s _ d).mp hd
    have hdt' := (rrOf_fields hrj).1
    refine hr.dnameAbove j hj d hrj (hzv j hj hz) ?_
    rw [kind_eq_iff, DNAME_val]; rw [hdt', fin16_val] at hdt; exact hdt
  · intro hdt
    have hkd : kind = responder.store.DNAME := by
      rw [kind_eq_iff, DNAME_val]; rw [hxv] at hdt; exact hdt
    obtain ⟨h1, h2⟩ := hr.dname hkd
    refine ⟨fun r hrm => ?_, fun d hd hdt2 he => ?_⟩
    · obtain ⟨j, hj, hz, hrj⟩ := (mem_zoneRRs MI s _ r).mp hrm
      exact h2 j hj r hrj (hzv j hj hz)
    · obtain ⟨j, hj, hz, hrj⟩ := (mem_zoneRRs MI s _ d).mp hd
      have hdt' := (rrOf_fields hrj).1
      refine h1 ⟨j, hj, d, hrj, hzv j hj hz, ?_, he⟩
      beta_reduce
      rw [kind_eq_iff, DNAME_val]; rw [hdt', fin16_val] at hdt2; exact hdt2
  · intro hnx b hb hbt he
    obtain ⟨j, hj, hz, hrj⟩ := (mem_zoneRRs MI s _ b).mp hb
    have hbt' := (rrOf_fields hrj).1
    have hkn : kind = responder.store.NXT := by
      rw [kind_eq_iff, NXT_val]; rw [hxv] at hnx; exact hnx
    refine hr.nxt hkn ⟨j, hj, b, hrj, hzv j hj hz, ?_, he⟩
    beta_reduce
    rw [kind_eq_iff, NXT_val]; rw [hbt', fin16_val] at hbt; exact hbt
  · rw [hxv]; exact hsoa

theorem push_view (hlaw : DnsResponderArena.MemoryLawful MI) (s s' : responder.Server M Z R B O S X)
    (row : responder.RecordRow) (x : Dns.RR) (hrr : rrOf (octetsOf MI s) row = some x)
    (hroom : s.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (h : responder.store.Server.push_row MI s row = ok s') :
    octetsOf MI s' = octetsOf MI s ∧ DnsResponderRun.zoneRows MI s' = DnsResponderRun.zoneRows MI s ∧
    blockedRows MI s' = blockedRows MI s ∧ s'.octets_len = s.octets_len ∧
    s'.records_len.val = s.records_len.val + 1 ∧ s'.zones_len = s.zones_len ∧
    (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s'.arenas.records).length =
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length ∧
    (∀ z, zoneRRs MI s' z = zoneRRs MI s z ++ (if row.zone.val = z then [x] else [])) ∧
    (dataOf MI s').held = (dataOf MI s).held ++ [x] ∧
    (∀ z zr, (zoneOf MI s' z zr).1.origin = (zoneOf MI s z zr).1.origin) := by
  obtain ⟨t, i1, hs', hi1, hlen, htake⟩ := push_row_spec MI hlaw s s' row hroom h
  have hrows' : recordRows MI s' = recordRows MI s ++ [row] := by rw [hs']; exact htake
  have ho' : octetsOf MI s' = octetsOf MI s := by rw [hs']; rfl
  refine ⟨ho', by rw [hs']; rfl, by rw [hs']; rfl, by rw [hs'], by rw [hs']; exact hi1,
    by rw [hs'], by rw [hs']; exact hlen, ?_, ?_, ?_⟩
  · intro z
    simp only [zoneRRs]
    rw [hrows', ho', List.filter_append, List.filterMap_append]
    congr 1
    by_cases hz : row.zone.val = z
    · simp [hz, hrr]
    · simp [hz]
  · simp only [dataOf]
    rw [hrows', ho', List.filterMap_append]
    simp [hrr]
  · intro z zr; simp only [zoneOf, ho']


/-- `delegation_ok` accepting: RFC 4034 5 holds of the record against zone
`zone` (`NewDS`). -/
theorem delegation_ok_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (hz : zone.val < s.zones_len.val) (owner : Slice U8) (kind : U16) (n : Dns.Name)
    (hv : Dns.Name.Valid n) (hx : wireOf owner.val = n.flat)
    (h : responder.store.Server.delegation_ok MI s zone owner kind = ok (.Ok ())) :
    ∀ (hzl : zone.val < (DnsResponderRun.zoneRows MI s).length) on,
      NameAt (octetsOf MI s) s.octets_len.val
        ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).origin.val
        ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).origin_len.val on →
      (kind.val = 43 → ∃ c ∈ cutsOf on (zoneRRs MI s zone.val), Dns.Name.Equiv n c) ∧
      (kind.val = 2 → Dns.Name.AtOrBelow n on → ¬ Dns.Name.Equiv n on →
        ∀ d ∈ zoneRRs MI s zone.val, d.type.val = 43 →
          ¬ (Dns.Name.AtOrBelow d.name n ∧ ¬ Dns.Name.Equiv d.name n)) := by
  intro hzl on hon
  have hy0 : (owner.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      n.flat ++ [] := by simpa [wireOf] using hx
  obtain ⟨hzl', hzr⟩ := zone_view MI hlaw hg zone hz
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  unfold responder.store.Server.delegation_ok at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  unfold responder.store.Server.is_cut at hb
  obtain ⟨o, ho, hb⟩ := bind_eq_ok hb
  unfold responder.store.Server.cut_of at ho
  rw [hzr, bind_ok] at ho
  have hcut := cut_of_loop_spec MI hlaw hg zone owner 0#usize n [] hv hy0 _ _ on hon
    (s.records_len.val + 1) none 0#usize 0#usize o (by omega) (by simp) (fun _ j hj => by simp at hj) ho
  have hzv : ∀ j (hj : j < (recordRows MI s).length), ((recordRows MI s)[j]'hj).zone.val = zone.val →
      ((recordRows MI s)[j]'hj).zone = zone := fun j hj h => UScalar.eq_of_val_eq h
  refine ⟨fun hk => ?_, fun hk hnb hne d hd hdt => ?_⟩
  · -- a DS record: `is_cut` said yes
    have hbt : b = true := by
      by_contra hbf
      have hbf' : b = false := by simpa using hbf
      subst hbf'
      have hkd : kind = responder.store.DS := by rw [UScalar.eq_equiv, DS_val]; exact hk
      simp [hkd] at h
    subst hbt
    cases o with
    | none => simp at hb
    | some i =>
      simp only at hb
      obtain ⟨⟨hil, y, hy, hyz, hyk, hyb, hyn, hny⟩, lb, hlb, hmin⟩ := hcut i rfl
      have hi : i.val < s.records_len.val := lt_records MI hg hil
      obtain ⟨hil2, y2, b2, hrec2, hy2, hown, hbv⟩ := owned_by_spec MI hlaw hg i hi owner 0#usize n [] hv hy0
      rw [hown, ok.injEq] at hb
      subst hb
      have hy2y : y2 = y := by
        have := hy2.rr; rw [hy, Option.some.injEq] at this; exact this.symm
      subst hy2y
      have heq : Dns.Name.Equiv y2.name n := hbv.mp rfl
      refine (mem_cutsOf_iff on _ n).mpr ⟨⟨y2, (mem_zoneRRs MI s _ y2).mpr ⟨i.val, hil, by rw [hyz], hy⟩,
        ?_, hyb, hyn, heq⟩, fun r hr hrk hrb hrn hnr => ?_⟩
      · rw [(rrOf_fields hy).1, fin16_val]; rw [hyk, NS_val]; rfl
      · obtain ⟨j, hj, hjz, hrj⟩ := (mem_zoneRRs MI s _ r).mp hr
        have hjk : ((recordRows MI s)[j]'hj).kind = responder.store.NS := by
          rw [UScalar.eq_equiv, NS_val]; rw [(rrOf_fields hrj).1, fin16_val] at hrk; exact hrk
        have hcj : CutCand MI s zone on n j := ⟨hj, r, hrj, hzv j hj hjz, hjk, hrb, hrn, hnr⟩
        have hlj : RowLabels MI s j r.name.length := by
          intro hj' y' hy'
          rw [hrj, Option.some.injEq] at hy'; rw [hy']
        have h1 := hmin j hcj _ hlj
        have h2 : lb = y2.name.length := (hlb hil y2 hy).symm
        have h3 := DnsResponderNames.atOrBelow_length hnr
        have h4 := DnsResponderNames.equiv_length heq
        exact DnsResponderNames.atOrBelow_equiv_of_length hnr (by omega)
  · -- an NS record strictly below the origin: no DS of the zone below it
    have hkn : kind = responder.store.NS := by rw [UScalar.eq_equiv, NS_val]; exact hk
    have hknd : ¬ kind = responder.store.DS := by
      rw [hkn]; intro he; have := congrArg UScalar.val he; rw [NS_val, DS_val] at this; cases this
    simp only [hknd, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hkn, decide_true]
      at h
    rw [hzr, bind_ok, hoc, bind_ok] at h
    obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.strictly_below_rfc owner oc 0#usize _ n on _ _ hv hon.1
      hy0 (drop_of_nameAt oc hov hon)
    obtain ⟨db, hdb, hdbv⟩ := ds_below_spec MI hlaw hg zone owner n hv hx
    rw [hsb, bind_ok, hdb, bind_ok] at h
    have hsbt : sb = true := hsbv.mpr ⟨hnb, hne⟩
    subst hsbt
    cases db
    · obtain ⟨j, hj, hjz, hdj⟩ := (mem_zoneRRs MI s _ d).mp hd
      have hjk : ((recordRows MI s)[j]'hj).kind = responder.store.DS := by
        rw [UScalar.eq_equiv, DS_val]; rw [(rrOf_fields hdj).1, fin16_val] at hdt; exact hdt
      exact hdbv rfl j hj d hdj (hzv j hj hjz) hjk
    · exfalso
      split at h <;> simp at h


end Push

/-! ## What two zones share, read from the store

`DnsResponderStoreShare` states the store's policy for data two zones share
over a view of the store; `orgOf`, `clOf`, `zoneRRs` and `cutsAt` are that
view. `Cuts` is the policy the store calls keep: `Share` (`rrsets`, `owned`
and the `MirrorV` fact the writes need) and `NestedV`. -/

section Shared

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

open DnsResponderStoreShare (Base Share OwnedV RRSetsV MirrorV NestedV)

theorem orgOf_eq (s : responder.Server M Z R B O S X) {k : Nat} (hk : k < (zoneRows MI s).length) :
    orgOf MI s k = (zoneOf MI s k (zoneRows MI s)[k]).1.origin := by
  simp only [orgOf, List.getElem?_eq_getElem hk]

theorem clOf_eq (s : responder.Server M Z R B O S X) {k : Nat} (hk : k < (zoneRows MI s).length) :
    clOf MI s k = fin16 (zoneRows MI s)[k].class := by
  simp only [clOf, List.getElem?_eq_getElem hk]

theorem cutsAt_eq (s : responder.Server M Z R B O S X) {k : Nat} (hk : k < (zoneRows MI s).length) :
    cutsAt MI s k = (zoneOf MI s k (zoneRows MI s)[k]).1.cuts := by
  simp only [cutsAt, List.getElem?_eq_getElem hk]

theorem cutsAt_of (s : responder.Server M Z R B O S X) {k : Nat} (hk : k < (zoneRows MI s).length) :
    cutsAt MI s k = cutsOf (orgOf MI s k) (zoneRRs MI s k) := by
  rw [cutsAt_eq MI s hk, orgOf_eq MI s hk]; rfl

theorem orgOf_nameAt (s : responder.Server M Z R B O S X) {k : Nat} (hk : k < (zoneRows MI s).length)
    {lim : Nat} {on : Dns.Name}
    (h : NameAt (octetsOf MI s) lim ((zoneRows MI s)[k]'hk).origin.val ((zoneRows MI s)[k]'hk).origin_len.val on) :
    orgOf MI s k = on := by
  rw [orgOf_eq MI s hk]; simp only [zoneOf, nameAt_of h]; rfl

/-- What every store state `StoreGoodW` holds gives the view. -/
theorem base_of {config : responder.Config} {s : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s) :
    Base (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s) := by
  have hz : ∀ k (hk : k < (zoneRows MI s).length),
      RulesSans (zoneOf MI s k (zoneRows MI s)[k]).1 (fin16 (zoneRows MI s)[k].class) (zoneRRs MI s k) :=
    fun k hk => hg.zones _ (zoneOf_mem MI s k hk)
  refine ⟨fun k hk a ha => ?_, fun i j hi hj hij hc => ?_, fun k hk a ha hat => ?_, fun k hk => ?_⟩
  · rw [clOf_eq MI s hk, orgOf_eq MI s hk]
    exact (hz k hk).2.2.2.2 a ha
  · rw [orgOf_eq MI s hi, orgOf_eq MI s hj]
    rw [clOf_eq MI s hi, clOf_eq MI s hj] at hc
    exact hg.origins i j hi hj hij (fin16_inj hc)
  · rw [orgOf_eq MI s hk]
    have hs := (hz k hk).1
    obtain ⟨c, hc, he⟩ := hs.2.2.2.2.2.2 a ha ((hz k hk).2.2.2.2 a ha).1 hat
    intro hae
    exact (hs.2.2.1 c hc).2.2.1 (eqv_trans (eqv_symm he) hae)
  · rw [orgOf_eq MI s hk]
    obtain ⟨a, ha, hae, -, hat, -⟩ := (hz k hk).1.2.1
    exact ⟨a, ha, hae, hat⟩

/-- The policy every store call keeps. -/
structure Cuts (s : responder.Server M Z R B O S X) : Prop where
  share : Share (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s)
  nested : NestedV (zoneRows MI s).length (orgOf MI s) (clOf MI s) (cutsAt MI s)
  nodup : ∀ z, z < (zoneRows MI s).length → (zoneRRs MI s z).Pairwise (fun a b => ¬ Dns.SameRR a b)

/-- `StoreGood` holds the policy: a zone holds every NS RR at its origin
another zone holds, since it holds its own apex NS RRs (`rrsets`). -/
theorem Cuts.of_good {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) : Cuts MI s := by
  refine ⟨⟨hg.rrsets, hg.owned, fun p j hp hj hjp b hb hbt hbc hbe => ?_⟩,
    fun i j hi hj hij hc hji => ?_, hg.nodup⟩
  · obtain ⟨r, hr, hre, hrc, hrt⟩ := ((zoneRules_iff _ _ _).mp (hg.zones _ (zoneOf_mem MI s p hp))).1
    rw [orgOf_eq MI s hp] at hbe
    rw [clOf_eq MI s hp] at hbc
    have hrb : Dns.SameRRSet r b :=
      DnsResponderStoreShare.sameSet_ns hrt hbt (eqv_trans hre (eqv_symm hbe)) (hrc.trans hbc.symm)
    exact (hg.rrsets p j hp hj (Ne.symm hjp) r hr b hb hrb).2
  · rw [clOf_eq MI s hi, clOf_eq MI s hj] at hc
    rw [orgOf_eq MI s hi, orgOf_eq MI s hj] at hji
    rw [cutsAt_eq MI s hi, orgOf_eq MI s hj]
    exact hg.nested i j hi hj hij (fin16_inj hc) hji

/-- A store state with the invariant short of zone `w`'s apex NS RRs, those
RRs, and the policy: `StoreGood`. -/
theorem StoreGood.ofCuts {config : responder.Config} {s : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s)
    (hw : ∀ p (hp : p < (zoneRows MI s).length), w = some p →
      ApexNs (zoneOf MI s p (zoneRows MI s)[p]).1 (zoneOf MI s p (zoneRows MI s)[p]).2.1
        (zoneOf MI s p (zoneRows MI s)[p]).2.2)
    (hc : Cuts MI s) : StoreGood MI config s :=
  StoreGood.ofW MI hg hw hc.share.rrsets
    (fun i j hi hj hij hcl hji => by
      have := hc.nested i j hi hj hij (by rw [clOf_eq MI s hi, clOf_eq MI s hj, hcl])
        (by rw [orgOf_eq MI s hi, orgOf_eq MI s hj]; exact hji)
      rw [cutsAt_eq MI s hi, orgOf_eq MI s hj] at this
      exact this)
    hc.share.owned hc.nodup

/-- Every zone of a CLASS with another zone's origin strictly below its own
has a cut at or above that origin, over the zones a run serves. -/
def ZonesNested (zones : List (Dns.Zone × Fin (2 ^ 16) × List Dns.RR)) : Prop :=
  ∀ a ∈ zones, ∀ b ∈ zones, a.2.1 = b.2.1 → Dns.Name.AtOrBelow b.1.origin a.1.origin →
    ¬ Dns.Name.Equiv b.1.origin a.1.origin → ∃ c ∈ a.1.cuts, Dns.Name.AtOrBelow b.1.origin c

theorem StoreGood.zonesNested {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) : ZonesNested (dataOf MI s).zones := by
  intro a ha b hb hc hba hne
  simp only [dataOf, List.mem_map] at ha hb
  obtain ⟨⟨zr, i⟩, hi, rfl⟩ := ha
  obtain ⟨⟨zr', j⟩, hj, rfl⟩ := hb
  obtain ⟨hil, hie⟩ := List.mem_zipIdx' hi
  obtain ⟨hjl, hje⟩ := List.mem_zipIdx' hj
  have e1 : zr = (zoneRows MI s)[i] := hie
  have e2 : zr' = (zoneRows MI s)[j] := hje
  subst e1
  subst e2
  by_cases hij : i = j
  · subst hij
    exact absurd (eqv_refl _) hne
  · exact hg.nested i j hil hjl hij (fin16_inj hc) hba

/-- Two store states that read the same zone rows, zone RRs and zones. -/
structure SameView (s s' : responder.Server M Z R B O S X) : Prop where
  rows : zoneRows MI s' = zoneRows MI s
  rrs : ∀ z, zoneRRs MI s' z = zoneRRs MI s z
  zones : ∀ z zr, zr ∈ zoneRows MI s → zoneOf MI s' z zr = zoneOf MI s z zr

theorem SameView.of_frame {config : responder.Config} {s s' : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s)
    (hz : zoneRows MI s' = zoneRows MI s) (hr : recordRows MI s' = recordRows MI s)
    (hf : Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val) : SameView MI s s' := by
  obtain ⟨-, h2, h3, -⟩ := dataOf_frame MI hg hz hr hf
  exact ⟨hz, h2, h3⟩

theorem SameView.funs {s s' : responder.Server M Z R B O S X} (hv : SameView MI s s') :
    orgOf MI s' = orgOf MI s ∧ clOf MI s' = clOf MI s ∧ cutsAt MI s' = cutsAt MI s ∧
      zoneRRs MI s' = zoneRRs MI s := by
  refine ⟨funext fun k => ?_, funext fun k => ?_, funext fun k => ?_, funext hv.rrs⟩
  · unfold orgOf
    rw [hv.rows]
    rcases h : (zoneRows MI s)[k]? with _ | zr
    · rfl
    · show (zoneOf MI s' k zr).1.origin = (zoneOf MI s k zr).1.origin
      rw [hv.zones k zr (List.mem_of_getElem? h)]
  · unfold clOf
    rw [hv.rows]
  · unfold cutsAt
    rw [hv.rows]
    rcases h : (zoneRows MI s)[k]? with _ | zr
    · rfl
    · show (zoneOf MI s' k zr).1.cuts = (zoneOf MI s k zr).1.cuts
      rw [hv.zones k zr (List.mem_of_getElem? h)]

theorem Cuts.of_view {s s' : responder.Server M Z R B O S X} (hv : SameView MI s s')
    (hc : Cuts MI s) : Cuts MI s' := by
  obtain ⟨h1, h2, h3, h4⟩ := hv.funs MI
  have hl : (zoneRows MI s').length = (zoneRows MI s).length := by rw [hv.rows]
  exact ⟨by rw [hl, h1, h2, h4]; exact hc.share, by rw [hl, h1, h2, h3]; exact hc.nested,
    by rw [hl, h4]; exact hc.nodup⟩

/-- More RRs only cover more cuts. -/
theorem cutsOf_grow (origin : Dns.Name) (rs rs' : List Dns.RR) (h : ∀ r ∈ rs, r ∈ rs') :
    ∀ c ∈ cutsOf origin rs, ∃ c' ∈ cutsOf origin rs', Dns.Name.AtOrBelow c c' := by
  intro c hc
  obtain ⟨r, hr, hk, hb, hne, rfl⟩ := (cutsOf_props origin rs).1 c hc
  exact (cutsOf_props origin rs').2.2 r (h r hr) hk hb hne

/-- `best_zone_loop`: the zone it returns is of the CLASS with the name at or
below its origin, and has the most labels of every such zone; none, no zone
of the CLASS has the name at or below its origin. -/
theorem best_zone_max (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (x : Slice U8) (a : Usize) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) (cls : U16) :
    ∀ k (best : Option Usize) (bl i : Usize) r, s.zones_len.val - i.val ≤ k →
      (∀ b, best = some b → b.val < (zoneRows MI s).length ∧ clOf MI s b.val = fin16 cls ∧
        Dns.Name.AtOrBelow n (orgOf MI s b.val) ∧ bl.val = (orgOf MI s b.val).length ∧
        ∀ j, j < i.val → j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
          Dns.Name.AtOrBelow n (orgOf MI s j) → (orgOf MI s j).length ≤ bl.val) →
      (best = none → ∀ j, j < i.val → j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
        ¬ Dns.Name.AtOrBelow n (orgOf MI s j)) →
      responder.store.Server.best_zone_loop MI s x a cls best bl i = ok r →
      (∀ b, r = some b → b.val < (zoneRows MI s).length ∧ clOf MI s b.val = fin16 cls ∧
        Dns.Name.AtOrBelow n (orgOf MI s b.val) ∧
        ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
          Dns.Name.AtOrBelow n (orgOf MI s j) → (orgOf MI s j).length ≤ (orgOf MI s b.val).length) ∧
      (r = none → ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
        ¬ Dns.Name.AtOrBelow n (orgOf MI s j)) := by
  have hlen := zoneRows_length MI hg
  have hfin : ∀ (best : Option Usize) (bl i : Usize), s.zones_len.val ≤ i.val →
      (∀ b, best = some b → b.val < (zoneRows MI s).length ∧ clOf MI s b.val = fin16 cls ∧
        Dns.Name.AtOrBelow n (orgOf MI s b.val) ∧ bl.val = (orgOf MI s b.val).length ∧
        ∀ j, j < i.val → j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
          Dns.Name.AtOrBelow n (orgOf MI s j) → (orgOf MI s j).length ≤ bl.val) →
      (best = none → ∀ j, j < i.val → j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
        ¬ Dns.Name.AtOrBelow n (orgOf MI s j)) →
      (∀ b, best = some b → b.val < (zoneRows MI s).length ∧ clOf MI s b.val = fin16 cls ∧
        Dns.Name.AtOrBelow n (orgOf MI s b.val) ∧
        ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
          Dns.Name.AtOrBelow n (orgOf MI s j) → (orgOf MI s j).length ≤ (orgOf MI s b.val).length) ∧
      (best = none → ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
        ¬ Dns.Name.AtOrBelow n (orgOf MI s j)) := by
    intro best bl i hi hs hn
    refine ⟨fun b hb => ?_, fun hb j hj hc hbl => hn hb j (by omega) hj hc hbl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hs b hb
    refine ⟨h1, h2, h3, fun j hj hc hbl => ?_⟩
    rw [← h4]
    exact h5 j (by omega) hj hc hbl
  intro k
  induction k with
  | zero =>
    intro best bl i r hk hs hn h
    rw [responder.store.Server.best_zone_loop] at h
    have : ¬ i < s.zones_len := by simp only [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    exact hfin best bl i (by omega) hs hn
  | succ k ih =>
    intro best bl i r hk hs hn h
    rw [responder.store.Server.best_zone_loop] at h
    by_cases hlt : i < s.zones_len
    swap
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      exact hfin best bl i (by simpa using hlt) hs hn
    have hi : i.val < s.zones_len.val := by simpa using hlt
    obtain ⟨hil, hzr⟩ := zone_view MI hlaw hg i hi
    simp only [hlt, ↓reduceIte, hzr, bind_ok] at h
    obtain ⟨⟨b1, l1⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have hi1v : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
    obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
    obtain ⟨on, hon⟩ := (hg.zoneRowsOk i.val hil).origin
    have hoi : orgOf MI s i.val = on := orgOf_nameAt MI s hil hon
    have hci : clOf MI s i.val = fin16 ((zoneRows MI s)[i.val]'hil).class := clOf_eq MI s hil
    -- zone `i` is not taken: the state goes on
    have hskip : (¬ (clOf MI s i.val = fin16 cls ∧ Dns.Name.AtOrBelow n on) ∨
          (best ≠ none ∧ on.length ≤ bl.val)) → b1 = best → l1 = bl →
        (∀ b, r = some b → b.val < (zoneRows MI s).length ∧ clOf MI s b.val = fin16 cls ∧
          Dns.Name.AtOrBelow n (orgOf MI s b.val) ∧
          ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
            Dns.Name.AtOrBelow n (orgOf MI s j) → (orgOf MI s j).length ≤ (orgOf MI s b.val).length) ∧
        (r = none → ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
          ¬ Dns.Name.AtOrBelow n (orgOf MI s j)) := by
      intro hnc e1 e2
      refine ih b1 l1 i1 r (by omega) (fun b hb => ?_) (fun hb j hj hjl hc hbl => ?_) h
      · rw [e1] at hb
        obtain ⟨h1, h2, h3, h4, h5⟩ := hs b hb
        refine ⟨h1, h2, h3, by rw [e2]; exact h4, fun j hj hjl hc hbl => ?_⟩
        rw [e2]
        by_cases hji : j = i.val
        · rw [hji] at hc hbl
          rcases hnc with hnc | ⟨-, hle⟩
          · rw [hoi] at hbl; exact (hnc ⟨hc, hbl⟩).elim
          · have : (orgOf MI s j).length = on.length := by rw [hji, hoi]
            omega
        · exact h5 j (by omega) hjl hc hbl
      · rw [e1] at hb
        by_cases hji : j = i.val
        · rw [hji] at hc hbl
          rcases hnc with hnc | ⟨hne, -⟩
          · rw [hoi] at hbl; exact hnc ⟨hc, hbl⟩
          · exact hne hb
        · exact hn hb j (by omega) hjl hc hbl
    -- zone `i` is taken
    have htake : clOf MI s i.val = fin16 cls → Dns.Name.AtOrBelow n on →
        (best = none ∨ ∃ b0, best = some b0 ∧ bl.val < on.length) → b1 = some i → l1.val = on.length →
        (∀ b, r = some b → b.val < (zoneRows MI s).length ∧ clOf MI s b.val = fin16 cls ∧
          Dns.Name.AtOrBelow n (orgOf MI s b.val) ∧
          ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
            Dns.Name.AtOrBelow n (orgOf MI s j) → (orgOf MI s j).length ≤ (orgOf MI s b.val).length) ∧
        (r = none → ∀ j, j < (zoneRows MI s).length → clOf MI s j = fin16 cls →
          ¬ Dns.Name.AtOrBelow n (orgOf MI s j)) := by
      intro hc hb hbt e1 e2
      refine ih b1 l1 i1 r (by omega) (fun b hb' => ?_) (fun hb' => by rw [e1] at hb'; cases hb') h
      rw [e1, Option.some.injEq] at hb'
      rw [← hb']
      refine ⟨by rw [hlen]; exact hi, hc, by rw [hoi]; exact hb, by rw [hoi]; exact e2,
        fun j hj hjl hcj hbj => ?_⟩
      rw [e2]
      by_cases hji : j = i.val
      · have : (orgOf MI s j).length = on.length := by rw [hji, hoi]
        omega
      · have hj' : j < i.val := by omega
        rcases hbt with hbn | ⟨b0, hb0, hlt0⟩
        · exact absurd hbj (hn hbn j hj' hjl hcj)
        · have := (hs b0 hb0).2.2.2.2 j hj' hjl hcj hbj
          omega
    split at hp
    · rename_i hcz
      have hcf : clOf MI s i.val = fin16 cls := by rw [hci, hcz]
      obtain ⟨o1, ho1, hp⟩ := bind_eq_ok hp
      rw [hoc, ok.injEq] at ho1
      subst ho1
      obtain ⟨bb, hbb, hbbv⟩ := DnsEngineNames.zones_below_rfc x oc a _ n on rest _ hv hon.1 hx
        (drop_of_nameAt oc hov hon)
      obtain ⟨c2, hc2, hp⟩ := bind_eq_ok hp
      rw [hbb, ok.injEq] at hc2
      subst hc2
      split at hp
      · rename_i hbt
        have hbelow : Dns.Name.AtOrBelow n on := hbbv.mp hbt
        obtain ⟨lab, hlb, hlbv⟩ := DnsEngineNames.zones_labels_rfc oc _ on _ hon.1
          (drop_of_nameAt oc hov hon)
        obtain ⟨l2, hl2, hp⟩ := bind_eq_ok hp
        rw [hlb, ok.injEq] at hl2
        subst hl2
        cases best with
        | none =>
          simp only [bind_ok, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hp
          exact htake hcf hbelow (Or.inl rfl) hp.1.symm (by rw [← hp.2]; exact hlbv)
        | some b0 =>
          simp only [bind_ok] at hp
          by_cases hgt : bl < lab
          · simp only [gt_iff_lt, hgt, decide_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hp
            have hlt2 : bl.val < lab.val := by simpa using hgt
            exact htake hcf hbelow (Or.inr ⟨b0, rfl, by omega⟩) hp.1.symm (by rw [← hp.2]; exact hlbv)
          · simp only [gt_iff_lt, hgt, decide_false, Bool.false_eq_true, ↓reduceIte, ok.injEq,
              Prod.mk.injEq] at hp
            have hle : lab.val ≤ bl.val := by
              simp only [UScalar.lt_equiv, not_lt] at hgt; exact hgt
            exact hskip (Or.inr ⟨by simp, by omega⟩) hp.1.symm hp.2.symm
      · rename_i hbf
        rw [ok.injEq, Prod.mk.injEq] at hp
        exact hskip (Or.inl (fun ⟨_, hb⟩ => hbf (hbbv.mpr hb))) hp.1.symm hp.2.symm
    · rename_i hcz
      rw [ok.injEq, Prod.mk.injEq] at hp
      exact hskip (Or.inl (fun ⟨hc, _⟩ => hcz (by rw [hci] at hc; exact fin16_inj hc)))
        hp.1.symm hp.2.symm

/-- `delegating` naming no zone: no other zone holds an NS RR of the zone's
CLASS at its origin. -/
theorem delegating_none_rrs (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (hz : zone.val < s.zones_len.val) (h : responder.store.Server.delegating MI s zone = ok none) :
    ∀ j, j < (zoneRows MI s).length → j ≠ zone.val → ∀ b ∈ zoneRRs MI s j,
      b.type.val = Dns.RRType.ns → b.rclass = clOf MI s zone.val →
      ¬ Dns.Name.Equiv b.name (orgOf MI s zone.val) := by
  intro j _ hjz b hb hbt hbc hbe
  have hzl : zone.val < (zoneRows MI s).length := by rw [zoneRows_length MI hg]; exact hz
  obtain ⟨on, hon⟩ := (hg.zoneRowsOk zone.val hzl).origin
  obtain ⟨r, hr, hrz, hrb⟩ := (mem_zoneRRs MI s j b).mp hb
  obtain ⟨hbt', hbc', -⟩ := rrOf_fields hrb
  have hne : ((recordRows MI s)[r]'hr).zone ≠ zone := by
    intro he; apply hjz; rw [← hrz, he]
  have hk : ((recordRows MI s)[r]'hr).kind = responder.store.NS := by
    rw [UScalar.eq_equiv, NS_val]; rw [hbt', fin16_val] at hbt; exact hbt
  have hc : ((recordRows MI s)[r]'hr).class = ((zoneRows MI s)[zone.val]'hzl).class := by
    apply fin16_inj; rw [← hbc', hbc, clOf_eq MI s hzl]
  exact (delegating_cases MI hlaw hg zone hz none h).2 rfl hzl r hr b on hrb hne hk hc hon
    (by rw [← orgOf_nameAt MI s hzl hon]; exact hbe)

/-- Where `cut_partner` puts a record of zone `Z` owned by `n` of TYPE
`kind`: in `Z` only, as `Z`'s own (the zone of the CLASS closest above the
owner, and not an NS RR at `Z`'s origin another zone also holds); in `Z`
only, a DS RR at the origin of a zone `Z` delegates; or in `Z` and the zone
it names, an NS RR at the origin of one of them, which the other holds NS
RRs at. -/
def PartnerOut (s : responder.Server M Z R B O S X) (Z : Nat) (n : Dns.Name) (kind : U16) :
    Option Usize → Prop
  | none =>
    ((∀ j, j < (zoneRows MI s).length → clOf MI s j = clOf MI s Z → Dns.Name.AtOrBelow n (orgOf MI s j) →
        Dns.Name.AtOrBelow (orgOf MI s j) (orgOf MI s Z) → Dns.Name.Equiv (orgOf MI s j) (orgOf MI s Z)) ∧
      (kind = responder.store.NS → Dns.Name.Equiv n (orgOf MI s Z) → ∀ j, j < (zoneRows MI s).length →
        j ≠ Z → ∀ b ∈ zoneRRs MI s j, b.type.val = Dns.RRType.ns → b.rclass = clOf MI s Z →
          ¬ Dns.Name.Equiv b.name (orgOf MI s Z))) ∨
    (kind = responder.store.DS ∧ ∃ b, b < (zoneRows MI s).length ∧ b ≠ Z ∧ clOf MI s b = clOf MI s Z ∧
      Dns.Name.Equiv n (orgOf MI s b) ∧
      ∃ y ∈ zoneRRs MI s Z, y.type.val = Dns.RRType.ns ∧ Dns.Name.Equiv y.name n)
  | some other =>
    kind = responder.store.NS ∧ other.val < (zoneRows MI s).length ∧ other.val ≠ Z ∧
      clOf MI s other.val = clOf MI s Z ∧
      ((Dns.Name.Equiv n (orgOf MI s Z) ∧
          ∃ y ∈ zoneRRs MI s other.val, y.type.val = Dns.RRType.ns ∧ Dns.Name.Equiv y.name n) ∨
        (Dns.Name.Equiv n (orgOf MI s other.val) ∧
          ∃ y ∈ zoneRRs MI s Z, y.type.val = Dns.RRType.ns ∧ Dns.Name.Equiv y.name n))

/-- `cut_partner` accepting: `PartnerOut`. -/
theorem cut_partner_ok (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (hz : zone.val < s.zones_len.val) (owner : Slice U8) (kind : U16) (n : Dns.Name)
    (hv : Dns.Name.Valid n) (hx : wireOf owner.val = n.flat) (o : Option Usize)
    (h : responder.store.Server.cut_partner MI s zone owner kind = ok (.Ok o)) :
    PartnerOut MI s zone.val n kind o := by
  have hy0 : (owner.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      n.flat ++ [] := by simpa [wireOf] using hx
  have hlen := zoneRows_length MI hg
  obtain ⟨hzl, hzr⟩ := zone_view MI hlaw hg zone hz
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  unfold responder.store.Server.cut_partner at h
  simp only [hzr, bind_ok] at h
  obtain ⟨ob, hob, h⟩ := bind_eq_ok h
  have hbz := best_zone_max MI hlaw hg owner 0#usize n [] hv hy0 _ (s.zones_len.val + 1) none 0#usize
    0#usize ob (by omega) (by simp) (fun _ j hj => by simp at hj) hob
  have hcz : clOf MI s zone.val = fin16 ((zoneRows MI s)[zone.val]'hzl).class := clOf_eq MI s hzl
  cases ob with
  | none => simp at h
  | some best =>
    obtain ⟨hbl, hbc, -, hbmax⟩ := hbz.1 best rfl
    simp only [hoc, bind_ok] at h
    split at h
    · rename_i hne
      simp only [bne_iff_ne, ne_eq] at hne
      have hbv : best.val < s.zones_len.val := by rw [← hlen]; exact hbl
      obtain ⟨hbl', hbr⟩ := zone_view MI hlaw hg best hbv
      obtain ⟨on, hon⟩ := (hg.zoneRowsOk best.val hbl).origin
      obtain ⟨b, hb, hbiff⟩ := DnsEngineNames.zones_same_name_rfc oc owner _ 0#usize on n _ _
        hon.1 hv (drop_of_nameAt oc hov hon) hy0
      simp only [hbr, hb, bind_ok] at h
      cases b
      · simp at h
      simp only [↓reduceIte] at h
      have hnb : Dns.Name.Equiv n (orgOf MI s best.val) := by
        rw [orgOf_nameAt MI s hbl hon]; exact eqv_symm (hbiff.mp rfl)
      obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
      cases o2 with
      | none => simp at h
      | some outer =>
        simp only at h
        split at h
        · rename_i hout
          obtain ⟨hzl2, j, hj, y, on', hy, hjz, hne2, hk, hc2, hon', he⟩ :=
            delegating_spec MI hlaw hg best hbv _ ho2 outer rfl
          have hyZ : y ∈ zoneRRs MI s zone.val :=
            (mem_zoneRRs MI s _ y).mpr ⟨j, hj, by rw [hjz, hout], hy⟩
          have hyt : y.type.val = Dns.RRType.ns := by
            rw [(rrOf_fields hy).1, fin16_val, hk, NS_val]; rfl
          have hye : Dns.Name.Equiv y.name n := by
            rw [nameAt_unique hon' hon] at he; exact eqv_trans he (hbiff.mp rfl)
          have hcb : clOf MI s best.val = clOf MI s zone.val := by rw [hbc, hcz]
          have hbz' : best.val ≠ zone.val := fun he' => hne (UScalar.eq_of_val_eq he')
          unfold responder.store.delegation_data at h
          split at h
          · rename_i hk2
            simp only [ok.injEq, core.result.Result.Ok.injEq] at h
            subst h
            simp only [PartnerOut]
            exact ⟨hk2, hbl, hbz', hcb, Or.inr ⟨hnb, y, hyZ, hyt, hye⟩⟩
          · split at h
            · rename_i hk2
              simp only [ok.injEq, core.result.Result.Ok.injEq] at h
              subst h
              simp only [PartnerOut]
              exact Or.inr ⟨hk2, best.val, hbl, hbz', hcb, hnb, y, hyZ, hyt, hye⟩
            · simp at h
        · simp at h
    · rename_i heq
      simp only [bne_iff_ne, ne_eq, not_not] at heq
      obtain ⟨on, hon⟩ := (hg.zoneRowsOk zone.val hzl).origin
      have hoz : orgOf MI s zone.val = on := orgOf_nameAt MI s hzl hon
      obtain ⟨b, hb, hbiff⟩ := DnsEngineNames.zones_same_name_rfc oc owner _ 0#usize on n _ _
        hon.1 hv (drop_of_nameAt oc hov hon) hy0
      simp only [hb, bind_ok] at h
      rw [heq] at hbmax
      have hmax : ∀ j, j < (zoneRows MI s).length → clOf MI s j = clOf MI s zone.val →
          Dns.Name.AtOrBelow n (orgOf MI s j) → Dns.Name.AtOrBelow (orgOf MI s j) (orgOf MI s zone.val) →
          Dns.Name.Equiv (orgOf MI s j) (orgOf MI s zone.val) := by
        intro j hj hcj hnj hjz
        exact DnsResponderStoreShare.below_of_length hjz (hbmax j hj (by rw [hcj, hcz]) hnj)
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
        simp only [ok.injEq, core.result.Result.Ok.injEq] at h
        rw [← h]
        have hnz : Dns.Name.Equiv n (orgOf MI s zone.val) := by
          rw [hoz]; exact eqv_symm (hbiff.mp hc.2)
        cases o2 with
        | none =>
          simp only [PartnerOut]
          exact Or.inl ⟨hmax, fun _ _ j hj hjz b hb hbt hbc hbe =>
            delegating_none_rrs MI hlaw hg zone hz ho2 j hj hjz b hb hbt hbc hbe⟩
        | some other =>
          obtain ⟨hzl2, j, hj, y, on', hy, hjz, hne, hk, hc2, hon', he⟩ :=
            delegating_spec MI hlaw hg zone hz _ ho2 other rfl
          obtain ⟨hzo, hzoc⟩ := zone_of_row MI hg hj
          rw [hjz] at hzo
          simp only [PartnerOut]
          refine ⟨hc.1, hzo, fun he' => hne (UScalar.eq_of_val_eq he'), ?_,
            Or.inl ⟨hnz, y, (mem_zoneRRs MI s _ y).mpr ⟨j, hj, by rw [hjz], hy⟩, ?_, ?_⟩⟩
          · rw [clOf_eq MI s hzo, hcz]
            congr 1
            have := hzoc
            simp only [hjz] at this
            rw [this, hc2]
          · rw [(rrOf_fields hy).1, fin16_val, hk, NS_val]; rfl
          · rw [nameAt_unique hon' hon] at he; exact eqv_trans he (hbiff.mp hc.2)
      · rename_i hc
        simp only [ok.injEq, core.result.Result.Ok.injEq] at h
        subst h
        simp only [PartnerOut]
        refine Or.inl ⟨hmax, fun hk hnz => ?_⟩
        exfalso
        apply hc
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rw [hoz] at hnz
        exact ⟨hk, hbiff.mpr (eqv_symm hnz)⟩

/-- `block` keeps the invariant. -/
theorem block_good (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} (hg : StoreGood MI config s) (nm : Slice U8)
    (res : core.result.Result Unit responder.Refusal)
    (h : responder.store.Server.block MI s nm = ok (res, s')) : StoreGood MI config s' := by
  obtain ⟨hgw, hz, hr, hf⟩ := block_goodW MI hlaw (hg.toW MI none) nm res h
  exact StoreGood.ofCuts MI hgw (fun _ _ h => by cases h)
    (Cuts.of_view MI (SameView.of_frame MI (hg.toW MI none) hz hr hf) (Cuts.of_good MI hg))

end Shared

end DnsResponderStore

/-! ## RDATA comparison (`same_data`), read in place

Moved here from `DnsResponderLookupExact` and `DnsResponderLookupSets`,
names and statements unchanged, so that `add_record`'s `held` check can
say no copy of the new RR is in the zone (`StoreGood.nodup`). -/

namespace DnsResponderLookupExact

open DnsResponderStore

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-- The formats whose RDATA is one name (RFC 1035 3.3): NS, MD, MF, CNAME,
MB, MG, MR, PTR. -/
theorem name_format (k c : Nat) (hk : (2 ≤ k ∧ k ≤ 5) ∨ (7 ≤ k ∧ k ≤ 9) ∨ k = 12) :
    ∃ C : Dns.Name → Dns.RData, (∀ n, (C n).canon = C (Dns.Name.canon n)) ∧
      (∀ n, Dns.flatRData (C n) = n.flat) ∧
      ∀ r, Dns.Wire.RData.Fits (Dns.rdataFormat k c) r → ∃ n, r = C n ∧ n.Valid := by
  have key : ∀ (fmt : Dns.RDataFormat) (C : Dns.Name → Dns.RData),
      (∀ n, (C n).canon = C (Dns.Name.canon n)) → (∀ n, Dns.flatRData (C n) = n.flat) →
      (∀ r, Dns.Wire.RData.Fits fmt r → ∃ n, r = C n ∧ n.Valid) → Dns.rdataFormat k c = fmt →
      ∃ C : Dns.Name → Dns.RData, (∀ n, (C n).canon = C (Dns.Name.canon n)) ∧
        (∀ n, Dns.flatRData (C n) = n.flat) ∧
        ∀ r, Dns.Wire.RData.Fits (Dns.rdataFormat k c) r → ∃ n, r = C n ∧ n.Valid := by
    intro fmt C h1 h2 h3 hf; rw [hf]; exact ⟨C, h1, h2, h3⟩
  have ext : ∀ fmt f ns t, (fmt = .ns ∨ fmt = .md ∨ fmt = .mf ∨ fmt = .cname ∨ fmt = .mb ∨ fmt = .mg ∨
      fmt = .mr ∨ fmt = .ptr) → ¬ Dns.Wire.RData.Fits fmt (.fields f ns t) := by
    intro fmt f ns t hfm hf
    rcases hfm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (obtain ⟨-, hl, -⟩ := hf; simp [Dns.Wire.ExtLayout] at hl)
  have one : ∀ (fmt : Dns.RDataFormat) (C : Dns.Name → Dns.RData),
      (fmt = .ns ∨ fmt = .md ∨ fmt = .mf ∨ fmt = .cname ∨ fmt = .mb ∨ fmt = .mg ∨ fmt = .mr ∨ fmt = .ptr) →
      (∀ r, Dns.Wire.RData.Fits fmt r → (∃ n, r = C n ∧ n.Valid) ∨ ∃ f ns t, r = .fields f ns t) →
      ∀ r, Dns.Wire.RData.Fits fmt r → ∃ n, r = C n ∧ n.Valid := by
    intro fmt C hfm h r hr
    rcases h r hr with h | ⟨f, ns, t, rfl⟩
    · exact h
    · exact absurd hr (ext fmt f ns t hfm)
  have hk' : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 12 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key .ns .ns (fun _ => rfl) (fun _ => rfl) (one .ns .ns (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns])
  · exact key .md .md (fun _ => rfl) (fun _ => rfl) (one .md .md (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md])
  · exact key .mf .mf (fun _ => rfl) (fun _ => rfl) (one .mf .mf (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md, Dns.RRType.mf])
  · exact key .cname .cname (fun _ => rfl) (fun _ => rfl) (one .cname .cname (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by unfold Dns.rdataFormat; simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname])
  · exact key .mb .mb (fun _ => rfl) (fun _ => rfl) (one .mb .mb (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb])
  · exact key .mg .mg (fun _ => rfl) (fun _ => rfl) (one .mg .mg (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg])
  · exact key .mr .mr (fun _ => rfl) (fun _ => rfl) (one .mr .mr (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg,
        Dns.RRType.mr])
  · exact key .ptr .ptr (fun _ => rfl) (fun _ => rfl) (one .ptr .ptr (by simp) (fun r hr => by
      cases r <;> simp only [Dns.Wire.RData.Fits] at hr
      all_goals first | exact Or.inl ⟨_, rfl, hr⟩ | exact Or.inr ⟨_, _, _, rfl⟩)) (by simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns,
        Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg,
        Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr])


/-- A name at `a` of `x`, read as `zones_same_name_rfc` asks. -/
theorem drop_of_at' {x : Slice U8} {a : Nat} {b : Dns.Bytes} (h : Dns.Wire.At (wireOf x.val) a b) :
    ∃ rest, (x.val.drop a).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = b ++ rest := by
  obtain ⟨post, hp⟩ := h
  exact ⟨post, by simpa [wireOf, List.map_drop] using hp⟩

theorem name_end_at (x : Slice U8) (a : Usize) (n : Dns.Name) (hv : n.Valid)
    (h : Dns.Wire.At (wireOf x.val) a.val n.flat) (hm : a.val + n.flat.length ≤ Usize.max) :
    ∃ e, zones.name_end x a = ok e ∧ e.val = a.val + n.flat.length := by
  unfold zones.name_end
  exact name_end_loop_flat x n a hv.1 h hm

theorem rdataFormat_soa (c : Nat) : Dns.rdataFormat 6 c = .soa := by
  unfold Dns.rdataFormat
  simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa]

theorem rdataFormat_minfo (c : Nat) : Dns.rdataFormat 14 c = .minfo := by
  unfold Dns.rdataFormat
  simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa,
    Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr,
    Dns.RRType.hinfo, Dns.RRType.minfo]

theorem rdataFormat_mx (c : Nat) : Dns.rdataFormat 15 c = .mx := by
  unfold Dns.rdataFormat
  simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa,
    Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr,
    Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx]

theorem soa_shape {c : Nat} {r : Dns.RData} (h : Dns.Wire.RData.Fits (Dns.rdataFormat 6 c) r) :
    ∃ mn rn s1 s2 s3 s4 s5, r = .soa mn rn s1 s2 s3 s4 s5 ∧ mn.Valid ∧ rn.Valid := by
  rw [rdataFormat_soa] at h
  cases r <;> simp only [Dns.Wire.RData.Fits] at h
  all_goals first
    | exact ⟨_, _, _, _, _, _, _, rfl, h⟩
    | (obtain ⟨-, hl, -⟩ := h; simp [Dns.Wire.ExtLayout] at hl)

theorem minfo_shape {c : Nat} {r : Dns.RData} (h : Dns.Wire.RData.Fits (Dns.rdataFormat 14 c) r) :
    ∃ m1 m2, r = .minfo m1 m2 ∧ m1.Valid ∧ m2.Valid := by
  rw [rdataFormat_minfo] at h
  cases r <;> simp only [Dns.Wire.RData.Fits] at h
  all_goals first
    | exact ⟨_, _, rfl, h⟩
    | (obtain ⟨-, hl, -⟩ := h; simp [Dns.Wire.ExtLayout] at hl)

theorem mx_shape {c : Nat} {r : Dns.RData} (h : Dns.Wire.RData.Fits (Dns.rdataFormat 15 c) r) :
    ∃ p n, r = .mx p n ∧ n.Valid := by
  rw [rdataFormat_mx] at h
  cases r <;> simp only [Dns.Wire.RData.Fits] at h
  all_goals first
    | exact ⟨_, _, rfl, h⟩
    | (obtain ⟨-, hl, -⟩ := h; simp [Dns.Wire.ExtLayout] at hl)

theorem flat_pos (n : Dns.Name) : 0 < n.flat.length := by
  rw [Dns.Wire.length_flat]; cases n <;> simp [Dns.Name.wireLength]

end DnsResponderLookupExact

namespace DnsResponderLookupSets

open DnsResponderStore

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

theorem sameRRSet_trans {a b c : Dns.RR} (h1 : Dns.SameRRSet a b) (h2 : Dns.SameRRSet b c) :
    Dns.SameRRSet a c := by
  obtain ⟨n1, c1, t1, v1, d1⟩ := h1
  obtain ⟨n2, c2, t2, v2, d2⟩ := h2
  exact ⟨eqv_trans n1 n2, c1.trans c2, t1.trans t2, v1.trans v2,
    fun ht => (d1 ht).trans (d2 (t1 ▸ ht))⟩

theorem sameRR_trans {a b c : Dns.RR} (h1 : Dns.SameRR a b) (h2 : Dns.SameRR b c) : Dns.SameRR a c :=
  ⟨sameRRSet_trans h1.1 h2.1, h1.2.trans h2.2⟩

theorem sameRR_symm {a b : Dns.RR} (h : Dns.SameRR a b) : Dns.SameRR b a :=
  ⟨sameRRSet_symm h.1, h.2.symm⟩

theorem MX_val : responder.store.MX.val = 15 := by unfold responder.store.MX; rfl

theorem kind_eq {k : U16} {n : Nat} (hk : k.val = n) (c : U16) (hc : c.val = n) : k = c :=
  UScalar.eq_of_val_eq (by rw [hk, hc])

/-- Names whose labels have 1 to 255 octets have one flat form each. -/
theorem flat_inj_name : ∀ (n m : Dns.Name), (∀ l ∈ n, 1 ≤ l.length ∧ l.length < 256) →
    (∀ l ∈ m, 1 ≤ l.length ∧ l.length < 256) → n.flat = m.flat → n = m
  | [], [], _, _, _ => rfl
  | [], l :: ls, _, hm, h => by
    exfalso
    have hl := hm l (by simp)
    simp only [Dns.Name.flat, List.map_nil, List.flatten_nil, List.nil_append, List.map_cons, List.flatten_cons,
      List.cons_append, List.cons.injEq] at h
    have := congrArg UInt8.toNat h.1
    rw [Dns.Wire.toUInt8_toNat (by omega), show (0 : UInt8).toNat = 0 from rfl] at this
    omega
  | l :: ls, [], hn, _, h => by
    exfalso
    have hl := hn l (by simp)
    simp only [Dns.Name.flat, List.map_nil, List.flatten_nil, List.nil_append, List.map_cons, List.flatten_cons,
      List.cons_append, List.cons.injEq] at h
    have := congrArg UInt8.toNat h.1
    rw [Dns.Wire.toUInt8_toNat (by omega), show (0 : UInt8).toNat = 0 from rfl] at this
    omega
  | l :: ls, l' :: ls', hn, hm, h => by
    have hl := hn l (by simp)
    have hl' := hm l' (by simp)
    simp only [Dns.Name.flat, List.map_cons, List.flatten_cons, List.cons_append, List.cons.injEq,
      List.append_assoc] at h
    obtain ⟨h0, h1⟩ := h
    have hlen : l.length = l'.length := by
      have := congrArg UInt8.toNat h0
      rwa [Dns.Wire.toUInt8_toNat (by omega), Dns.Wire.toUInt8_toNat (by omega)] at this
    obtain ⟨rfl, hrest⟩ := List.append_inj h1 hlen
    have := flat_inj_name ls ls' (fun x hx => hn x (by simp [hx])) (fun x hx => hm x (by simp [hx]))
      (by simpa [Dns.Name.flat] using hrest)
    rw [this]

theorem canon_labels {n : Dns.Name} (hv : n.Valid) : ∀ l ∈ Dns.Name.canon n, 1 ≤ l.length ∧ l.length < 256 := by
  intro l hl
  simp only [Dns.Name.canon, List.mem_map] at hl
  obtain ⟨l0, hl0, rfl⟩ := hl
  have := hv.1 l0 hl0
  unfold Dns.Label.Valid at this
  simp only [Dns.Label.canon, List.length_map]
  omega

/-- The TYPEs whose RDATA format has a name in it. -/
theorem fmt_name_kind (T C : Nat) (f : Dns.RDataFormat)
    (hf : f = .ns ∨ f = .md ∨ f = .mf ∨ f = .cname ∨ f = .soa ∨ f = .mb ∨ f = .mg ∨ f = .mr ∨ f = .ptr ∨
      f = .minfo ∨ f = .mx)
    (h : Dns.rdataFormat T C = f) : (2 ≤ T ∧ T ≤ 9) ∨ T = 12 ∨ T = 14 ∨ T = 15 := by
  unfold Dns.rdataFormat at h
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ite_eq_iff, reduceCtorEq, false_and, and_false, or_false, false_or, and_true, true_and] at h <;>
    simp only [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
      Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
      Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx] at h <;> omega

/-- RDATA of a TYPE with no name in its format is its own `canon`. -/
theorem canon_id (k c : Nat) (hk : ¬ ((2 ≤ k ∧ k ≤ 9) ∨ k = 12 ∨ k = 14 ∨ k = 15)) {r : Dns.RData}
    (hf : Dns.Wire.RData.Fits (Dns.rdataFormat k c) r) : r.canon = r := by
  generalize hfm : Dns.rdataFormat k c = fmt at hf
  have key : ∀ f : Dns.RDataFormat, (f = .ns ∨ f = .md ∨ f = .mf ∨ f = .cname ∨ f = .soa ∨ f = .mb ∨
      f = .mg ∨ f = .mr ∨ f = .ptr ∨ f = .minfo ∨ f = .mx) → fmt ≠ f :=
    fun f hfl e => hk (fmt_name_kind k c f hfl (hfm.trans e))
  cases r <;> first | rfl | skip
  all_goals (exfalso; (cases fmt <;> simp only [Dns.Wire.RData.Fits] at hf); exact key _ (by simp) rfl)

theorem same_octets_loop_false (x y : Slice U8) (a alen b : Usize) :
    ∀ k (i : Usize), alen.val - i.val ≤ k →
      responder.store.same_octets_loop x a alen y b i = ok false →
      ∃ j, i.val ≤ j ∧ j < alen.val ∧
        Dns.octet (wireOf x.val) (a.val + j) ≠ Dns.octet (wireOf y.val) (b.val + j) := by
  intro k
  induction k with
  | zero =>
    intro i hk h
    rw [responder.store.same_octets_loop] at h
    split at h
    · rename_i hlt
      have : i.val < alen.val := by simpa using hlt
      omega
    · simp at h
  | succ k ih =>
    intro i hk h
    rw [responder.store.same_octets_loop] at h
    split at h
    · rename_i hlt
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
      obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
      have hi1v := add_val hi1
      have hi3v := add_val hi3
      obtain ⟨c1', hc1', hc1v⟩ := octet_spec x i1
      obtain ⟨c2', hc2', hc2v⟩ := octet_spec y i3
      rw [hc1', ok.injEq] at hc1; subst hc1
      rw [hc2', ok.injEq] at hc2; subst hc2
      split at h
      · rename_i hne
        simp only [bne_iff_ne, ne_eq] at hne
        refine ⟨i.val, le_rfl, by simpa using hlt, fun e => hne (UScalar.eq_of_val_eq ?_)⟩
        rw [hc1v, hc2v, hi1v, hi3v]; exact e
      · obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
        have := add_val hi5; simp at this
        obtain ⟨j, hj1, hj2, hj3⟩ := ih i5 (by omega) h
        exact ⟨j, by omega, hj2, hj3⟩
    · simp at h

/-- `same_octets` on the same octets at both places says yes. -/
theorem same_octets_eq_false (x y : Slice U8) (a alen b blen : Usize) {p : Dns.Bytes}
    (hax : Dns.Wire.At (wireOf x.val) a.val p) (hay : Dns.Wire.At (wireOf y.val) b.val p)
    (h1 : alen.val = p.length) (h2 : blen.val = p.length)
    (h : responder.store.same_octets x a alen y b blen = ok false) : False := by
  unfold responder.store.same_octets at h
  split at h
  · rename_i hne
    simp only [bne_iff_ne, ne_eq] at hne
    exact hne (UScalar.eq_of_val_eq (by omega))
  · obtain ⟨j, -, hj, hd⟩ := same_octets_loop_false x y a alen b _ 0#usize le_rfl h
    apply hd
    rw [Dns.Wire.at_octet hax (by omega : j < p.length), Dns.Wire.at_octet hay (by omega : j < p.length)]

open DnsResponderLookupExact in
/-- `same_data` saying no: the two RDATAs differ as `RData.canon` compares
them (the converse of `DnsResponderLookupExact.same_data_true`). -/
theorem same_data_false (kind : U16) (c : Nat) (x y : Slice U8) (a alen b blen : Usize) (rx ry : Dns.RData)
    (hfx : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val c) rx)
    (hfy : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val c) ry)
    (hax : Dns.Wire.At (wireOf x.val) a.val (Dns.flatRData rx)) (hlx : alen.val = (Dns.flatRData rx).length)
    (hay : Dns.Wire.At (wireOf y.val) b.val (Dns.flatRData ry)) (hly : blen.val = (Dns.flatRData ry).length)
    (hmx : a.val + alen.val ≤ Usize.max) (hmy : b.val + blen.val ≤ Usize.max)
    (hcan : rx.canon = ry.canon)
    (h : responder.store.same_data kind x a alen y b blen = ok false) : False := by
  unfold responder.store.same_data at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  unfold responder.store.one_name at hb1
  rw [ok.injEq] at hb1
  split at h
  · rename_i hb
    have hk : (2 ≤ kind.val ∧ kind.val ≤ 5) ∨ (7 ≤ kind.val ∧ kind.val ≤ 9) ∨ kind.val = 12 := by
      subst hb1; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
      rcases hb with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h3
      · left; constructor <;> scalar_tac
      · right; left; constructor <;> scalar_tac
      · right; right; rw [h3]; rfl
    obtain ⟨C, hC, hCf, hCr⟩ := name_format kind.val c hk
    obtain ⟨n1, rfl, hn1⟩ := hCr rx hfx
    obtain ⟨n2, rfl, hn2⟩ := hCr ry hfy
    rw [hCf] at hax hay
    obtain ⟨r1, hr1⟩ := drop_of_at' hax
    obtain ⟨r2, hr2⟩ := drop_of_at' hay
    obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc x y a b n1 n2 r1 r2 hn1 hn2 hr1 hr2
    rw [hres, ok.injEq] at h; subst h
    rw [hC, hC] at hcan
    have hf := congrArg Dns.flatRData hcan
    rw [hCf, hCf] at hf
    exact absurd (hiff.mpr (flat_inj_name _ _ (canon_labels hn1) (canon_labels hn2) hf)) (by simp)
  · rename_i hb
    have hnb : ¬ ((2 ≤ kind.val ∧ kind.val ≤ 5) ∨ (7 ≤ kind.val ∧ kind.val ≤ 9) ∨ kind.val = 12) := by
      subst hb1; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at hb
      obtain ⟨⟨h1, h2⟩, h3⟩ := hb
      intro hk
      rcases hk with ⟨k1, k2⟩ | ⟨k1, k2⟩ | k3
      · exact h1 (by scalar_tac) (by scalar_tac)
      · exact h2 (by scalar_tac) (by scalar_tac)
      · exact h3 (by scalar_tac)
    split at h
    · rename_i hsm
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hsm
      have hk6 : kind.val = 6 ∨ kind.val = 14 := by
        rcases hsm with h1 | h1
        · left; rw [h1]; exact SOA_val
        · right; rw [h1]; rfl
      unfold responder.store.same_two_names at h
      obtain ⟨c1, hc1, h⟩ := bind_eq_ok h
      rcases hk6 with hk6 | hk6
      · -- SOA: two names and five numbers
        rw [hk6] at hfx hfy
        obtain ⟨mn, rn, s1, s2, s3, s4, s5, rfl, hmn, hrn⟩ := soa_shape hfx
        obtain ⟨mn', rn', t1, t2, t3, t4, t5, rfl, hmn', hrn'⟩ := soa_shape hfy
        simp only [Dns.RData.canon, Dns.RData.soa.injEq] at hcan
        obtain ⟨hcm, hrm, rfl, rfl, rfl, rfl, rfl⟩ := hcan
        simp only [Dns.flatRData, List.append_assoc] at hax hay hlx hly
        obtain ⟨hax1, hax2⟩ := Dns.Wire.at_append.mp hax
        obtain ⟨hax2, hax3⟩ := Dns.Wire.at_append.mp hax2
        obtain ⟨hay1, hay2⟩ := Dns.Wire.at_append.mp hay
        obtain ⟨hay2, hay3⟩ := Dns.Wire.at_append.mp hay2
        obtain ⟨r1, hr1⟩ := drop_of_at' hax1
        obtain ⟨r2, hr2⟩ := drop_of_at' hay1
        obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc x y a b mn mn' r1 r2 hmn hmn' hr1 hr2
        rw [hres, ok.injEq] at hc1; subst hc1
        split at h
        swap
        · rename_i hf1; exact absurd (hiff.mpr hcm) hf1
        rename_i hc1
        obtain ⟨a2, ha2, ha2v⟩ := name_end_at x a mn hmn hax1 (by simp only [List.length_append] at hlx; omega)
        obtain ⟨b2, hb2, hb2v⟩ := name_end_at y b mn' hmn' hay1 (by simp only [List.length_append] at hly; omega)
        obtain ⟨a2', ha2', h⟩ := bind_eq_ok h
        rw [ha2, ok.injEq] at ha2'; subst ha2'
        obtain ⟨b2', hb2', h⟩ := bind_eq_ok h
        rw [hb2, ok.injEq] at hb2'; subst hb2'
        rw [← ha2v] at hax2 hax3; rw [← hb2v] at hay2 hay3
        obtain ⟨q1, hq1⟩ := drop_of_at' hax2
        obtain ⟨q2, hq2⟩ := drop_of_at' hay2
        obtain ⟨res2, hres2, hiff2⟩ := DnsEngineNames.zones_same_name_rfc x y a2 b2 rn rn' q1 q2 hrn hrn' hq1 hq2
        obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
        rw [hres2, ok.injEq] at hc2; subst hc2
        split at h
        swap
        · rename_i hf2; exact absurd (hiff2.mpr hrm) hf2
        rename_i hc2
        split at h
        · rename_i h14; exfalso
          have : kind.val = 14 := by rw [h14]; rfl
          omega
        obtain ⟨a3, ha3, ha3v⟩ := name_end_at x a2 rn hrn hax2
          (by simp only [List.length_append] at hlx; omega)
        obtain ⟨b3, hb3, hb3v⟩ := name_end_at y b2 rn' hrn' hay2
          (by simp only [List.length_append] at hly; omega)
        obtain ⟨a3', ha3', h⟩ := bind_eq_ok h
        rw [ha3, ok.injEq] at ha3'; subst ha3'
        obtain ⟨b3', hb3', h⟩ := bind_eq_ok h
        rw [hb3, ok.injEq] at hb3'; subst hb3'
        obtain ⟨i, hi, h⟩ := bind_eq_ok h
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
        obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
        have hiv := sub_val hi
        have hi1v := sub_val hi1
        have hi2v := sub_val hi2
        have hi3v := sub_val hi3
        rw [← ha3v] at hax3; rw [← hb3v] at hay3
        simp only [List.length_append] at hlx hly
        exact same_octets_eq_false x y a3 i1 b3 i3 hax3 hay3 (by omega) (by omega) h
      · -- MINFO: two names
        rw [hk6] at hfx hfy
        obtain ⟨m1, m2, rfl, hm1, hm2⟩ := minfo_shape hfx
        obtain ⟨m1', m2', rfl, hm1', hm2'⟩ := minfo_shape hfy
        simp only [Dns.RData.canon, Dns.RData.minfo.injEq] at hcan
        obtain ⟨hcm, hrm⟩ := hcan
        simp only [Dns.flatRData] at hax hay hlx hly
        obtain ⟨hax1, hax2⟩ := Dns.Wire.at_append.mp hax
        obtain ⟨hay1, hay2⟩ := Dns.Wire.at_append.mp hay
        obtain ⟨r1, hr1⟩ := drop_of_at' hax1
        obtain ⟨r2, hr2⟩ := drop_of_at' hay1
        obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc x y a b m1 m1' r1 r2 hm1 hm1' hr1 hr2
        rw [hres, ok.injEq] at hc1; subst hc1
        split at h
        swap
        · rename_i hf1; exact absurd (hiff.mpr hcm) hf1
        rename_i hc1
        obtain ⟨a2, ha2, ha2v⟩ := name_end_at x a m1 hm1 hax1 (by simp only [List.length_append] at hlx; omega)
        obtain ⟨b2, hb2, hb2v⟩ := name_end_at y b m1' hm1' hay1 (by simp only [List.length_append] at hly; omega)
        obtain ⟨a2', ha2', h⟩ := bind_eq_ok h
        rw [ha2, ok.injEq] at ha2'; subst ha2'
        obtain ⟨b2', hb2', h⟩ := bind_eq_ok h
        rw [hb2, ok.injEq] at hb2'; subst hb2'
        rw [← ha2v] at hax2; rw [← hb2v] at hay2
        obtain ⟨q1, hq1⟩ := drop_of_at' hax2
        obtain ⟨q2, hq2⟩ := drop_of_at' hay2
        obtain ⟨res2, hres2, hiff2⟩ := DnsEngineNames.zones_same_name_rfc x y a2 b2 m2 m2' q1 q2 hm2 hm2' hq1 hq2
        obtain ⟨c2, hc2, h⟩ := bind_eq_ok h
        rw [hres2, ok.injEq] at hc2; subst hc2
        split at h
        swap
        · rename_i hf2; exact absurd (hiff2.mpr hrm) hf2
        rename_i hc2
        split at h
        · simp at h
        · rename_i hn14; exact hn14 (kind_eq hk6 14#u16 (by simp))
    · rename_i hsm
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsm
      split at h
      · -- MX: a preference and a name
        rename_i hmx15
        have hk15 : kind.val = 15 := by rw [hmx15]; unfold responder.store.MX; rfl
        rw [hk15] at hfx hfy
        obtain ⟨p, n, rfl, hn⟩ := mx_shape hfx
        obtain ⟨p', n', rfl, hn'⟩ := mx_shape hfy
        simp only [Dns.RData.canon, Dns.RData.mx.injEq] at hcan
        obtain ⟨rfl, hcm⟩ := hcan
        simp only [Dns.flatRData] at hax hay hlx hly
        have hbl : ∀ q : Fin (2 ^ 16), (Dns.beBytes 2 q.val).length = 2 := fun q => by simp [Dns.Wire.length_beBytes]
        simp only [List.length_append, hbl] at hlx hly
        have hp1 := flat_pos n
        have hp2 := flat_pos n'
        unfold responder.store.same_mx at h
        split at h
        · rename_i hsmall
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hsmall
          exfalso
          rcases hsmall with h1 | h1 <;> scalar_tac
        obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
        obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
        obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
        obtain ⟨o3, ho3, h⟩ := bind_eq_ok h
        obtain ⟨b1', hb1', h⟩ := bind_eq_ok h
        obtain ⟨o4, ho4, h⟩ := bind_eq_ok h
        have ha1v := add_val ha1
        have hb1v := add_val hb1'
        obtain ⟨o1', ho1', ho1v⟩ := octet_spec x a
        obtain ⟨o2', ho2', ho2v⟩ := octet_spec y b
        obtain ⟨o3', ho3', ho3v⟩ := octet_spec x a1
        obtain ⟨o4', ho4', ho4v⟩ := octet_spec y b1'
        rw [ho1', ok.injEq] at ho1; subst ho1
        rw [ho2', ok.injEq] at ho2; subst ho2
        rw [ho3', ok.injEq] at ho3; subst ho3
        rw [ho4', ok.injEq] at ho4; subst ho4
        split at h
        · rename_i hne
          exfalso
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hne
          obtain ⟨hax1, -⟩ := Dns.Wire.at_append.mp hax
          obtain ⟨hay1, -⟩ := Dns.Wire.at_append.mp hay
          have hb2 : 0 < (Dns.beBytes 2 p.val).length := by rw [hbl]; omega
          have hb2' : 1 < (Dns.beBytes 2 p.val).length := by rw [hbl]; omega
          have e0x := Dns.Wire.at_octet hax1 hb2
          have e0y := Dns.Wire.at_octet hay1 hb2
          have e1x := Dns.Wire.at_octet hax1 hb2'
          have e1y := Dns.Wire.at_octet hay1 hb2'
          have ha1' : a1.val = a.val + 1 := by rw [ha1v]; rfl
          have hb1'' : b1'.val = b.val + 1 := by rw [hb1v]; rfl
          rcases hne with hne | hne
          · exact hne (UScalar.eq_of_val_eq (by rw [ho1v, ho2v]; simpa using e0x.trans e0y.symm))
          · exact hne (UScalar.eq_of_val_eq (by rw [ho3v, ho4v, ha1', hb1'']; exact e1x.trans e1y.symm))
        rename_i hne
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hne
        obtain ⟨he0, he1⟩ := hne
        obtain ⟨a6, ha6, h⟩ := bind_eq_ok h
        obtain ⟨b6, hb6, h⟩ := bind_eq_ok h
        have ha6v := add_val ha6
        have hb6v := add_val hb6
        obtain ⟨hax1, hax2⟩ := Dns.Wire.at_append.mp hax
        obtain ⟨hay1, hay2⟩ := Dns.Wire.at_append.mp hay
        rw [hbl] at hax2 hay2
        have ha6' : a6.val = a.val + 2 := by rw [ha6v]; rfl
        have hb6' : b6.val = b.val + 2 := by rw [hb6v]; rfl
        rw [← ha6'] at hax2; rw [← hb6'] at hay2
        obtain ⟨q1, hq1⟩ := drop_of_at' hax2
        obtain ⟨q2, hq2⟩ := drop_of_at' hay2
        obtain ⟨res, hres, hiff⟩ := DnsEngineNames.zones_same_name_rfc x y a6 b6 n n' q1 q2 hn hn' hq1 hq2
        rw [hres, ok.injEq] at h; subst h
        exact absurd (hiff.mpr hcm) (by simp)
      · -- every other TYPE: the same octets
        rename_i hnmx
        have h6 : kind.val ≠ 6 := fun e => hsm.1 (kind_eq e _ SOA_val)
        have h14 : kind.val ≠ 14 := fun e => hsm.2 (kind_eq e 14#u16 (by simp))
        have h15 : kind.val ≠ 15 := fun e => hnmx (kind_eq e _ MX_val)
        have hkn : ¬ ((2 ≤ kind.val ∧ kind.val ≤ 9) ∨ kind.val = 12 ∨ kind.val = 14 ∨ kind.val = 15) := by
          omega
        rw [canon_id _ _ hkn hfx, canon_id _ _ hkn hfy] at hcan
        subst hcan
        exact same_octets_eq_false x y a alen b blen hax hay hlx hly h

end DnsResponderLookupSets

namespace DnsResponderStore

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ## `add_record` -/

section AddRecord

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- What the store needs of `Server::encodable`: it writes only the stage, in
place, and the scratch; and what it accepts is RDATA the spec decodes, its
octets as the encoder writes them, when the owner is a valid name in line.
`encodableSound` proves it. -/
def EncodableSound : Prop :=
  ∀ (s s' : responder.Server M Z R B O S X) (owner owner_len : Usize) (kind cls : U16)
    (data data_len : Usize) (b : Bool),
    responder.store.Server.encodable MI s owner owner_len kind cls data data_len = ok (b, s') →
    (∃ t sc, s' = { s with arenas := { s.arenas with stage := t, sections := s.arenas.sections }, scratch := sc } ∧
      ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st' ∧ st'.length = st.length) ∧
    (b = true → data.val + data_len.val ≤ (octetsOf MI s).length →
      ∀ n : Dns.Name, n.Valid → owner_len.val = n.flat.length →
      Dns.slice (octetsOf MI s) owner.val owner_len.val = n.flat →
      owner.val + owner_len.val ≤ (octetsOf MI s).length →
      (octetsOf MI s).length + 32 ≤ Usize.max →
      ∃ rd tbl, Dns.decodeRData (octetsOf MI s) false [] (Dns.rdataFormat kind.val cls.val) data.val
          (data.val + data_len.val) = .ok (rd, tbl) ∧
        Dns.slice (octetsOf MI s) data.val data_len.val = Dns.flatRData rd ∧ data_len.val < 2 ^ 16)

/-- `Server::encodable` meets `EncodableSound` (`DnsResponderEncodable.encodable_spec`). -/
theorem encodableSound (hlaw : DnsResponderArena.MemoryLawful MI) : EncodableSound MI :=
  fun s s' owner owner_len kind cls data data_len b h =>
    have hs := DnsResponderEncodable.encodable_spec MI hlaw s s' owner owner_len kind cls data data_len b h
    ⟨hs.1, fun hb _ => hs.2 hb⟩

/-- What a refused call leaves as it was: every arena but the octets past
the mark and the stage's contents, every count, and the configuration. -/
structure Kept (s s' : responder.Server M Z R B O S X) : Prop where
  records : s'.arenas.records = s.arenas.records
  zones : s'.arenas.zones = s.arenas.zones
  blocked : s'.arenas.blocked = s.arenas.blocked
  sections : s'.arenas.sections = s.arenas.sections
  records_len : s'.records_len = s.records_len
  zones_len : s'.zones_len = s.zones_len
  blocked_len : s'.blocked_len = s.blocked_len
  octets_len : s'.octets_len = s.octets_len
  config : s'.config = s.config
  octets : Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val
  octets_length : (octetsOf MI s').length = (octetsOf MI s).length
  stage : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
    ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s'.arenas.stage = ok st' ∧
      st'.length = st.length

theorem Kept.refl {s : responder.Server M Z R B O S X} (h : s.octets_len.val ≤ (octetsOf MI s).length) :
    Kept MI s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨h, h, rfl⟩, rfl, fun st hst => ⟨st, hst, rfl⟩⟩

/-- What every `add_record` keeps: the zone rows, and the octets below the
mark, which does not go back. -/
structure Grows (s s' : responder.Server M Z R B O S X) : Prop where
  zones : s'.arenas.zones = s.arenas.zones
  zones_len : s'.zones_len = s.zones_len
  octets : Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val
  mark : s.octets_len.val ≤ s'.octets_len.val

theorem Kept.grows {s s' : responder.Server M Z R B O S X} (h : Kept MI s s') : Grows MI s s' :=
  ⟨h.zones, h.zones_len, h.octets, by rw [h.octets_len]⟩

theorem frame_trans {o o1 o2 : Dns.Bytes} {m m1 : Nat} (h1 : Frame o o1 m) (h2 : Frame o1 o2 m1)
    (hm : m ≤ m1) : Frame o o2 m := by
  obtain ⟨a1, b1, c1⟩ := h1
  obtain ⟨a2, b2, c2⟩ := h2
  refine ⟨a1, by omega, ?_⟩
  rw [c1, show o1.take m = (o1.take m1).take m by rw [List.take_take, Nat.min_eq_left hm], c2,
    List.take_take, Nat.min_eq_left hm]

/-- After the two appends of `add_record`: the invariant, the octets kept below
the old mark, and the owner and RDATA in place. -/
theorem two_appends (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s1 s2 : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x y : Slice U8)
    (at1 at2 : Usize)
    (h1 : responder.store.Server.append MI s x = ok (.Ok at1, s1))
    (h2 : responder.store.Server.append MI s1 y = ok (.Ok at2, s2)) :
    StoreGoodW MI w config s2 ∧ at1 = s.octets_len ∧ at2.val = s.octets_len.val + x.length ∧
    s2.octets_len.val = s.octets_len.val + x.length + y.length ∧
    Frame (octetsOf MI s) (octetsOf MI s2) s.octets_len.val ∧
    Dns.slice (octetsOf MI s2) s.octets_len.val x.length = wireOf x.val ∧
    Dns.slice (octetsOf MI s2) at2.val y.length = wireOf y.val ∧
    s2.octets_len.val ≤ (octetsOf MI s2).length ∧
    s2.zones_len = s.zones_len ∧ s2.records_len = s.records_len ∧ s2.config = s.config ∧
    s2.arenas.zones = s.arenas.zones ∧ s2.arenas.records = s.arenas.records ∧
    s2.arenas.blocked = s.arenas.blocked ∧ s2.blocked_len = s.blocked_len ∧
    s2.arenas.stage = s.arenas.stage ∧ s2.arenas.sections = s.arenas.sections ∧
    (∀ z, zoneRRs MI s2 z = zoneRRs MI s z) ∧ (dataOf MI s2) = dataOf MI s ∧
    DnsResponderRun.zoneRows MI s2 = DnsResponderRun.zoneRows MI s ∧
    recordRows MI s2 = recordRows MI s ∧ blockedRows MI s2 = blockedRows MI s ∧
    (∀ z zr, zr ∈ DnsResponderRun.zoneRows MI s → zoneOf MI s2 z zr = zoneOf MI s z zr) ∧
    s2 = { s with octets_len := s2.octets_len, arenas := { s.arenas with octets := s2.arenas.octets } } ∧
    (octetsOf MI s2).length = (octetsOf MI s).length := by
  have hmark := hg.sizes.octets
  obtain ⟨t1, n1, rfl, hl1, rfl, hn1, ho1⟩ := append_spec MI hlaw.2.2.2.1 s _ x _ h1
  have hroom1 : s.octets_len.val + x.length ≤ (octetsOf MI s).length := by
    have := hl1; rw [ho1] at this
    simp only [List.length_append, List.length_take, List.length_drop, wireOf, List.length_map] at this
    simp only [Slice.length]; omega
  have ho1' : octetsOf MI { s with octets_len := n1, arenas := { s.arenas with octets := t1 } } =
      (octetsOf MI s).take s.octets_len.val ++ wireOf x.val ++
        (octetsOf MI s).drop (s.octets_len.val + (wireOf x.val).length) := by
    rw [ho1]; simp [wireOf, Slice.length]
  obtain ⟨hf1, hlen1, hsl1⟩ := frame_of_append ho1' (by simp [wireOf]; exact hroom1)
  have hg1 := good_of_octets MI hg t1 n1 hf1 (by omega) hl1 (by omega)
  set s1 := ({ s with octets_len := n1, arenas := { s.arenas with octets := t1 } } :
    responder.Server M Z R B O S X) with hs1
  obtain ⟨t2, n2, rfl, hl2, hat2, hn2, ho2⟩ := append_spec MI hlaw.2.2.2.1 s1 _ y _ h2
  have hm1 : s1.octets_len.val ≤ (octetsOf MI s1).length := by
    rw [hl1]; have e : s1.octets_len = n1 := by rw [hs1]
    rw [e]; omega
  have hroom2 : s1.octets_len.val + y.length ≤ (octetsOf MI s1).length := by
    have := hl2; rw [ho2] at this
    simp only [List.length_append, List.length_take, List.length_drop, wireOf, List.length_map] at this
    simp only [Slice.length]; omega
  have ho2' : octetsOf MI { s1 with octets_len := n2, arenas := { s1.arenas with octets := t2 } } =
      (octetsOf MI s1).take s1.octets_len.val ++ wireOf y.val ++
        (octetsOf MI s1).drop (s1.octets_len.val + (wireOf y.val).length) := by
    rw [ho2]; simp [wireOf, Slice.length]
  obtain ⟨hf2, hlen2, hsl2⟩ := frame_of_append ho2' (by simp [wireOf]; exact hroom2)
  have hn1v : s1.octets_len.val = s.octets_len.val + x.length := hn1
  have hg2 := good_of_octets MI hg1 t2 n2 hf2 (by omega) hl2 (by rw [hl1]; omega)
  have hf12 := frame_trans hf1 hf2 (by omega)
  obtain ⟨-, hzr1, hzo1, hd1⟩ := dataOf_frame MI (s := s) (s' := s1) hg rfl rfl hf1
  obtain ⟨-, hzr2, hzo2, hd2⟩ := dataOf_frame MI (s := s1)
    (s' := { s1 with octets_len := n2, arenas := { s1.arenas with octets := t2 } }) hg1 rfl rfl hf2
  have hat2v : at2.val = s.octets_len.val + x.length := by rw [hat2]; exact hn1v
  refine ⟨hg2, rfl, hat2v, by rw [hn2, hn1v], hf12, ?_, ?_, by rw [hl2, hl1, hn2, hn1v]; omega,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun z => (hzr2 z).trans (hzr1 z), hd2.trans hd1,
    rfl, rfl, rfl, fun z zr => ?_, rfl, by rw [hl2, hl1]⟩
  · rw [← slice_frame hf2 (by omega)]
    simp only [wireOf, List.length_map] at hsl1
    exact hsl1
  · simp only [wireOf, List.length_map] at hsl2
    rw [hat2]
    exact hsl2
  · intro hm
    rw [hzo2 z zr hm, hzo1 z zr hm]

/-- The first append of `add_record` done and the second refused: the mark
goes back, the invariant holds. -/
theorem append_then_err (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s1 s2 : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x y : Slice U8)
    (at1 : Usize) (why : responder.Refusal)
    (h1 : responder.store.Server.append MI s x = ok (.Ok at1, s1))
    (h2 : responder.store.Server.append MI s1 y = ok (.Err why, s2)) :
    StoreGoodW MI w config { s2 with octets_len := s.octets_len } := by
  have hmark := hg.sizes.octets
  obtain ⟨t1, n1, hs1, hl1, -, hn1, ho1⟩ := append_spec MI hlaw.2.2.2.1 s _ x _ h1
  obtain ⟨t2, n2, hs2, hl2, -, -, ho2⟩ := append_spec MI hlaw.2.2.2.1 s1 _ y _ h2
  have hroom1 : s.octets_len.val + x.length ≤ (octetsOf MI s).length := by
    have := hl1; rw [ho1] at this
    simp only [List.length_append, List.length_take, List.length_drop, wireOf, List.length_map] at this
    simp only [Slice.length]; omega
  have ho1' : octetsOf MI s1 = (octetsOf MI s).take s.octets_len.val ++ wireOf x.val ++
      (octetsOf MI s).drop (s.octets_len.val + (wireOf x.val).length) := by
    rw [ho1]; simp [wireOf, Slice.length]
  obtain ⟨hf1, -, -⟩ := frame_of_append ho1' (by simp [wireOf]; exact hroom1)
  have he : ({ s2 with octets_len := s.octets_len } : responder.Server M Z R B O S X) =
      { s with octets_len := s.octets_len, arenas := { s.arenas with octets := t2 } } := by
    rw [hs2, hs1]
  rw [he]
  have ho : octetsOf MI { s with octets_len := s.octets_len, arenas := { s.arenas with octets := t2 } } =
      octetsOf MI s2 := by rw [hs2]; rfl
  refine good_of_octets MI hg t2 s.octets_len ?_ (le_refl _) ?_ hmark
  · rw [ho, ho2]; exact hf1
  · rw [ho, hl2, hl1]

/-- The first append of `add_record` done and the second refused: nothing
read changed. -/
theorem append_then_err_kept (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s1 s2 : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (x y : Slice U8) (at1 : Usize) (why : responder.Refusal)
    (h1 : responder.store.Server.append MI s x = ok (.Ok at1, s1))
    (h2 : responder.store.Server.append MI s1 y = ok (.Err why, s2)) :
    Kept MI s { s2 with octets_len := s.octets_len } := by
  have hmark := hg.sizes.octets
  obtain ⟨t1, n1, hs1, hl1, -, hn1, ho1⟩ := append_spec MI hlaw.2.2.2.1 s _ x _ h1
  obtain ⟨t2, n2, hs2, hl2, -, -, ho2⟩ := append_spec MI hlaw.2.2.2.1 s1 _ y _ h2
  have hroom1 : s.octets_len.val + x.length ≤ (octetsOf MI s).length := by
    have := hl1; rw [ho1] at this
    simp only [List.length_append, List.length_take, List.length_drop, wireOf, List.length_map] at this
    simp only [Slice.length]; omega
  have ho1' : octetsOf MI s1 = (octetsOf MI s).take s.octets_len.val ++ wireOf x.val ++
      (octetsOf MI s).drop (s.octets_len.val + (wireOf x.val).length) := by
    rw [ho1]; simp [wireOf, Slice.length]
  obtain ⟨hf1, -, -⟩ := frame_of_append ho1' (by simp [wireOf]; exact hroom1)
  have ho : octetsOf MI { s2 with octets_len := s.octets_len } = octetsOf MI s1 := by
    rw [← ho2]; rfl
  have hframe : Frame (octetsOf MI s) (octetsOf MI { s2 with octets_len := s.octets_len })
      s.octets_len.val := by rw [ho]; exact hf1
  have hlen : (octetsOf MI { s2 with octets_len := s.octets_len }).length = (octetsOf MI s).length := by
    rw [ho, hl1]
  subst hs2; subst hs1
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hframe, hlen, fun st hst => ⟨st, hst, rfl⟩⟩

/-- The new row's RR facts on a state whose octets hold the owner and RDATA
in place. -/
theorem new_rowOk {o : Dns.Bytes} {lim : Nat} {zs : List responder.ZoneRow}
    (row : responder.RecordRow) (n : Dns.Name) (rd : Dns.RData) (tbl : Dns.Table)
    (hv : Dns.Name.Valid n) (hown : Dns.slice o row.owner.val row.owner_len.val = n.flat)
    (hol : row.owner_len.val = n.flat.length) (holim : row.owner.val + row.owner_len.val ≤ lim)
    (hdec : Dns.decodeRData o false [] (Dns.rdataFormat row.kind.val row.class.val) row.data.val
      (row.data.val + row.data_len.val) = .ok (rd, tbl))
    (hfl : Dns.slice o row.data.val row.data_len.val = Dns.flatRData rd)
    (hdlim : row.data.val + row.data_len.val ≤ lim)
    (hz : (zs[row.zone.val]?).map responder.ZoneRow.class = some row.class)
    (httl : row.ttl.val < 2 ^ 31) (hk : ZoneType row.kind.val) (hrl : row.data_len.val < 2 ^ 16) :
    RowOk o lim zs row ⟨n, fin16 row.kind, fin16 row.class, fin32 row.ttl, rd⟩ := by
  have hna : NameAt o lim row.owner.val row.owner_len.val n := ⟨hv, hol, holim, hown⟩
  refine ⟨?_, hna, hdlim, hfl, hz, httl, hk, hrl⟩
  unfold rrOf
  rw [nameAt_of hna, hdec]

/-- `held` saying yes: zone `zone` has a row of TYPE `kind` owned by the name. -/
theorem held_true (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (owner : Slice U8) (kind : U16) (data : Slice U8) (n : Dns.Name) (hv : Dns.Name.Valid n)
    (hx : wireOf owner.val = n.flat) :
    ∀ k (i : Usize), s.records_len.val - i.val ≤ k →
      responder.store.Server.held_loop MI s zone owner kind data i = ok true →
      ∃ j, ∃ hj : j < (recordRows MI s).length, ∃ y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
        ((recordRows MI s)[j]'hj).zone = zone ∧ ((recordRows MI s)[j]'hj).kind = kind ∧
        Dns.Name.Equiv y.name n := by
  have hy0 : (owner.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      n.flat ++ [] := by simpa [wireOf] using hx
  intro k
  induction k with
  | zero =>
    intro i hk h
    rw [responder.store.Server.held_loop] at h
    have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
    simp [this] at h
  | succ k ih =>
    intro i hk h
    rw [responder.store.Server.held_loop] at h
    by_cases hlt : i < s.records_len
    swap
    · simp [hlt] at h
    have hi : i.val < s.records_len.val := by simpa using hlt
    obtain ⟨hil, y, b, hrec, hy, hown, hbv⟩ := owned_by_spec MI hlaw hg i hi owner 0#usize n [] hv hy0
    obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.held_loop MI s zone owner kind data) i
      (records_room hi)
    simp only [hlt, ↓reduceIte, hrec, bind_ok] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨oc, hoc, -⟩ := octets_ok MI hlaw s
      rw [hoc, bind_ok, hown, bind_ok] at h
      obtain ⟨b1, -, h⟩ := bind_eq_ok h
      by_cases hb : (b && b1) = true
      · simp only [Bool.and_eq_true] at hb
        exact ⟨i.val, hil, y, hy.rr, hc.1, hc.2, hbv.mp hb.1⟩
      · rw [ite_f hb] at h
        exact ih i1 (by omega) (by rw [← hnext]; exact h)
    · exact ih i1 (by omega) (by rw [← hnext]; exact h)

/-- A row's RR's RDATA fits the format of the row's TYPE and CLASS. -/
theorem rowOk_fits {o : Dns.Bytes} {lim : Nat} {zs : List responder.ZoneRow}
    {r : responder.RecordRow} {x : Dns.RR} (h : RowOk o lim zs r x) (hlim : lim ≤ o.length) :
    Dns.Wire.RData.Fits (Dns.rdataFormat r.kind.val r.class.val) x.rdata := by
  have hrr := h.rr
  unfold rrOf at hrr
  split at hrr
  · rename_i nn dd tt hnn hdd
    simp only [Option.some.injEq] at hrr
    rw [← hrr]
    have hdl := h.data
    exact DnsEncFlat.decodeRData_fits _ false _ hdd (by omega) (by omega)
  · cases hrr

/-- `held` saying no: no row of zone `zone` from `i` on holds a copy of the
RR `x` (owner `n`, the TYPE `kind`, RDATA `data`) as RFC 2181 5 compares RRs. -/
theorem held_false (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (owner : Slice U8) (kind : U16) (data : Slice U8) (n : Dns.Name) (hv : Dns.Name.Valid n)
    (hx : wireOf owner.val = n.flat) (x : Dns.RR) (hxn : Dns.Name.Equiv x.name n)
    (hxt : x.type = fin16 kind) (cls : U16)
    (hxf : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val cls.val) x.rdata)
    (hxd : wireOf data.val = Dns.flatRData x.rdata)
    (hcls : ∀ (hz : zone.val < (DnsResponderRun.zoneRows MI s).length),
      ((DnsResponderRun.zoneRows MI s)[zone.val]'hz).class = cls) :
    ∀ k (i : Usize), s.records_len.val - i.val ≤ k →
      responder.store.Server.held_loop MI s zone owner kind data i = ok false →
      ∀ j (hj : j < (recordRows MI s).length), i.val ≤ j → ∀ y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
        ((recordRows MI s)[j]'hj).zone = zone → ¬ Dns.SameRR y x := by
  have hy0 : (owner.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      n.flat ++ [] := by simpa [wireOf] using hx
  intro k
  induction k with
  | zero =>
    intro i hk h j hj hij
    have := recordRows_length MI hg
    omega
  | succ k ih =>
    intro i hk h j hj hij y hy hjz hs
    rw [responder.store.Server.held_loop] at h
    by_cases hlt : i < s.records_len
    swap
    · have := recordRows_length MI hg
      have : ¬ i.val < s.records_len.val := by simpa using hlt
      omega
    have hi : i.val < s.records_len.val := by simpa using hlt
    obtain ⟨i1, hi1, hnext⟩ := next_ok (responder.store.Server.held_loop MI s zone owner kind data) i
      (records_room hi)
    rcases Nat.lt_or_eq_of_le hij with hij' | hije
    · -- a later row: the loop goes on past row `i` (or says yes, which it did not)
      obtain ⟨hil, y', b, hrec, hy', hown, hbv⟩ := owned_by_spec MI hlaw hg i hi owner 0#usize n [] hv hy0
      simp only [hlt, ↓reduceIte, hrec, bind_ok] at h
      split at h
      · obtain ⟨oc, hoc, -⟩ := octets_ok MI hlaw s
        rw [hoc, bind_ok, hown, bind_ok] at h
        obtain ⟨b1, -, h⟩ := bind_eq_ok h
        by_cases hb : (b && b1) = true
        · rw [ite_t hb] at h; simp at h
        · rw [ite_f hb] at h
          exact ih i1 (by omega) (by rw [← hnext]; exact h) j hj (by omega) y hy hjz hs
      · exact ih i1 (by omega) (by rw [← hnext]; exact h) j hj (by omega) y hy hjz hs
    · -- row `i` itself: `same_data` said no, but the RDATA compare the same
      subst hije
      obtain ⟨hil, y', b, hrec, hy', hown, hbv⟩ := owned_by_spec MI hlaw hg i hi owner 0#usize n [] hv hy0
      have hyy : y' = y := Option.some.inj (hy'.rr.symm.trans hy)
      subst y'
      obtain ⟨hyt, hyc, -⟩ := rrOf_fields hy
      have hk : ((recordRows MI s)[i.val]'hj).kind = kind :=
        fin16_inj (by rw [← hyt, ← hxt]; exact hs.1.2.2.1)
      have hb : b = true := hbv.mpr (eqv_trans hs.1.1 hxn)
      simp only [hlt, ↓reduceIte, hrec, bind_ok, hjz, hk, and_self, decide_true, Bool.and_self] at h
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      rw [hoc, bind_ok, hown, bind_ok] at h
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      cases b1
      swap
      · simp [hb] at h
      -- the row's class is the zone's
      have hzl : zone.val < (DnsResponderRun.zoneRows MI s).length := by
        have hz := hy'.zone
        rw [hjz] at hz
        by_contra hn
        rw [List.getElem?_eq_none (by omega)] at hz
        simp at hz
      have hrc : ((recordRows MI s)[i.val]'hj).class = cls := by
        have hz := hy'.zone
        rw [hjz, List.getElem?_eq_getElem hzl, Option.map_some, Option.some.injEq] at hz
        rw [← hz, hcls hzl]
      have hfy := rowOk_fits hy' hg.sizes.octets
      rw [hrc] at hfy
      have hdl := hy'.data
      have hom := hg.sizes.octets
      have hmx : ((recordRows MI s)[i.val]'hj).data.val + ((recordRows MI s)[i.val]'hj).data_len.val ≤
          Usize.max := by
        have h1 := oc.property; rw [hov] at hom; simp only [wireOf, List.length_map] at hom; omega
      refine DnsResponderLookupSets.same_data_false kind cls.val oc
        data ((recordRows MI s)[i.val]'hj).data ((recordRows MI s)[i.val]'hj).data_len 0#usize
        (Slice.len data) y.rdata x.rdata (by rw [← hk]; exact hfy) hxf ?_ ?_ ?_ ?_ hmx ?_ hs.2 hb1
      · rw [← hov]; exact at_of_slice (by rw [hy'.flat])
      · have := congrArg List.length hy'.flat
        simp only [Dns.slice, List.length_take, List.length_drop] at this
        omega
      · exact ⟨[], by simp [hxd]⟩
      · have := congrArg List.length hxd
        simp only [wireOf, List.length_map] at this
        simp only [Slice.len_val, Slice.length]; exact this
      · scalar_tac

/-- What `add_record` leaves besides the invariant: accepted, the zone holds
an RR of the record's TYPE owned by its owner; refused, nothing read changed
(`Kept`). -/
structure AddOut (s s' : responder.Server M Z R B O S X) (zone : Usize) (rec : responder.store.Data)
    (res : core.result.Result Unit responder.Refusal) : Prop where
  added : res = .Ok () → ∃ n, Dns.Name.Valid n ∧ wireOf rec.owner.val = n.flat ∧
    ∃ y ∈ zoneRRs MI s' zone.val, y.type = fin16 rec.kind ∧ Dns.Name.Equiv y.name n
  kept : ∀ e, res = .Err e → Kept MI s s'
  grows : Grows MI s s'

theorem residual_err {T : Type} (e : responder.Refusal) (r1 : core.result.Result T responder.Refusal)
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame responder.Refusal) (.Err e) = ok r1) : r1 = .Err e := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] at h
  exact h.symm

/-- A refused call keeps the policy. -/
theorem Cuts.of_kept {config : responder.Config} {s s' : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s) (hk : Kept MI s s') (hc : Cuts MI s) :
    Cuts MI s' :=
  Cuts.of_view MI (SameView.of_frame MI hg
    (by simp only [DnsResponderRun.zoneRows, hk.zones, hk.zones_len])
    (by simp only [recordRows, hk.records, hk.records_len]) hk.octets) hc

/-- A state with the zone rows and origins of `s`: the view reads the same
origins and CLASSes. -/
theorem orgOf_push {s s' : responder.Server M Z R B O S X}
    (hz : DnsResponderRun.zoneRows MI s' = DnsResponderRun.zoneRows MI s)
    (ho : ∀ k zr, zr ∈ DnsResponderRun.zoneRows MI s → (zoneOf MI s' k zr).1.origin = (zoneOf MI s k zr).1.origin) :
    orgOf MI s' = orgOf MI s ∧ clOf MI s' = clOf MI s := by
  refine ⟨funext fun k => ?_, funext fun k => ?_⟩
  · unfold orgOf
    rw [hz]
    rcases h : (DnsResponderRun.zoneRows MI s)[k]? with _ | zr
    · rfl
    · exact ho k zr (List.mem_of_getElem? h)
  · unfold clOf
    rw [hz]

/-- Rows added to zones of `s` that keep `Share`: the policy holds after. -/
theorem cuts_push {s s' : responder.Server M Z R B O S X} (hc : Cuts MI s)
    (hz : DnsResponderRun.zoneRows MI s' = DnsResponderRun.zoneRows MI s)
    (ho : ∀ k zr, zr ∈ DnsResponderRun.zoneRows MI s → (zoneOf MI s' k zr).1.origin = (zoneOf MI s k zr).1.origin)
    (hshare : DnsResponderStoreShare.Share (DnsResponderRun.zoneRows MI s).length (orgOf MI s) (clOf MI s)
      (zoneRRs MI s'))
    (hgrow : ∀ k, ∀ r ∈ zoneRRs MI s k, r ∈ zoneRRs MI s' k)
    (hnd : ∀ z, z < (DnsResponderRun.zoneRows MI s).length → (zoneRRs MI s' z).Pairwise (fun a b => ¬ Dns.SameRR a b)) :
    Cuts MI s' := by
  obtain ⟨horg, hcl⟩ := orgOf_push MI hz ho
  refine ⟨?_, ?_, by rw [hz]; exact hnd⟩
  · rw [hz, horg, hcl]; exact hshare
  · rw [hz, horg, hcl]
    refine DnsResponderStoreShare.NestedV.grow hc.nested (fun k hk c hcm => ?_)
    rw [cutsAt_of MI s hk] at hcm
    have hk' : k < (DnsResponderRun.zoneRows MI s').length := by rw [hz]; exact hk
    rw [cutsAt_of MI s' hk', horg]
    exact cutsOf_grow _ _ _ (hgrow k) c hcm

/-- `add_record` keeps the invariant, the zone `w` names short of its apex NS
RRs included, and the policy two zones share. -/
theorem add_record_goodW (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s s' : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s)
    (zone : Usize) (rec : responder.store.Data) (res : core.result.Result Unit responder.Refusal)
    (h : responder.store.Server.add_record MI s zone rec = ok (res, s')) :
    StoreGoodW MI w config s' ∧ AddOut MI s s' zone rec res ∧ (Cuts MI s → Cuts MI s') := by
  have hmark := hg.sizes.octets
  have hkeep : ∀ e, ok (core.result.Result.Err e, s) = ok (res, s') →
      StoreGoodW MI w config s' ∧ AddOut MI s s' zone rec res ∧ (Cuts MI s → Cuts MI s') := by
    intro e he
    rw [ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hg, ⟨(fun hr => by cases hr), fun _ _ => Kept.refl MI hmark, (Kept.refl MI hmark).grows⟩, id⟩
  unfold responder.store.Server.add_record at h
  by_cases hzz : zone ≥ s.zones_len
  · rw [ite_t hzz] at h; exact hkeep _ h
  rw [ite_f hzz] at h
  have hz : zone.val < s.zones_len.val := by
    simp only [ge_iff_le, UScalar.le_equiv, not_le] at hzz; exact hzz
  obtain ⟨hzl, hzr⟩ := zone_view MI hlaw hg zone hz
  rw [hzr, bind_ok] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    rw [residual_err e r0 hr0] at h; exact hkeep _ h
  | Ok u =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  obtain ⟨n, hf⟩ := record_ok_spec MI hlaw hg zone hz rec.owner rec.kind rec.ttl rec.data
    (by cases u; exact hr)
  obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
  obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
    subst hcf1
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    rw [residual_err e r0 hr0] at h; exact hkeep _ h
  | Ok val =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
  subst hcf1
  obtain ⟨rd2, hdel, h⟩ := bind_eq_ok h
  obtain ⟨cfd, hcfd, h⟩ := bind_eq_ok h
  cases rd2 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcfd
    subst hcfd
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    rw [residual_err e r0 hr0] at h; exact hkeep _ h
  | Ok ud =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcfd
  subst hcfd
  have hds0 := delegation_ok_spec MI hlaw hg zone hz rec.owner rec.kind n hf.valid hf.flat
    (by cases ud; exact hdel)
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b
  swap
  · rw [ite_t rfl, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hg, ⟨fun _ => ?_, (fun e he => by cases he), (Kept.refl MI hmark).grows⟩, id⟩
    obtain ⟨j, hj, y, hy, hjz, hjk, he⟩ := held_true MI hlaw hg zone rec.owner rec.kind rec.data n
      hf.valid hf.flat (s.records_len.val + 1) 0#usize (by omega) hb
    refine ⟨n, hf.valid, hf.flat, y, (mem_zoneRRs MI s _ y).mpr ⟨j, hj, by rw [hjz], hy⟩, ?_, he⟩
    rw [(rrOf_fields hy).1, hjk]
  rw [ite_f (by simp)] at h
  obtain ⟨room, hroom, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
  by_cases hbig : i > Slice.len sl
  · rw [ite_t hbig] at h; exact hkeep _ h
  rw [ite_f hbig] at h
  have hroomv : (val = none ∧ room.val = 1) ∨ (val ≠ none ∧ room.val = 2) := by
    cases val
    · left; refine ⟨rfl, ?_⟩; simp only [ok.injEq] at hroom; rw [← hroom]; rfl
    · right; refine ⟨by simp, ?_⟩; simp only [ok.injEq] at hroom; rw [← hroom]; rfl
  have hiv := add_val hi
  have hsll := listOf_ok _ _ _ hsl
  have hfit : s.records_len.val + room.val ≤
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length := by
    rw [hsll]; simp only [gt_iff_lt, UScalar.lt_equiv, Slice.len_val, not_lt] at hbig
    simp only [Slice.length] at hbig; omega
  obtain ⟨⟨r2, s1⟩, ha1, h⟩ := bind_eq_ok h
  obtain ⟨cf2, hcf2, h⟩ := bind_eq_ok h
  cases r2 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf2
    subst hcf2
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    rw [residual_err e r0 hr0, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨t1, n1, rfl, hl1, -, rfl, ho1⟩ := append_spec MI hlaw.2.2.2.1 s _ rec.owner _ ha1
    have hk : Kept MI s { s with octets_len := s.octets_len, arenas := { s.arenas with octets := t1 } } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨hmark, by rw [ho1]; exact hmark, by rw [ho1]⟩,
        hl1, fun st hst => ⟨st, hst, rfl⟩⟩
    exact ⟨good_of_octets MI hg t1 s.octets_len ⟨hmark, by rw [ho1]; exact hmark, by rw [ho1]⟩
      (le_refl _) hl1 hmark, ⟨(fun hr => by cases hr), fun _ _ => hk, hk.grows⟩, Cuts.of_kept MI hg hk⟩
  | Ok at1 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf2
  subst hcf2
  obtain ⟨⟨r3, s2⟩, ha2, h⟩ := bind_eq_ok h
  cases r3 with
  | Err why =>
    change ok (.Err why, { s2 with octets_len := s.octets_len }) = ok (res, s') at h
    rw [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hk := append_then_err_kept MI hlaw hg rec.owner rec.data at1 why ha1 ha2
    exact ⟨append_then_err MI hlaw hg rec.owner rec.data at1 why ha1 ha2, ⟨(fun hr => by cases hr),
      fun _ _ => hk, hk.grows⟩, Cuts.of_kept MI hg hk⟩
  | Ok at2 =>
  obtain ⟨hg2, hat1, hat2, hn2, hf12, hsl1, hsl2, hlim2, hzl2, hrl2, hcf2', hza2, hra2, hba2, hbl2,
    hsa2, hsec2, hzrr2, hd2, hzs2, hrr2, hbs2, hzo2, hshape2, hlen2⟩ := two_appends MI hlaw hg rec.owner rec.data
      at1 at2 ha1 ha2
  obtain ⟨⟨b1, s3⟩, he, h⟩ := bind_eq_ok h
  obtain ⟨⟨t3, sc, hs3, hst⟩, hdec⟩ := encodableSound MI hlaw _ _ _ _ _ _ _ _ _ he
  have hg3 : StoreGoodW MI w config s3 := by
    rw [hs3]; exact StoreGoodW.frame MI hg2 t3 s2.arenas.sections sc hst (fun rs h => ⟨rs, h, rfl⟩)
  cases b1 with
  | false =>
    change ok (.Err .Data, { s3 with octets_len := s.octets_len }) = ok (res, s') at h
    rw [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hgA := good_of_octets MI hg s2.arenas.octets s.octets_len (s := s) hf12 (le_refl _) hlen2 hmark
    have hgB := StoreGoodW.frame MI hgA t3 s.arenas.sections sc (fun st hs => hst st (hsa2 ▸ hs))
      (fun rs hrs => ⟨rs, hrs, rfl⟩)
    have e : ({ s3 with octets_len := s.octets_len } : responder.Server M Z R B O S X) =
        { ({ s with octets_len := s.octets_len, arenas := { s.arenas with octets := s2.arenas.octets } } :
            responder.Server M Z R B O S X) with
          arenas := { s.arenas with octets := s2.arenas.octets, stage := t3, sections := s.arenas.sections },
          scratch := sc } := by
      rw [hs3]
      conv_lhs => rw [hshape2]
    have ho3' : octetsOf MI { s3 with octets_len := s.octets_len } = octetsOf MI s2 := by rw [hs3]; rfl
    have hk : Kept MI s { s3 with octets_len := s.octets_len } := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, by rw [ho3']; exact hf12, by rw [ho3']; exact hlen2, ?_⟩
      · show s3.arenas.records = s.arenas.records; rw [hs3]; exact hra2
      · show s3.arenas.zones = s.arenas.zones; rw [hs3]; exact hza2
      · show s3.arenas.blocked = s.arenas.blocked; rw [hs3]; exact hba2
      · show s3.arenas.sections = s.arenas.sections; rw [hs3]; exact hsec2
      · show s3.records_len = s.records_len; rw [hs3]; exact hrl2
      · show s3.zones_len = s.zones_len; rw [hs3]; exact hzl2
      · show s3.blocked_len = s.blocked_len; rw [hs3]; exact hbl2
      · show s3.config = s.config; rw [hs3]; exact hcf2'
      · intro st0 hst0
        show ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s3.arenas.stage = ok st' ∧ _
        rw [hs3]; exact hst st0 (by rw [hsa2]; exact hst0)
    exact ⟨by rw [e]; exact hgB, ⟨(fun hr => by cases hr), fun _ _ => hk, hk.grows⟩, Cuts.of_kept MI hg hk⟩
  | true =>
  change (do
    let self4 ← responder.store.Server.push_row MI s3
      { zone := zone, owner := at1, owner_len := Slice.len rec.owner, kind := rec.kind,
        «class» := ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).class, ttl := rec.ttl, data := at2,
        data_len := Slice.len rec.data }
    match (generalizing := false) val with
    | none => ok (core.result.Result.Ok (), self4)
    | some other => do
      let self5 ← responder.store.Server.push_row MI self4
        { zone := other, owner := at1, owner_len := Slice.len rec.owner, kind := rec.kind,
          «class» := ((DnsResponderRun.zoneRows MI s)[zone.val]'hzl).class, ttl := rec.ttl, data := at2,
          data_len := Slice.len rec.data }
      ok (core.result.Result.Ok (), self5)) = ok (res, s') at h
  -- the RDATA the encoder accepted, and the new row
  have hdl : at2.val + rec.data.length ≤ (octetsOf MI s2).length := by
    have := hlim2; rw [hn2] at this; rw [hat2]; omega
  have hownl : rec.owner.length = n.flat.length := by
    have := congrArg List.length hf.flat; simpa [wireOf] using this
  have hosl : Dns.slice (octetsOf MI s2) at1.val (Slice.len rec.owner).val = n.flat := by
    rw [hat1, ← hf.flat]; simpa using hsl1
  have hob : at1.val + (Slice.len rec.owner).val ≤ (octetsOf MI s2).length := by
    have := hlim2; rw [hn2] at this; rw [hat1]; simp only [Slice.len_val]; omega
  have hom : (octetsOf MI s2).length + 32 ≤ Usize.max := by
    obtain ⟨sec, st, -, -, -, -, hle, hmax⟩ := hg2.sizes.arenas
    omega
  obtain ⟨rd, tbl, hdec1, hfl1, hrdl⟩ := hdec rfl (by simpa using hdl) n hf.valid
    (by simpa using hownl) hosl hob hom
  have ho3 : octetsOf MI s3 = octetsOf MI s2 := by rw [hs3]; rfl
  have hol3 : s3.octets_len = s2.octets_len := by rw [hs3]
  have hzs3 : DnsResponderRun.zoneRows MI s3 = DnsResponderRun.zoneRows MI s := by
    rw [hs3]; exact hzs2
  have hrr3 : recordRows MI s3 = recordRows MI s := by rw [hs3]; exact hrr2
  have hbs3 : blockedRows MI s3 = blockedRows MI s := by rw [hs3]; exact hbs2
  have hrl3 : s3.records_len = s.records_len := by rw [hs3]; exact hrl2
  have hra3 : s3.arenas.records = s.arenas.records := by rw [hs3]; exact hra2
  have hd3 : dataOf MI s3 = dataOf MI s := by
    rw [← hd2]; simp only [dataOf]; rw [hs3]; rfl
  have hzrr3 : ∀ z, zoneRRs MI s3 z = zoneRRs MI s z := by
    intro z; rw [← hzrr2 z]; simp only [zoneRRs]; rw [hs3]; rfl
  have hzo3 : ∀ z zr, zr ∈ DnsResponderRun.zoneRows MI s → zoneOf MI s3 z zr = zoneOf MI s z zr := by
    intro z zr hm; rw [← hzo2 z zr hm]; simp only [zoneOf]; rw [hs3]; rfl
  set zr := (DnsResponderRun.zoneRows MI s)[zone.val]'hzl with hzrdef
  set row1 : responder.RecordRow := { zone := zone, owner := at1, owner_len := Slice.len rec.owner, kind := rec.kind, «class» := zr.class, ttl := rec.ttl, data := at2, data_len := Slice.len rec.data } with hrow1
  set x1 : Dns.RR := ⟨n, fin16 rec.kind, fin16 zr.class, fin32 rec.ttl, rd⟩ with hx1
  have hrowok : RowOk (octetsOf MI s3) s3.octets_len.val (DnsResponderRun.zoneRows MI s3) row1 x1 := by
    rw [ho3, hol3, hzs3]
    refine new_rowOk row1 n rd tbl hf.valid ?_ (by show (Slice.len rec.owner).val = _; simpa using hownl)
      ?_ ?_ ?_ ?_ ?_ hf.ttlOk hf.kindOk.1
      (by show (Slice.len rec.data).val < 2 ^ 16; simpa using hrdl)
    · show Dns.slice (octetsOf MI s2) at1.val (Slice.len rec.owner).val = n.flat
      rw [hat1, ← hf.flat]; simpa using hsl1
    · show at1.val + (Slice.len rec.owner).val ≤ s2.octets_len.val
      rw [hat1, hn2]; simp
    · show Dns.decodeRData (octetsOf MI s2) false [] (Dns.rdataFormat rec.kind.val zr.class.val) at2.val
        (at2.val + (Slice.len rec.data).val) = .ok (rd, tbl)
      simpa using hdec1
    · show Dns.slice (octetsOf MI s2) at2.val (Slice.len rec.data).val = Dns.flatRData rd
      simpa using hfl1
    · show at2.val + (Slice.len rec.data).val ≤ s2.octets_len.val
      rw [hn2, hat2]; simp
    · show ((DnsResponderRun.zoneRows MI s)[zone.val]?).map responder.ZoneRow.class = some zr.class
      rw [List.getElem?_eq_getElem hzl]; rfl
  have hroomn : 1 ≤ room.val := by rcases hroomv with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hroom3 : s3.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s3.arenas.records).length := by
    rw [hrl3, hra3]; omega
  have hnew1 : NewRR (zoneRRs MI s3 row1.zone.val) x1 := by
    rw [hzrr3]
    exact newRR_of_rules MI zone n rec.kind hf.rules hf.kindOk.2 x1 rfl rfl
  obtain ⟨on, hon⟩ := (hg.zoneRowsOk zone.val hzl).origin
  have hzorig : ∀ (z : Nat) (q : responder.ZoneRow) (m : Dns.Name),
      NameAt (octetsOf MI s) s.octets_len.val q.origin.val q.origin_len.val m →
      (zoneOf MI s z q).1.origin = m := by
    intro z q m hm; simp only [zoneOf, nameAt_of hm]; rfl
  have hb1 : ∀ (hz' : row1.zone.val < (DnsResponderRun.zoneRows MI s3).length),
      Dns.Name.AtOrBelow x1.name
        (zoneOf MI s3 row1.zone.val ((DnsResponderRun.zoneRows MI s3)[row1.zone.val]'hz')).1.origin := by
    intro hz'
    have : (DnsResponderRun.zoneRows MI s3)[row1.zone.val]'hz' = zr := by simp only [hzs3]; rfl
    rw [this, hzo3 _ _ (List.getElem_mem hzl), hzorig _ _ _ hon]
    exact hf.inZone hzl on hon
  -- one TTL per RRSet
  obtain ⟨cover, hcov, httlf⟩ := hf.ttls hzl
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  have hdata : wireOf rec.data.val = Dns.flatRData rd := by
    have h2 := hsl2; simp only [Slice.length] at h2; rw [← h2]; simpa using hfl1
  have hfits1 : Dns.Wire.RData.Fits (Dns.rdataFormat rec.kind.val zr.class.val) rd :=
    DnsEncFlat.decodeRData_fits _ false _ hdec1 (by omega) (by simpa using hdl)
  -- `held` said no: the zone holds no copy of the new RR
  have hnew : ∀ y ∈ zoneRRs MI s zone.val, ¬ Dns.SameRR y x1 := by
    intro y hy
    obtain ⟨j, hj, hjz, hjr⟩ := (mem_zoneRRs MI s zone.val y).mp hy
    exact held_false MI hlaw hg zone rec.owner rec.kind rec.data n hf.valid hf.flat x1 (eqv_refl _) rfl
      zr.class hfits1 hdata (fun _ => rfl) (s.records_len.val + 1) 0#usize (by omega) hb j hj (Nat.zero_le _)
      y hjr (UScalar.eq_of_val_eq hjz)
  have httl1 : ∀ a ∈ (dataOf MI s).held, Dns.SameRRSet a x1 → a.ttlRaw = x1.ttlRaw := by
    intro a ha hab
    obtain ⟨j, hj, a', ha', rfl⟩ : ∃ j, ∃ hj : j < (recordRows MI s).length, ∃ a',
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some a' ∧ a' = a := by
      obtain ⟨j, hj, y, hy, he⟩ := (held_iff MI s (fun y => y = a)).mp ⟨a, ha, rfl⟩
      exact ⟨j, hj, y, hy, he⟩
    obtain ⟨-, hrw⟩ := hg.rows _ (List.getElem_mem hj)
    have hrw' := hg.rows _ (List.getElem_mem hj)
    obtain ⟨y, hy⟩ := hrw'
    rw [hy.rr, Option.some.injEq] at ha'
    subst ha'
    obtain ⟨hyt, hyc, hyttl⟩ := rrOf_fields hy.rr
    obtain ⟨hn', hc', ht', hcv', -⟩ := hab
    have hk : ((recordRows MI s)[j]'hj).kind = rec.kind := fin16_inj (by rw [← hyt]; exact ht')
    have hc : ((recordRows MI s)[j]'hj).class = zr.class := fin16_inj (by rw [← hyc]; exact hc')
    rw [hyttl]
    refine congrArg fin32 (httlf j hj y hy.rr hc hk hn' (fun oc' hoc' => ?_))
    rw [hoc, ok.injEq] at hoc'
    subst hoc'
    have hfy : Dns.Wire.RData.Fits (Dns.rdataFormat rec.kind.val zr.class.val) y.rdata := by
      have hrr := hy.rr
      unfold rrOf at hrr
      split at hrr
      · rename_i nn dd tt hnn hdd
        simp only [Option.some.injEq] at hrr
        rw [← hrr]
        rw [hk, hc] at hdd
        have hdl' := hy.data
        exact DnsEncFlat.decodeRData_fits _ false _ hdd (by omega) (by have := hg.sizes.octets; omega)
      · cases hrr
    have hat : Dns.Wire.At (wireOf oc.val) ((recordRows MI s)[j]'hj).data.val (Dns.flatRData y.rdata) := by
      rw [← hov]; exact at_of_slice hy.flat
    rw [covered_eq rec.kind zr.class oc rec.data _ y x1 (by rw [hyt, hk]) rfl hfy hfits1 hat hdata hcv']
    exact hcov
  have hblk1 : ∀ br ∈ blockedRows MI s3, ∀ m,
      NameAt (octetsOf MI s3) s3.octets_len.val br.name.val br.len.val m → ¬ Dns.Name.AtOrBelow x1.name m := by
    intro br hbr m hm
    rw [hbs3] at hbr
    obtain ⟨m0, hm0, -⟩ := hg.blocked br hbr
    have hm0' := nameAt_frame hm0 hf12 (by omega : s.octets_len.val ≤ s2.octets_len.val)
    rw [ho3, hol3] at hm
    rw [nameAt_unique hm hm0']
    exact hf.notBlocked br hbr m0 hm0
  have hds1 : ∀ (hz' : row1.zone.val < (DnsResponderRun.zoneRows MI s3).length),
      NewDS (zoneOf MI s3 row1.zone.val ((DnsResponderRun.zoneRows MI s3)[row1.zone.val]'hz')).1.origin
        (zoneRRs MI s3 row1.zone.val) x1 := by
    intro hz'
    have : (DnsResponderRun.zoneRows MI s3)[row1.zone.val]'hz' = zr := by simp only [hzs3]; rfl
    rw [this, hzo3 _ _ (List.getElem_mem hzl), hzorig _ _ _ hon, hzrr3]
    obtain ⟨hd1, hd2⟩ := hds0 hzl on hon
    exact ⟨fun h43 => hd1 (by rw [← fin16_val]; exact h43),
      fun hns hb hne => hd2 (by rw [← fin16_val]; exact hns) hb hne⟩
  obtain ⟨s4, hp4, h⟩ := bind_eq_ok h
  have hg4 := good_push_row MI hlaw hg3 row1 x1 hrowok hroom3 hnew1 hb1
    (by rw [hd3]; exact httl1) hblk1 hds1 hp4
  obtain ⟨-, -, -, -, -, -, -, hzrr4', -, -⟩ := push_view MI hlaw s3 s4 row1 x1 hrowok.rr hroom3 hp4
  obtain ⟨t4, i4', hs4, -, -, -⟩ := push_row_spec MI hlaw s3 s4 row1 hroom3 hp4
  have hgr4 : Grows MI s s4 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs4]; show s3.arenas.zones = _; rw [hs3]; exact hza2
    · rw [hs4]; show s3.zones_len = _; rw [hs3]; exact hzl2
    · rw [show octetsOf MI s4 = octetsOf MI s2 by rw [hs4, hs3]; rfl]; exact hf12
    · rw [hs4]; show s.octets_len.val ≤ s3.octets_len.val; rw [hs3, hn2]; omega
  have hx4 : x1 ∈ zoneRRs MI s4 zone.val := by
    rw [hzrr4' zone.val, ite_t rfl]; exact List.mem_append_right _ (List.mem_singleton_self _)
  cases val with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hcuts : Cuts MI s → Cuts MI s4 := by
      intro hc
      obtain ⟨-, hzs4, -, -, -, -, -, hzrr4, -, hzo4⟩ := push_view MI hlaw s3 s4 row1 x1 hrowok.rr hroom3 hp4
      have hz4 : DnsResponderRun.zoneRows MI s4 = DnsResponderRun.zoneRows MI s := by rw [hzs4, hzs3]
      have ho4 : ∀ k zr, zr ∈ DnsResponderRun.zoneRows MI s →
          (zoneOf MI s4 k zr).1.origin = (zoneOf MI s k zr).1.origin := by
        intro k zr hm; rw [hzo4 k zr, hzo3 k zr hm]
      have hrrs : ∀ k, zoneRRs MI s4 k = zoneRRs MI s k ++ (if zone.val = k then [x1] else []) := by
        intro k
        have e := hzrr4 k
        rw [hzrr3 k] at e
        exact e
      obtain ⟨horg, -⟩ := orgOf_push MI hz4 ho4
      have hB := base_of MI hg
      have hoz : orgOf MI s zone.val = on := orgOf_nameAt MI s hzl hon
      have hxc : x1.rclass = clOf MI s zone.val := (clOf_eq MI s hzl).symm
      have hxb : Dns.Name.AtOrBelow x1.name (orgOf MI s zone.val) := by
        rw [hoz]; exact hf.inZone hzl on hon
      have hshare : DnsResponderStoreShare.Share (DnsResponderRun.zoneRows MI s).length (orgOf MI s)
          (clOf MI s) (zoneRRs MI s4) := by
        rcases cut_partner_ok MI hlaw hg zone hz rec.owner rec.kind n hf.valid hf.flat none hr1 with
          ⟨hmax, hdel⟩ | ⟨hk43, b, hb, hbz, hcb, hnb, y, hy, hyt, hye⟩
        · refine DnsResponderStoreShare.Share.add_own hB hc.share hzl x1 _ hrrs hxc hxb hmax ?_ ?_
          · intro hxt hxe
            have hk : rec.kind = responder.store.NS := by
              apply UScalar.eq_of_val_eq
              have h1 : (fin16 rec.kind).val = 2 := hxt
              rw [fin16_val] at h1
              rw [h1, NS_val]
            exact hdel hk hxe
          · intro hxt hxe
            have hds := (base_of MI hg4).dsOff zone.val (by rw [hz4]; exact hzl) x1 hx4 hxt
            rw [horg] at hds
            exact hds hxe
        · refine DnsResponderStoreShare.Share.add_ds hB hc.share hzl hb hbz hcb x1 _ hrrs hxc ?_ hnb y hy hye
          show (fin16 rec.kind).val = 43
          rw [fin16_val, hk43, DS_val]
      refine cuts_push MI hc hz4 ho4 hshare (fun k r hr => by rw [hrrs k]; exact List.mem_append_left _ hr)
        (fun k hk => ?_)
      rw [hrrs k]
      by_cases hzk : zone.val = k
      · subst hzk
        rw [ite_t rfl, List.pairwise_append]
        exact ⟨hc.nodup _ hk, List.pairwise_singleton _ _,
          fun a ha b hb => by rw [List.mem_singleton] at hb; subst hb; exact hnew a ha⟩
      · rw [ite_f hzk, List.append_nil]; exact hc.nodup k hk
    exact ⟨hg4, ⟨fun _ => ⟨n, hf.valid, hf.flat, x1, hx4, rfl, eqv_refl _⟩, (fun e he => by cases he),
      hgr4⟩, hcuts⟩
  | some other =>
  obtain ⟨s5, hp5, h⟩ := bind_eq_ok h
  rw [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hkns, hne, hzl', hol, hocls, hcase⟩ := cut_partner_spec MI hlaw hg zone hz rec.owner rec.kind n
    hf.valid hf.flat other hr1
  obtain ⟨ho4, hzs4, hbs4, hol4, hrl4, -, hlen4, hzrr4, hheld4, -⟩ :=
    push_view MI hlaw s3 s4 row1 x1 hrowok.rr hroom3 hp4
  set row2 : responder.RecordRow := { zone := other, owner := at1, owner_len := Slice.len rec.owner, kind := rec.kind, «class» := zr.class, ttl := rec.ttl, data := at2, data_len := Slice.len rec.data } with hrow2
  have hrowok2 : RowOk (octetsOf MI s4) s4.octets_len.val (DnsResponderRun.zoneRows MI s4) row2 x1 := by
    rw [ho4, hol4, hzs4]
    refine ⟨hrowok.rr, hrowok.owner, hrowok.data, hrowok.flat, ?_, hrowok.ttl, hrowok.kind, hrowok.rdlen⟩
    rw [hzs3]
    show ((DnsResponderRun.zoneRows MI s)[other.val]?).map responder.ZoneRow.class = some zr.class
    rw [List.getElem?_eq_getElem hol]; simp only [Option.map_some, Option.some.injEq]
    exact hocls
  have hroom4 : s4.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s4.arenas.records).length := by
    rw [hrl4, hlen4, hrl3, hra3]
    rcases hroomv with ⟨h1, -⟩ | ⟨-, h2⟩
    · cases h1
    · omega
  have hzo_rules := hg.zones (zoneOf MI s other.val ((DnsResponderRun.zoneRows MI s)[other.val]'hol)) (by
    simp only [dataOf, List.mem_map]
    exact ⟨(_, other.val), List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hol]), rfl⟩)
  obtain ⟨ono, hono⟩ := (hg.zoneRowsOk other.val hol).origin
  have hoorig := hzorig other.val _ ono hono
  have hzrr_o : zoneRRs MI s4 other.val = zoneRRs MI s other.val := by
    rw [hzrr4, hzrr3]
    have : ¬ row1.zone.val = other.val := fun he => hne (UScalar.eq_of_val_eq he).symm
    rw [ite_f this, List.append_nil]
  have hcase' : Dns.Name.Equiv ono x1.name ∨
      ∃ y ∈ zoneRRs MI s other.val, y.type.val = 2 ∧ Dns.Name.Equiv y.name x1.name := by
    rcases hcase with ⟨on', hon', he⟩ | ⟨j, hj, y, hy, hjz, hjk, he⟩
    · left; rw [nameAt_unique hono hon']; exact he
    · right
      refine ⟨y, (mem_zoneRRs MI s _ y).mpr ⟨j, hj, by rw [hjz], hy⟩, ?_, he⟩
      rw [(rrOf_fields hy).1, fin16_val]; beta_reduce at hjk; rw [hjk, NS_val]
  have hrules_o : RulesSans ⟨ono, cutsOf ono (zoneRRs MI s other.val)⟩
      (fin16 ((DnsResponderRun.zoneRows MI s)[other.val]'hol).class) (zoneRRs MI s other.val) := by
    have := hzo_rules; simp only [zoneOf] at this; rw [← hoorig]; exact this
  have hx1t : x1.type.val = 2 := by
    show (fin16 rec.kind).val = 2; rw [fin16_val, hkns, NS_val]
  have hnew2 : NewRR (zoneRRs MI s4 row2.zone.val) x1 := by
    show NewRR (zoneRRs MI s4 other.val) x1
    rw [hzrr_o]
    exact newRR_ns ono _ _ hrules_o x1 hx1t hcase'
  have hb2 : ∀ (hz' : row2.zone.val < (DnsResponderRun.zoneRows MI s4).length),
      Dns.Name.AtOrBelow x1.name
        (zoneOf MI s4 row2.zone.val ((DnsResponderRun.zoneRows MI s4)[row2.zone.val]'hz')).1.origin := by
    intro hz'
    have e1 : (DnsResponderRun.zoneRows MI s4)[row2.zone.val]'hz' =
        (DnsResponderRun.zoneRows MI s)[other.val]'hol := by simp only [hzs4, hzs3]; rfl
    have e2 : (zoneOf MI s4 other.val ((DnsResponderRun.zoneRows MI s)[other.val]'hol)).1.origin =
        (zoneOf MI s other.val ((DnsResponderRun.zoneRows MI s)[other.val]'hol)).1.origin := by
      simp only [zoneOf, ho4]
      have := hzo3 other.val _ (List.getElem_mem hol)
      simp only [zoneOf] at this
      exact congrArg (fun p => p.1.origin) this
    show Dns.Name.AtOrBelow x1.name
      (zoneOf MI s4 other.val ((DnsResponderRun.zoneRows MI s4)[row2.zone.val]'hz')).1.origin
    rw [e1, e2, hoorig]
    rcases hcase' with he | ⟨y, hy, -, he⟩
    · exact below_of_eqv (eqv_symm he)
    · exact below_congr he (eqv_refl _) (hrules_o.2.2.2.2 y hy).2
  have httl2 : ∀ a ∈ (dataOf MI s4).held, Dns.SameRRSet a x1 → a.ttlRaw = x1.ttlRaw := by
    intro a ha hab
    rw [hheld4, hd3, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact httl1 a ha hab
    · rfl
  have hblk2 : ∀ br ∈ blockedRows MI s4, ∀ m,
      NameAt (octetsOf MI s4) s4.octets_len.val br.name.val br.len.val m → ¬ Dns.Name.AtOrBelow x1.name m := by
    intro br hbr m hm
    rw [hbs4] at hbr; rw [ho4, hol4] at hm
    exact hblk1 br hbr m hm
  have hds2 : ∀ (hz' : row2.zone.val < (DnsResponderRun.zoneRows MI s4).length),
      NewDS (zoneOf MI s4 row2.zone.val ((DnsResponderRun.zoneRows MI s4)[row2.zone.val]'hz')).1.origin
        (zoneRRs MI s4 row2.zone.val) x1 := by
    intro hz'
    have e1 : (DnsResponderRun.zoneRows MI s4)[row2.zone.val]'hz' =
        (DnsResponderRun.zoneRows MI s)[other.val]'hol := by simp only [hzs4, hzs3]; rfl
    have e2 : (zoneOf MI s4 other.val ((DnsResponderRun.zoneRows MI s)[other.val]'hol)).1.origin =
        (zoneOf MI s other.val ((DnsResponderRun.zoneRows MI s)[other.val]'hol)).1.origin := by
      simp only [zoneOf, ho4]
      have := hzo3 other.val _ (List.getElem_mem hol)
      simp only [zoneOf] at this
      exact congrArg (fun p => p.1.origin) this
    show NewDS (zoneOf MI s4 other.val ((DnsResponderRun.zoneRows MI s4)[row2.zone.val]'hz')).1.origin
      (zoneRRs MI s4 other.val) x1
    rw [e1, e2, hoorig, hzrr_o]
    exact newDS_ns ono _ _ hrules_o x1 hx1t hcase'
  have hg5 := good_push_row MI hlaw hg4 row2 x1 hrowok2 hroom4 hnew2 hb2 httl2 hblk2 hds2 hp5
  obtain ⟨-, -, -, -, -, -, -, hzrr5, -, -⟩ := push_view MI hlaw s4 s5 row2 x1 hrowok2.rr hroom4 hp5
  obtain ⟨t5, i5', hs5, -, -, -⟩ := push_row_spec MI hlaw s4 s5 row2 hroom4 hp5
  have hgr5 : Grows MI s s5 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hs5]; exact hgr4.zones
    · rw [hs5]; exact hgr4.zones_len
    · rw [show octetsOf MI s5 = octetsOf MI s4 by rw [hs5]; rfl]; exact hgr4.octets
    · rw [hs5]; exact hgr4.mark
  refine ⟨hg5, ⟨fun _ => ⟨n, hf.valid, hf.flat, x1, ?_, rfl, eqv_refl _⟩, (fun e he => by cases he), hgr5⟩,
    ?_⟩
  · rw [hzrr5 zone.val]; exact List.mem_append_left _ hx4
  · intro hc
    obtain ⟨-, hzs5, -, -, -, -, -, hzrr5', -, hzo5⟩ := push_view MI hlaw s4 s5 row2 x1 hrowok2.rr hroom4 hp5
    obtain ⟨-, hzs4', -, -, -, -, -, hzrr4', -, hzo4⟩ := push_view MI hlaw s3 s4 row1 x1 hrowok.rr hroom3 hp4
    have hz5 : DnsResponderRun.zoneRows MI s5 = DnsResponderRun.zoneRows MI s := by rw [hzs5, hzs4', hzs3]
    have ho5 : ∀ k zr, zr ∈ DnsResponderRun.zoneRows MI s →
        (zoneOf MI s5 k zr).1.origin = (zoneOf MI s k zr).1.origin := by
      intro k zr hm; rw [hzo5 k zr, hzo4 k zr, hzo3 k zr hm]
    have hrrs : ∀ k, zoneRRs MI s5 k =
        zoneRRs MI s k ++ (if zone.val = k then [x1] else []) ++ (if other.val = k then [x1] else []) := by
      intro k
      have e := hzrr5' k
      rw [hzrr4' k, hzrr3 k] at e
      exact e
    have hB := base_of MI hg
    have hxc : x1.rclass = clOf MI s zone.val := (clOf_eq MI s hzl).symm
    have hshare : DnsResponderStoreShare.Share (DnsResponderRun.zoneRows MI s).length (orgOf MI s)
        (clOf MI s) (zoneRRs MI s5) := by
      obtain ⟨-, hol', hoz', hcl', hcase2⟩ := cut_partner_ok MI hlaw hg zone hz rec.owner rec.kind n
        hf.valid hf.flat (some other) hr1
      rcases hcase2 with ⟨hnz, y, hy, hyt, hye⟩ | ⟨hno, y, hy, hyt, hye⟩
      · exact DnsResponderStoreShare.Share.add_pair hB hc.share hzl hol' (Ne.symm hoz') hcl'.symm
          (Or.inl ⟨rfl, rfl⟩) x1 _ hrrs hxc hx1t hnz y hy hyt hye
      · exact DnsResponderStoreShare.Share.add_pair hB hc.share hol' hzl hoz' hcl'
          (Or.inr ⟨rfl, rfl⟩) x1 _ hrrs (hxc.trans hcl'.symm) hx1t hno y hy hyt hye
    -- the other zone holds no copy either: one would have a copy in `zone` (`Share`)
    have hnew2 : ∀ y ∈ zoneRRs MI s other.val, ¬ Dns.SameRR y x1 := by
      intro y hy hyx
      obtain ⟨-, hol', hoz', hcl', hcase2⟩ := cut_partner_ok MI hlaw hg zone hz rec.owner rec.kind n
        hf.valid hf.flat (some other) hr1
      have hyt : y.type.val = Dns.RRType.ns := by rw [hyx.1.2.2.1]; exact hx1t
      rcases hcase2 with ⟨hnz, y', hy', hyt', hye'⟩ | ⟨hno, y', hy', hyt', hye'⟩
      · obtain ⟨c, hc', hcy⟩ := hc.share.mirror zone.val other.val hzl hol' hoz' y hy hyt
          (by rw [hyx.1.2.1, hxc]) (eqv_trans hyx.1.1 hnz)
        exact hnew c hc' (DnsResponderLookupSets.sameRR_trans hcy hyx)
      · have hyc' := (hB.inZone zone.val hzl y' hy').1
        have hs : Dns.SameRRSet y' y := DnsResponderStoreShare.sameSet_ns hyt' hyt
          (eqv_trans hye' (eqv_symm hyx.1.1)) (by rw [hyc', hyx.1.2.1, hxc])
        obtain ⟨-, c, hc', hcy⟩ := hc.share.rrsets zone.val other.val hzl hol' (Ne.symm hoz') y' hy' y hy hs
        exact hnew c hc' (DnsResponderLookupSets.sameRR_trans hcy hyx)
    have hzo : zone.val ≠ other.val := fun he => hne (UScalar.eq_of_val_eq he).symm
    refine cuts_push MI hc hz5 ho5 hshare
      (fun k r hr => by rw [hrrs k, List.append_assoc]; exact List.mem_append_left _ hr) (fun k hk => ?_)
    rw [hrrs k]
    by_cases hzk : zone.val = k
    · subst hzk
      rw [ite_t rfl, ite_f (Ne.symm hzo), List.append_nil, List.pairwise_append]
      exact ⟨hc.nodup _ hk, List.pairwise_singleton _ _,
        fun a ha b hb => by rw [List.mem_singleton] at hb; subst hb; exact hnew a ha⟩
    · rw [ite_f hzk, List.append_nil]
      by_cases hok : other.val = k
      · subst hok
        rw [ite_t rfl, List.pairwise_append]
        exact ⟨hc.nodup _ hk, List.pairwise_singleton _ _,
          fun a ha b hb => by rw [List.mem_singleton] at hb; subst hb; exact hnew2 a ha⟩
      · rw [ite_f hok, List.append_nil]; exact hc.nodup k hk


/-- `add_record` keeps the invariant. -/
theorem add_record_good (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s s' : responder.Server M Z R B O S X} (hg : StoreGood MI config s)
    (zone : Usize) (rec : responder.store.Data) (res : core.result.Result Unit responder.Refusal)
    (h : responder.store.Server.add_record MI s zone rec = ok (res, s')) : StoreGood MI config s' :=
  have hr := add_record_goodW MI hlaw (hg.toW MI none) zone rec res h
  StoreGood.ofCuts MI hr.1 (fun _ _ h => by cases h) (hr.2.2 (Cuts.of_good MI hg))
end AddRecord

/-! ## `add_zone` -/

section AddZone

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The invariant holds of a state that reads the same: the same rows in use,
the same arena lengths, counts and configuration, the octets kept below the
mark, and stage and sections of the same lengths. -/
theorem good_of_view {config : responder.Config} {s s' : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s)
    (hcfg : s'.config = s.config)
    (hzr : DnsResponderRun.zoneRows MI s' = DnsResponderRun.zoneRows MI s)
    (hrr : recordRows MI s' = recordRows MI s) (hbr : blockedRows MI s' = blockedRows MI s)
    (hzl : s'.zones_len = s.zones_len) (hrl : s'.records_len = s.records_len)
    (hbl : s'.blocked_len = s.blocked_len) (hol : s'.octets_len = s.octets_len)
    (hzn : (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s'.arenas.zones).length =
      (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).length)
    (hrn : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s'.arenas.records).length =
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (hbn : (listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst s'.arenas.blocked).length =
      (listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst s.arenas.blocked).length)
    (hf : Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val)
    (hon : (octetsOf MI s').length = (octetsOf MI s).length)
    (hst : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s'.arenas.stage = ok st' ∧
        st'.length = st.length)
    (hsec : s'.arenas.sections = s.arenas.sections) :
    StoreGoodW MI w config s' := by
  obtain ⟨-, -, hzo, hd⟩ := dataOf_frame MI hg hzr hrr hf
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, sec, st, hsec0, hst0, h7, h8, h9, hhead⟩, hrows, hzrows, hzones, httl,
    horig, hblk, hapex⟩ := hg
  obtain ⟨st', hst', hstl⟩ := hst st hst0
  refine ⟨⟨by rw [hcfg]; exact h1, h2, by rw [hzl, hzn]; exact h3, by rw [hrl, hrn]; exact h4,
    by rw [hbl, hbn]; exact h5, by rw [hol, hon]; exact h6, sec, st', by rw [hsec]; exact hsec0, hst',
    h7, h8, by rw [hon, hstl]; exact h9, by rw [hstl]; exact hhead⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [hrr] at hr
    obtain ⟨x, hx⟩ := hrows r hr
    rw [hzr, hol]
    exact ⟨x, rowOk_frame hx hf (le_refl _)⟩
  · intro z hz
    simp only [hzr] at hz ⊢
    obtain ⟨⟨o, ho⟩, hc, hsoa⟩ := hzrows z hz
    rw [hrr, hol]
    exact ⟨⟨o, nameAt_frame ho hf (le_refl _)⟩, hc, hsoa⟩
  · rw [hd]; exact hzones
  · rw [hd]; exact httl
  · intro i j hi hj hij hc
    simp only [hzr] at hi hj hc ⊢
    rw [hzo i _ (List.getElem_mem hi), hzo j _ (List.getElem_mem hj)]
    exact horig i j hi hj hij hc
  · intro b hb
    rw [hbr] at hb
    obtain ⟨m, hm, hno⟩ := hblk b hb
    exact ⟨m, by rw [hol]; exact nameAt_frame hm hf (le_refl _), by rw [hd]; exact hno⟩
  · intro p hp hw
    simp only [hzr] at hp ⊢
    rw [hzo p _ (List.getElem_mem hp)]
    exact hapex p hp hw

/-- With no zone skipped, `data_below` ignores NS and DS rows owned by the name. -/
theorem data_below_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (x : Slice U8)
    (a : Usize) (cls : U16) (n : Dns.Name) (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hy0 : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) :
    ∃ b, responder.store.Server.data_below MI s x a cls none true = ok b ∧
      (b = false → ∀ j (hj : j < (recordRows MI s).length) y,
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
        ((recordRows MI s)[j]'hj).class = cls → Dns.Name.AtOrBelow y.name n →
        (((recordRows MI s)[j]'hj).kind = responder.store.NS ∨
          ((recordRows MI s)[j]'hj).kind = responder.store.DS) ∧ Dns.Name.Equiv y.name n) := by
  obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
  obtain ⟨b, hb, hiff⟩ := scan_true s.records_len.val
    (responder.store.Server.data_below_loop MI s x a cls none true)
    (fun j => ∃ h : j < (recordRows MI s).length, ∃ y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'h) = some y ∧
      ((recordRows MI s)[j]'h).class = cls ∧ Dns.Name.AtOrBelow y.name n ∧
      ¬ ((((recordRows MI s)[j]'h).kind = responder.store.NS ∨
          ((recordRows MI s)[j]'h).kind = responder.store.DS) ∧ Dns.Name.Equiv y.name n))
    (by
      intro i hi
      obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i hi
      have hlt : i < s.records_len := by simpa using hi
      have hf : responder.store.Server.data_below_loop MI s x a cls none true i =
          (if (true && decide (((recordRows MI s)[i.val]'hil).class = cls)) = true then (do
            let o ← responder.store.Server.octets MI s
            let b ← zones.below o ((recordRows MI s)[i.val]'hil).owner x a
            if b = true then (do
              let b1 ← zones.same_name o ((recordRows MI s)[i.val]'hil).owner x a
              if (true && ((decide (((recordRows MI s)[i.val]'hil).kind = responder.store.NS) ||
                decide (((recordRows MI s)[i.val]'hil).kind = responder.store.DS)) && b1)) = true
              then (do
                let i1 ← i + 1#usize
                responder.store.Server.data_below_loop MI s x a cls none true i1)
              else ok true)
            else (do
              let i1 ← i + 1#usize
              responder.store.Server.data_below_loop MI s x a cls none true i1))
          else (do
            let i1 ← i + 1#usize
            responder.store.Server.data_below_loop MI s x a cls none true i1)) := by
        rw [responder.store.Server.data_below_loop]
        simp only [hlt, ↓reduceIte, hrec, bind_ok]
        rfl
      obtain ⟨i1, hi1, hnext⟩ := next_ok
        (responder.store.Server.data_below_loop MI s x a cls none true) i (records_room hi)
      obtain ⟨bb, hbb, hbbv⟩ := DnsEngineNames.zones_below_rfc oc x _ a y.name n _ _
        hy.owner.1 hv (drop_of_nameAt oc hov hy.owner) hy0
      obtain ⟨sn, hsn, hsnv⟩ := DnsEngineNames.zones_same_name_rfc oc x _ a y.name n _ _
        hy.owner.1 hv (drop_of_nameAt oc hov hy.owner) hy0
      by_cases hc : ((recordRows MI s)[i.val]'hil).class = cls
      · simp only [hc, decide_true, Bool.true_and, ↓reduceIte, hoc, hbb, bind_ok] at hf
        cases bb
        · simp only [Bool.false_eq_true, ↓reduceIte] at hf
          right
          refine ⟨?_, i1, hi1, hf.trans hnext⟩
          rintro ⟨h, y', hy', -, hab, -⟩
          rw [hy.rr, Option.some.injEq] at hy'; subst hy'
          exact absurd (hbbv.mpr hab) (by simp)
        · simp only [↓reduceIte, hsn, bind_ok] at hf
          by_cases hk : (((recordRows MI s)[i.val]'hil).kind = responder.store.NS ∨
              ((recordRows MI s)[i.val]'hil).kind = responder.store.DS) ∧ sn = true
          · have hskip : ((decide (((recordRows MI s)[i.val]'hil).kind = responder.store.NS) ||
                decide (((recordRows MI s)[i.val]'hil).kind = responder.store.DS)) && sn) = true := by
              simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using hk
            simp only [hskip, ↓reduceIte] at hf
            right
            refine ⟨?_, i1, hi1, hf.trans hnext⟩
            rintro ⟨h, y', hy', -, -, hno⟩
            rw [hy.rr, Option.some.injEq] at hy'; subst hy'
            exact hno ⟨hk.1, hsnv.mp hk.2⟩
          · have : ((decide (((recordRows MI s)[i.val]'hil).kind = responder.store.NS) ||
                decide (((recordRows MI s)[i.val]'hil).kind = responder.store.DS)) && sn) = false := by
              apply Bool.eq_false_iff.mpr
              intro hskip
              apply hk
              simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using hskip
            simp only [this, Bool.false_eq_true, ↓reduceIte] at hf
            left
            refine ⟨⟨hil, y, hy.rr, hc, hbbv.mp rfl, fun ⟨hk1, he⟩ => hk ⟨hk1, hsnv.mpr he⟩⟩, hf⟩
      · simp only [hc, decide_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hf
        right
        refine ⟨?_, i1, hi1, hf.trans hnext⟩
        rintro ⟨h, y', -, hc', -⟩
        exact hc hc')
    (by
      intro i hi
      rw [responder.store.Server.data_below_loop]
      have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
      simp [this])
    (s.records_len.val + 1) 0#usize (by omega)
  refine ⟨b, hb, fun hbf j hj y hy hc hab => ?_⟩
  by_contra hno
  have := hiff.mpr ⟨j, by simp, lt_records MI hg hj, hj, y, hy, hc, hab, hno⟩
  rw [hbf] at this; cases this

/-- A successful `zone_place_ok` permits only exact-origin NS and DS rows of the class. -/
theorem zone_place_ok_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (origin : Slice U8) (cls : U16) (n : Dns.Name) (hv : Dns.Name.Valid n) (hx : wireOf origin.val = n.flat)
    (h : responder.store.Server.zone_place_ok MI s origin cls = ok (.Ok ())) :
    ∀ j (hj : j < (recordRows MI s).length) y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
      ((recordRows MI s)[j]'hj).class = cls → Dns.Name.AtOrBelow y.name n →
      (((recordRows MI s)[j]'hj).kind = responder.store.NS ∨
          ((recordRows MI s)[j]'hj).kind = responder.store.DS) ∧ Dns.Name.Equiv y.name n := by
  have hy0 : (origin.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      n.flat ++ [] := by simpa [wireOf] using hx
  obtain ⟨b, hb, hbv⟩ := data_below_spec MI hlaw hg origin 0#usize cls n [] hv hy0
  unfold responder.store.Server.zone_place_ok at h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  have hfin : ∀ (t : Result (core.result.Result Unit responder.Refusal)),
      (do let b ← responder.store.Server.data_below MI s origin 0#usize cls none true
          if b then ok (core.result.Result.Err responder.Refusal.Outside)
          else ok (core.result.Result.Ok ())) = ok (core.result.Result.Ok ()) →
      b = false := by
    intro _ ht
    rw [hb, bind_ok] at ht
    cases b
    · rfl
    · simp at ht
  cases o with
  | none => exact hbv (hfin (ok (.Ok ())) h)
  | some p =>
    simp only at h
    obtain ⟨o1, -, h⟩ := bind_eq_ok h
    obtain ⟨zr, -, h⟩ := bind_eq_ok h
    obtain ⟨c, -, h⟩ := bind_eq_ok h
    split at h
    · simp at h
    obtain ⟨o2, -, h⟩ := bind_eq_ok h
    obtain ⟨d, -, h⟩ := bind_eq_ok h
    split at h
    · exact hbv (hfin (ok (.Ok ())) h)
    · simp at h

/-- What `zone_rows` leaves when it writes the zone row and the SOA row, with
the SOA RDATA at `dat`. -/
structure ZoneRowsOut (s s1 : responder.Server M Z R B O S X) (z : Usize) (origin : Slice U8)
    (cls : U16) (soa_ttl : U32) (soa : Slice U8) (dat : Usize) : Prop where
  zones_len : s1.zones_len = s.zones_len
  records_len : s1.records_len = s.records_len
  blocked_len : s1.blocked_len = s.blocked_len
  config : s1.config = s.config
  blocked : s1.arenas.blocked = s.arenas.blocked
  sections : s1.arenas.sections = s.arenas.sections
  dat_val : dat.val = s.octets_len.val + origin.length
  octets_len : s1.octets_len.val = s.octets_len.val + origin.length + soa.length
  octets : Frame (octetsOf MI s) (octetsOf MI s1) s.octets_len.val
  octets_length : (octetsOf MI s1).length = (octetsOf MI s).length
  octets_room : s1.octets_len.val ≤ (octetsOf MI s1).length
  origin_at : Dns.slice (octetsOf MI s1) s.octets_len.val origin.length = wireOf origin.val
  soa_at : Dns.slice (octetsOf MI s1) dat.val soa.length = wireOf soa.val
  decode : ∃ rd tbl, Dns.decodeRData (octetsOf MI s1) false []
      (Dns.rdataFormat responder.store.SOA.val cls.val) dat.val (dat.val + soa.length) = .ok (rd, tbl) ∧
    Dns.slice (octetsOf MI s1) dat.val soa.length = Dns.flatRData rd ∧ soa.length < 2 ^ 16
  stage : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
    ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s1.arenas.stage = ok st' ∧
      st'.length = st.length
  zones : listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s1.arenas.zones =
    (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).set z.val
      { origin := s.octets_len, origin_len := Slice.len origin, «class» := cls, soa := s.records_len }
  records : listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s1.arenas.records =
    (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).set s.records_len.val
      { zone := z, owner := s.octets_len, owner_len := Slice.len origin, kind := responder.store.SOA,
        «class» := cls, ttl := soa_ttl, data := dat, data_len := Slice.len soa }

/-- `zone_rows`: refused, nothing read changed once the mark goes back;
accepted, `ZoneRowsOut`. -/
theorem zone_rows_spec (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s s1 : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s) (z : Usize) (origin : Slice U8) (cls : U16) (soa_ttl : U32)
    (soa : Slice U8) (res : core.result.Result Unit responder.Refusal)
    (hz : z.val < (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).length)
    (hr : s.records_len.val < (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (on : Dns.Name) (hv : on.Valid) (hx : wireOf origin.val = on.flat)
    (h : responder.store.Server.zone_rows MI s z origin cls soa_ttl soa = ok (res, s1)) :
    (∀ e, res = .Err e → Kept MI s { s1 with octets_len := s.octets_len }) ∧
    (res = .Ok () → ∃ dat, ZoneRowsOut MI s s1 z origin cls soa_ttl soa dat) := by
  have hmark := hg.sizes.octets
  unfold responder.store.Server.zone_rows at h
  obtain ⟨⟨r1, sA⟩, ha1, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    rw [residual_err e r0 hr0, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun _ _ => ?_, fun he => by cases he⟩
    obtain ⟨t1, n1, rfl, hl1, -, rfl, ho1⟩ := append_spec MI hlaw.2.2.2.1 s _ origin _ ha1
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨hmark, by rw [show octetsOf MI _ = octetsOf MI s from ho1]; exact hmark,
        by rw [show octetsOf MI _ = octetsOf MI s from ho1]⟩,
      by rw [show octetsOf MI _ = octetsOf MI s from ho1], fun st hst => ⟨st, hst, rfl⟩⟩
  | Ok at1 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  obtain ⟨⟨r2, sB⟩, ha2, h⟩ := bind_eq_ok h
  obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
  cases r2 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
    subst hcf1
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    rw [residual_err e r0 hr0, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ _ => append_then_err_kept MI hlaw hg origin soa at1 e ha1 ha2, fun he => by cases he⟩
  | Ok at2 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
  subst hcf1
  obtain ⟨hg2, hat1, hat2, hn2, hf12, hsl1, hsl2, hlim2, hzl2, hrl2, hcf2', hza2, hra2, hba2, hbl2,
    hsa2, hsec2, -, -, -, -, -, -, hshape2, hlen2⟩ := two_appends MI hlaw hg origin soa at1 at2 ha1 ha2
  obtain ⟨⟨b1, sC⟩, he, h⟩ := bind_eq_ok h
  obtain ⟨⟨t3, sc, hs3, hst⟩, hdec⟩ := encodableSound MI hlaw _ _ _ _ _ _ _ _ _ he
  cases b1 with
  | false =>
    change ok (core.result.Result.Err responder.Refusal.Data, sC) = ok (res, s1) at h
    rw [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    refine ⟨fun _ _ => ?_, fun he => by cases he⟩
    have ho3' : octetsOf MI { sC with octets_len := s.octets_len } = octetsOf MI sB := by rw [hs3]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, by rw [ho3']; exact hf12, by rw [ho3']; exact hlen2, ?_⟩
    · show sC.arenas.records = s.arenas.records; rw [hs3]; exact hra2
    · show sC.arenas.zones = s.arenas.zones; rw [hs3]; exact hza2
    · show sC.arenas.blocked = s.arenas.blocked; rw [hs3]; exact hba2
    · show sC.arenas.sections = s.arenas.sections; rw [hs3]; exact hsec2
    · show sC.records_len = s.records_len; rw [hs3]; exact hrl2
    · show sC.zones_len = s.zones_len; rw [hs3]; exact hzl2
    · show sC.blocked_len = s.blocked_len; rw [hs3]; exact hbl2
    · show sC.config = s.config; rw [hs3]; exact hcf2'
    · intro st0 hst0
      show ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref sC.arenas.stage = ok st' ∧ _
      rw [hs3]; exact hst st0 (by rw [hsa2]; exact hst0)
  | true =>
  obtain ⟨⟨zs, backZ⟩, hmz, h⟩ := bind_eq_ok h
  have hmz' := mut_ok hlaw.1 hmz
  have hzsl : listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst sC.arenas.zones = zs.val :=
    listOf_ok _ _ _ hmz'.1
  have hzC : sC.arenas.zones = s.arenas.zones := by rw [hs3]; exact hza2
  have hrC : sC.arenas.records = s.arenas.records := by rw [hs3]; exact hra2
  have hrlC : sC.records_len = s.records_len := by rw [hs3]; exact hrl2
  have hzlt : z.val < zs.length := by
    have := hz; rw [← hzC, hzsl] at this; simpa [Slice.length] using this
  obtain ⟨zs1, hzs1, hzs1v⟩ := Library.ok_of_spec (Slice.update_spec zs z
    ({ origin := at1, origin_len := Slice.len origin, «class» := cls, soa := sC.records_len } :
      responder.ZoneRow) hzlt)
  obtain ⟨zs1', hzs1', h⟩ := bind_eq_ok h
  rw [hzs1, ok.injEq] at hzs1'
  subst hzs1'
  obtain ⟨⟨rs, backR⟩, hmr, h⟩ := bind_eq_ok h
  have hmr' := mut_ok hlaw.2.1 hmr
  have hrsl : listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst sC.arenas.records = rs.val :=
    listOf_ok _ _ _ hmr'.1
  have hrlt : sC.records_len.val < rs.length := by
    have := hr; rw [← hrC, hrsl, ← hrlC] at this; simpa [Slice.length] using this
  obtain ⟨rs1, hrs1, hrs1v⟩ := Library.ok_of_spec (Slice.update_spec rs sC.records_len
    ({ zone := z, owner := at1, owner_len := Slice.len origin, kind := responder.store.SOA,
       «class» := cls, ttl := soa_ttl, data := at2, data_len := Slice.len soa } : responder.RecordRow)
    hrlt)
  obtain ⟨rs1', hrs1', h⟩ := bind_eq_ok h
  rw [hrs1, ok.injEq] at hrs1'
  subst hrs1'
  rw [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1; subst h2
  refine ⟨(fun _ he => by cases he), fun _ => ⟨at2, ?_⟩⟩
  have hzl1 : zs1.length = zs.length := by rw [hzs1v]; simp [Slice.length]
  have hrl1 : rs1.length = rs.length := by rw [hrs1v]; simp [Slice.length]
  have hZ := listOf_ok _ _ _ (hmz'.2 zs1 hzl1)
  have hR := listOf_ok _ _ _ (hmr'.2 rs1 hrl1)
  have hoC : octetsOf MI sC = octetsOf MI sB := by rw [hs3]; rfl
  have hoF : octetsOf MI { sC with arenas := { sC.arenas with zones := backZ zs1, records := backR rs1 } } =
      octetsOf MI sB := hoC
  have hdl : at2.val + soa.length ≤ (octetsOf MI sB).length := by
    have := hlim2; rw [hn2] at this; rw [hat2]; omega
  have hownl : origin.length = on.flat.length := by
    have := congrArg List.length hx; simpa [wireOf] using this
  have hosl : Dns.slice (octetsOf MI sB) at1.val (Slice.len origin).val = on.flat := by
    rw [hat1, ← hx]; simpa using hsl1
  have hob : at1.val + (Slice.len origin).val ≤ (octetsOf MI sB).length := by
    have := hlim2; rw [hn2] at this; rw [hat1]; simp only [Slice.len_val]; omega
  have hom : (octetsOf MI sB).length + 32 ≤ Usize.max := by
    obtain ⟨sec, st, -, -, -, -, hle, hmax⟩ := hg2.sizes.arenas
    omega
  obtain ⟨rd, tbl, hdec1, hfl1, hrdl⟩ := hdec rfl (by simpa using hdl) on hv
    (by simpa using hownl) hosl hob hom
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hat2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show sC.zones_len = s.zones_len; rw [hs3]; exact hzl2
  · show sC.records_len = s.records_len; exact hrlC
  · show sC.blocked_len = s.blocked_len; rw [hs3]; exact hbl2
  · show sC.config = s.config; rw [hs3]; exact hcf2'
  · show sC.arenas.blocked = s.arenas.blocked; rw [hs3]; exact hba2
  · show sC.arenas.sections = s.arenas.sections; rw [hs3]; exact hsec2
  · show sC.octets_len.val = _; rw [hs3]; exact hn2
  · rw [hoF]; exact hf12
  · rw [hoF]; exact hlen2
  · rw [hoF]; show sC.octets_len.val ≤ _; rw [hs3]; exact hlim2
  · rw [hoF]; simpa [Slice.length] using hsl1
  · rw [hoF]; simpa [Slice.length] using hsl2
  · rw [hoF]; exact ⟨rd, tbl, by simpa using hdec1, by simpa using hfl1, by simpa using hrdl⟩
  · intro st0 hst0
    show ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref sC.arenas.stage = ok st' ∧ _
    rw [hs3]; exact hst st0 (by rw [hsa2]; exact hst0)
  · show listOf _ (backZ zs1) = _
    rw [hZ, hzs1v, Slice.set_val_eq, ← hzsl, hzC, hat1, hrlC]
  · show listOf _ (backR rs1) = _
    rw [hR, hrs1v, Slice.set_val_eq, ← hrsl, hrC, hat1, hrlC]

/-- The rules but the apex NS RRs of a zone holding its SOA RR only. -/
theorem rulesSans_soa (on : Dns.Name) (cls : Fin (2 ^ 16)) (x : Dns.RR) (hv : Dns.Name.Valid on)
    (hxn : x.name = on) (hxt : x.type.val = Dns.RRType.soa) (hxc : x.rclass = cls) :
    RulesSans ⟨on, cutsOf on [x]⟩ cls [x] := by
  have hx6 : x.type.val = 6 := hxt
  have hcuts : cutsOf on [x] = [] := by
    have := cutsOf_snoc_of_not_ns on [] x (by rw [hx6]; simp [Dns.RRType.ns])
    rw [List.nil_append] at this; rw [this]; simp [cutsOf]
  rw [hcuts]
  have hmem : ∀ r ∈ [x], r = x := fun r hr => List.mem_singleton.mp hr
  refine ⟨⟨hv, ⟨x, List.mem_singleton_self _, by rw [hxn]; exact eqv_refl _, hxc, hxt, ?_⟩,
      ?_, List.Pairwise.nil, ?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro r hr _ _ _
    obtain rfl := hmem r hr
    exact ⟨⟨eqv_refl _, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩
  · intro c hc; cases hc
  · intro r hr _ hk
    obtain rfl := hmem r hr
    rw [hx6] at hk; simp [Dns.RRType.ns] at hk
  · intro a ha hat
    obtain rfl := hmem a ha
    rw [hx6] at hat; simp at hat
  · intro r hr _ hk
    obtain rfl := hmem r hr
    rw [hx6] at hk; simp at hk
  · intro a ha hat
    obtain rfl := hmem a ha
    rw [hx6] at hat; simp [Dns.RRType.cname] at hat
  · intro d hd hdt
    obtain rfl := hmem d hd
    rw [hx6] at hdt; simp at hdt
  · intro a ha hat
    obtain rfl := hmem a ha
    rw [hx6] at hat; simp at hat
  · intro a ha b hb _
    obtain rfl := hmem a ha
    obtain rfl := hmem b hb
    rfl
  · intro r hr
    obtain rfl := hmem r hr
    exact ⟨hxc, by rw [hxn]; exact below_refl _⟩

theorem rowOk_append_zones {o : Dns.Bytes} {lim : Nat} {zs more : List responder.ZoneRow}
    {r : responder.RecordRow} {x : Dns.RR} (h : RowOk o lim zs r x) : RowOk o lim (zs ++ more) r x := by
  refine ⟨h.rr, h.owner, h.data, h.flat, ?_, h.ttl, h.kind, h.rdlen⟩
  have hz := h.zone
  cases hq : zs[r.zone.val]? with
  | none => rw [hq] at hz; cases hz
  | some q =>
    have hlt := (List.getElem?_eq_some_iff.mp hq).1
    rw [List.getElem?_append_left hlt]; exact hz

theorem zone_lt {o : Dns.Bytes} {lim : Nat} {zs : List responder.ZoneRow}
    {r : responder.RecordRow} {x : Dns.RR} (h : RowOk o lim zs r x) : r.zone.val < zs.length := by
  have hz := h.zone
  cases hq : zs[r.zone.val]? with
  | none => rw [hq] at hz; cases hz
  | some q => exact (List.getElem?_eq_some_iff.mp hq).1

/-- The store just after `zone_rows` wrote zone `z = zones_len` and its SOA
row, with both counts moved on: every rule holds but zone `z`'s apex NS RRs. -/
theorem new_zone_good {config : responder.Config}
    {s s1 : responder.Server M Z R B O S X} (hg : StoreGood MI config s)
    (origin : Slice U8) (cls : U16) (soa_ttl : U32) (soa : Slice U8) (on : Dns.Name)
    (hv : Dns.Name.Valid on) (hx : wireOf origin.val = on.flat)
    (hcls : 1 ≤ cls.val ∧ cls.val < 254) (httl : soa_ttl.val < 2 ^ 31)
    (hblk0 : ∀ br ∈ blockedRows MI s, ∀ m,
      NameAt (octetsOf MI s) s.octets_len.val br.name.val br.len.val m → ¬ Dns.Name.AtOrBelow on m)
    (hpl : ∀ j (hj : j < (recordRows MI s).length) y,
      rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y →
      ((recordRows MI s)[j]'hj).class = cls → Dns.Name.AtOrBelow y.name on →
      (((recordRows MI s)[j]'hj).kind = responder.store.NS ∨
          ((recordRows MI s)[j]'hj).kind = responder.store.DS) ∧ Dns.Name.Equiv y.name on)
    (hzroom : s.zones_len.val < (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).length)
    (hrroom : s.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (dat : Usize) (hout : ZoneRowsOut MI s s1 s.zones_len origin cls soa_ttl soa dat)
    (i4 i5 : Usize) (hi4 : i4.val = s.zones_len.val + 1) (hi5 : i5.val = s.records_len.val + 1) :
    StoreGoodW MI (some s.zones_len.val) config { s1 with zones_len := i4, records_len := i5 } := by
  set s1' : responder.Server M Z R B O S X := { s1 with zones_len := i4, records_len := i5 } with hs1'
  set zrow : responder.ZoneRow :=
    { origin := s.octets_len, origin_len := Slice.len origin, «class» := cls, soa := s.records_len }
    with hzrow
  set srow : responder.RecordRow :=
    { zone := s.zones_len, owner := s.octets_len, owner_len := Slice.len origin, kind := responder.store.SOA,
      «class» := cls, ttl := soa_ttl, data := dat, data_len := Slice.len soa } with hsrow
  have hmark := hg.sizes.octets
  have hzl0 := zoneRows_length MI (hg.toW MI none)
  have hrl0 := recordRows_length MI (hg.toW MI none)
  -- the rows in use
  have hzr' : DnsResponderRun.zoneRows MI s1' = DnsResponderRun.zoneRows MI s ++ [zrow] := by
    show (listOf _ s1.arenas.zones).take i4.val = _
    rw [hout.zones, hi4, take_set_succ _ _ _ hzroom]; rfl
  have hrr' : recordRows MI s1' = recordRows MI s ++ [srow] := by
    show (listOf _ s1.arenas.records).take i5.val = _
    rw [hout.records, hi5, take_set_succ _ _ _ hrroom]; rfl
  have hbr' : blockedRows MI s1' = blockedRows MI s := by
    show (listOf _ s1.arenas.blocked).take s1.blocked_len.val = _
    rw [hout.blocked, hout.blocked_len]; rfl
  have ho' : octetsOf MI s1' = octetsOf MI s1 := rfl
  have hol' : s1'.octets_len = s1.octets_len := rfl
  have hf : Frame (octetsOf MI s) (octetsOf MI s1') s.octets_len.val := hout.octets
  have hlim : s.octets_len.val ≤ s1'.octets_len.val := by
    rw [hol', hout.octets_len]; omega
  have hrrOld : ∀ r ∈ recordRows MI s, rrOf (octetsOf MI s1') r = rrOf (octetsOf MI s) r := by
    intro r hr; obtain ⟨x, hx⟩ := hg.rows r hr; exact rrOf_frame hx hf
  have hol : origin.length = on.flat.length := by
    have := congrArg List.length hx; simpa [wireOf] using this
  have hon : NameAt (octetsOf MI s1') s1'.octets_len.val s.octets_len.val (Slice.len origin).val on := by
    refine ⟨hv, by simpa using hol, ?_, ?_⟩
    · rw [hol', hout.octets_len]; simp
    · rw [← hx, ho']; simpa using hout.origin_at
  obtain ⟨rd, tbl, hdec, hfl, hrdl⟩ := hout.decode
  set x : Dns.RR := ⟨on, fin16 responder.store.SOA, fin16 cls, fin32 soa_ttl, rd⟩ with hxdef
  have hrow : RowOk (octetsOf MI s1') s1'.octets_len.val (DnsResponderRun.zoneRows MI s1') srow x := by
    refine new_rowOk srow on rd tbl hv hon.2.2.2 hon.2.1 hon.2.2.1
      (by rw [ho']; simp only [hsrow]; simpa using hdec)
      (by rw [ho']; simp only [hsrow]; simpa using hfl) ?_ ?_ httl ?_
      (by simp only [hsrow]; simpa using hrdl)
    · simp only [hsrow]
      rw [hol', hout.octets_len, hout.dat_val]; simp
    · simp only [hsrow, hzr']
      rw [List.getElem?_append_right (by rw [hzl0])]
      simp [hzl0, hzrow]
    · simp only [hsrow]
      rw [SOA_val]; unfold ZoneType; omega
  -- each zone's RRs
  have hrowz : ∀ r ∈ recordRows MI s, r.zone.val < s.zones_len.val := by
    intro r hr; obtain ⟨y, hy⟩ := hg.rows r hr; have := zone_lt hy; rw [hzl0] at this; exact this
  have hzrrOld : ∀ p, p ≠ s.zones_len.val → zoneRRs MI s1' p = zoneRRs MI s p := by
    intro p hp
    simp only [zoneRRs]
    rw [hrr', List.filter_append]
    have : [srow].filter (fun r => decide (r.zone.val = p)) = [] := by simp [hsrow, Ne.symm hp]
    rw [this, List.append_nil]
    apply List.filterMap_congr
    intro r hr
    exact hrrOld r (List.mem_of_mem_filter hr)
  have hzrrNew : zoneRRs MI s1' s.zones_len.val = [x] := by
    simp only [zoneRRs]
    rw [hrr', List.filter_append]
    have h1 : (recordRows MI s).filter (fun r => decide (r.zone.val = s.zones_len.val)) = [] := by
      rw [List.filter_eq_nil_iff]; intro r hr; have := hrowz r hr; simp; omega
    rw [h1, List.nil_append]
    simp only [hsrow] at hrow ⊢
    simp [hrow.rr]
  have hzoOld : ∀ p zr, zr ∈ DnsResponderRun.zoneRows MI s → p ≠ s.zones_len.val → zoneOf MI s1' p zr = zoneOf MI s p zr := by
    intro p zr hm hp
    obtain ⟨i, hi, hrow⟩ := List.getElem_of_mem hm
    obtain ⟨n, hn⟩ := ((hg.toW MI none).zoneRowsOk i hi).origin
    rw [hrow] at hn
    have h1 := nameAt_of hn
    have h2 := nameAt_of (nameAt_frame hn hf (le_refl _))
    simp only [zoneOf, hzrrOld p hp, h1, h2]
  have hzoNew : zoneOf MI s1' s.zones_len.val zrow = (⟨on, cutsOf on [x]⟩, fin16 cls, [x]) := by
    simp only [zoneOf, hzrrNew, hzrow]
    rw [nameAt_of hon]; rfl
  have hheld : (dataOf MI s1').held = (dataOf MI s).held ++ [x] := by
    simp only [dataOf]
    rw [hrr', List.filterMap_append]
    congr 1
    · exact List.filterMap_congr hrrOld
    · simp [hrow.rr]
  have hzget : ∀ p (hp : p < (DnsResponderRun.zoneRows MI s).length),
      (DnsResponderRun.zoneRows MI s1')[p]'(by rw [hzr']; simp; omega) =
        (DnsResponderRun.zoneRows MI s)[p] := by
    intro p hp; simp only [hzr']; rw [List.getElem_append_left hp]
  have hcls' : fin16 cls = x.rclass := rfl
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, sec, st, hsec0, hst0, h7, h8, h9, hhead⟩, hrowsOk, hzrows, hzones, httls,
    horig, hblks⟩ := hg
  obtain ⟨st', hst', hstl⟩ := hout.stage st hst0
  have hsecs : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s1'.arenas.sections = ok sec := by
    rw [show s1'.arenas.sections = s.arenas.sections from hout.sections]; exact hsec0
  refine ⟨⟨?_, h2, ?_, ?_, ?_, ?_, sec, st', hsecs, hst', h7, h8, ?_, by rw [hstl]; exact hhead⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show s1.config = config; rw [hout.config]; exact h1
  · show i4.val ≤ (listOf _ s1.arenas.zones).length
    rw [hout.zones, List.length_set, hi4]; omega
  · show i5.val ≤ (listOf _ s1.arenas.records).length
    rw [hout.records, List.length_set, hi5]; omega
  · show s1.blocked_len.val ≤ (listOf _ s1.arenas.blocked).length
    rw [hout.blocked, hout.blocked_len]; exact h5
  · exact hout.octets_room
  · rw [ho', hout.octets_length, hstl]; exact h9
  -- rows
  · intro r hr
    rw [hrr', List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · obtain ⟨y, hy⟩ := hrowsOk r hr
      rw [hzr']
      exact ⟨y, rowOk_append_zones (rowOk_frame hy hf hlim)⟩
    · exact ⟨x, hrow⟩
  -- zone rows
  · intro p hp
    have hp' : p < (DnsResponderRun.zoneRows MI s).length + 1 := by rw [hzr'] at hp; simpa using hp
    by_cases hpz : p < (DnsResponderRun.zoneRows MI s).length
    · rw [hzget p hpz]
      obtain ⟨⟨n, hn⟩, hc, r, hr, hr1, hr2, hr3, hr4⟩ := hzrows p hpz
      refine ⟨⟨n, nameAt_frame hn hf hlim⟩, hc, r, ?_, hr1, hr2, hr3, hr4⟩
      rw [hrr']
      obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hr
      rw [List.getElem?_append_left hlt]; exact hr
    · have hpe : p = (DnsResponderRun.zoneRows MI s).length := by omega
      subst hpe
      have : (DnsResponderRun.zoneRows MI s1')[(DnsResponderRun.zoneRows MI s).length]'hp = zrow := by
        simp only [hzr']; simp
      rw [this]
      refine ⟨⟨on, hon⟩, hcls, srow, ?_, ?_, ?_, rfl, rfl⟩
      · rw [hrr']; simp [hrl0, hzrow]
      · show s.zones_len.val = (DnsResponderRun.zoneRows MI s).length; rw [hzl0]
      · show responder.store.SOA.val = Dns.RRType.soa; rw [SOA_val]; rfl
  -- zones
  · intro zd hzd
    simp only [dataOf, List.mem_map] at hzd
    obtain ⟨⟨zr, p⟩, hpm, rfl⟩ := hzd
    obtain ⟨hpl', hpe⟩ := List.mem_zipIdx' hpm
    have hp' : p < (DnsResponderRun.zoneRows MI s).length + 1 := by rw [hzr'] at hpl'; simpa using hpl'
    by_cases hpz : p < (DnsResponderRun.zoneRows MI s).length
    · have e : zr = (DnsResponderRun.zoneRows MI s)[p] := by rw [hpe]; exact hzget p hpz
      subst e
      show RulesSans (zoneOf MI s1' p _).1 (zoneOf MI s1' p _).2.1 (zoneOf MI s1' p _).2.2
      rw [hzoOld p _ (List.getElem_mem hpz) (by rw [hzl0] at hpz; omega)]
      exact ((zoneRules_iff _ _ _).mp (hzones _ (zoneOf_mem MI s p hpz))).2
    · have hpe' : p = (DnsResponderRun.zoneRows MI s).length := by omega
      subst hpe'
      have e : zr = zrow := by
        rw [hpe]; simp only [hzr']; simp
      subst e
      show RulesSans (zoneOf MI s1' _ zrow).1 (zoneOf MI s1' _ zrow).2.1 (zoneOf MI s1' _ zrow).2.2
      rw [hzl0, hzoNew]
      exact rulesSans_soa on _ x hv rfl (by show (fin16 responder.store.SOA).val = _; rw [fin16_val, SOA_val]; rfl) rfl
  -- one TTL per RRSet
  · rw [hheld]
    have hno : ∀ a ∈ (dataOf MI s).held, ¬ Dns.SameRRSet a x := by
      intro a ha hab
      obtain ⟨j, hj, y, hy, rfl⟩ := (held_iff MI s (fun y => y = a)).mp ⟨a, ha, rfl⟩
      obtain ⟨he, hc, ht, -, -⟩ := hab
      obtain ⟨hyt, hyc, -⟩ := rrOf_fields hy
      have hjc : ((recordRows MI s)[j]'hj).class = cls := fin16_inj (by rw [← hyc]; exact hc)
      obtain ⟨hk, -⟩ := hpl j hj y hy hjc (below_of_eqv he)
      have : fin16 ((recordRows MI s)[j]'hj).kind = fin16 responder.store.SOA := by rw [← hyt]; exact ht
      rcases hk with hk | hk
      · rw [hk] at this
        have := congrArg Fin.val this
        rw [fin16_val, fin16_val, NS_val, SOA_val] at this
        cases this
      · rw [hk] at this
        have := congrArg Fin.val this
        rw [fin16_val, fin16_val, DS_val, SOA_val] at this
        cases this
    intro a ha b hb hab
    simp only [List.mem_append, List.mem_singleton] at ha hb
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · exact httls a ha b hb hab
    · exact absurd hab (hno a ha)
    · exact absurd (sameRRSet_symm hab) (hno b hb)
    · rfl
  -- origins
  · intro i j hi hj hij hc
    have hsoaOrig : ∀ p (hp : p < (DnsResponderRun.zoneRows MI s).length),
        ((DnsResponderRun.zoneRows MI s)[p]).class = cls →
        ¬ Dns.Name.Equiv (zoneOf MI s p (DnsResponderRun.zoneRows MI s)[p]).1.origin on := by
      intro p hp hpc he
      obtain ⟨⟨n, hn⟩, -, r, hr, hrz, hrk, hro, hrol⟩ := hzrows p hp
      obtain ⟨hlt, hre⟩ := List.getElem?_eq_some_iff.mp hr
      obtain ⟨y, hy⟩ := hrowsOk r (by rw [← hre]; exact List.getElem_mem hlt)
      have hyn : y.name = n := by
        have := hy.owner; rw [hro, hrol] at this; exact nameAt_unique this hn
      have hzo : (zoneOf MI s p (DnsResponderRun.zoneRows MI s)[p]).1.origin = n := by
        simp only [zoneOf, nameAt_of hn]; rfl
      rw [hzo] at he
      have hrc : r.class = cls := by
        have := hy.zone
        rw [hrz, List.getElem?_eq_getElem hp, Option.map_some, Option.some.injEq] at this
        rw [← this, hpc]
      have hy' : rrOf (octetsOf MI s)
          ((recordRows MI s)[((DnsResponderRun.zoneRows MI s)[p]).soa.val]'hlt) = some y := by
        rw [hre]; exact hy.rr
      have hjc : ((recordRows MI s)[((DnsResponderRun.zoneRows MI s)[p]).soa.val]'hlt).class = cls := by
        rw [hre]; exact hrc
      obtain ⟨hk, -⟩ := hpl _ hlt y hy' hjc (below_of_eqv (by rw [hyn]; exact he))
      rw [hre] at hk
      rcases hk with hns | hds
      · have hkind := congrArg UScalar.val hns
        rw [NS_val] at hkind
        rw [hkind] at hrk
        simp [Dns.RRType.soa] at hrk
      · have hkind := congrArg UScalar.val hds
        rw [DS_val] at hkind
        rw [hkind] at hrk
        simp [Dns.RRType.soa] at hrk
    have hi' : i < (DnsResponderRun.zoneRows MI s).length + 1 := by rw [hzr'] at hi; simpa using hi
    have hj' : j < (DnsResponderRun.zoneRows MI s).length + 1 := by rw [hzr'] at hj; simpa using hj
    have hlast : (DnsResponderRun.zoneRows MI s1')[(DnsResponderRun.zoneRows MI s).length]'(by
        rw [hzr']; simp) = zrow := by simp only [hzr']; simp
    have hzoNew' : (zoneOf MI s1' (DnsResponderRun.zoneRows MI s).length zrow).1.origin = on := by
      rw [hzl0, hzoNew]
    by_cases hiz : i < (DnsResponderRun.zoneRows MI s).length <;>
      by_cases hjz : j < (DnsResponderRun.zoneRows MI s).length
    · rw [hzget i hiz, hzget j hjz] at hc ⊢
      rw [hzoOld i _ (List.getElem_mem hiz) (by rw [hzl0] at hiz; omega),
        hzoOld j _ (List.getElem_mem hjz) (by rw [hzl0] at hjz; omega)]
      exact horig i j hiz hjz hij hc
    · have hje : j = (DnsResponderRun.zoneRows MI s).length := by omega
      subst hje
      rw [hzget i hiz, hlast] at hc ⊢
      rw [hzoOld i _ (List.getElem_mem hiz) (by rw [hzl0] at hiz; omega), hzoNew']
      exact hsoaOrig i hiz hc
    · have hie : i = (DnsResponderRun.zoneRows MI s).length := by omega
      subst hie
      rw [hzget j hjz, hlast] at hc ⊢
      rw [hzoOld j _ (List.getElem_mem hjz) (by rw [hzl0] at hjz; omega), hzoNew']
      exact fun he => hsoaOrig j hjz hc.symm (eqv_symm he)
    · exact absurd (by omega : i = j) hij
  -- blocked names
  · intro b hb
    rw [hbr'] at hb
    obtain ⟨m, hm, hno⟩ := hblks b hb
    refine ⟨m, nameAt_frame hm hf hlim, ?_⟩
    rw [hheld]
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact hno y hy
    · exact hblk0 b hb m hm
  -- the apex NS RRs of every other zone
  · intro p hp hw
    have hp' : p < (DnsResponderRun.zoneRows MI s).length + 1 := by rw [hzr'] at hp; simpa using hp
    have hpz : p < (DnsResponderRun.zoneRows MI s).length := by
      by_contra hc
      exact hw (by rw [show p = s.zones_len.val by omega])
    rw [hzget p hpz, hzoOld p _ (List.getElem_mem hpz) (by rw [hzl0] at hpz; omega)]
    exact ((zoneRules_iff _ _ _).mp (hzones _ (zoneOf_mem MI s p hpz))).1

open Classical in
/-- How many indices below `a` meet `P`. -/
noncomputable def matchCount (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | a + 1 => matchCount P a + if P a then 1 else 0

theorem matchCount_succ_pos (P : Nat → Prop) (a : Nat) (h : P a) :
    matchCount P (a + 1) = matchCount P a + 1 := by
  simp [matchCount, h]

theorem matchCount_succ_neg (P : Nat → Prop) (a : Nat) (h : ¬ P a) :
    matchCount P (a + 1) = matchCount P a := by
  simp [matchCount, h]

theorem matchCount_mono (P : Nat → Prop) (a b : Nat) (h : a ≤ b) : matchCount P a ≤ matchCount P b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    exact le_refl _
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le h with h' | h'
    · have h1 := ih (by omega)
      have h2 : matchCount P b ≤ matchCount P (b + 1) := by
        by_cases hp : P b
        · have := matchCount_succ_pos P b hp; omega
        · have := matchCount_succ_neg P b hp; omega
      omega
    · subst h'
      exact le_refl _

theorem matchCount_congr (P Q : Nat → Prop) (a : Nat) (h : ∀ j, j < a → (P j ↔ Q j)) :
    matchCount P a = matchCount Q a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have e := ih (fun j hj => h j (by omega))
    by_cases hp : P a
    · rw [matchCount_succ_pos P a hp, matchCount_succ_pos Q a ((h a (by omega)).mp hp), e]
    · rw [matchCount_succ_neg P a hp, matchCount_succ_neg Q a (fun hq => hp ((h a (by omega)).mpr hq)), e]

/-- Row `j` of `s` is an NS row of CLASS `cls` owned by `on` (what
`cut_rows` counts). -/
def CutMatch (s : responder.Server M Z R B O S X) (cls : U16) (on : Dns.Name) (j : Nat) : Prop :=
  ∃ (hj : j < (recordRows MI s).length) (y : Dns.RR),
    rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧
    ((recordRows MI s)[j]'hj).kind = responder.store.NS ∧ ((recordRows MI s)[j]'hj).class = cls ∧
    Dns.Name.Equiv y.name on

/-- Row `j` of `s` is an NS row of CLASS `cls` of a zone other than `z`
owned by `on` (what `mirror_cut` copies into zone `z`). -/
def MirrorMatch (s : responder.Server M Z R B O S X) (z : Usize) (cls : U16) (on : Dns.Name) (j : Nat) :
    Prop :=
  ∃ (hj : j < (recordRows MI s).length) (y : Dns.RR),
    rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧ ((recordRows MI s)[j]'hj).zone ≠ z ∧
    ((recordRows MI s)[j]'hj).kind = responder.store.NS ∧ ((recordRows MI s)[j]'hj).class = cls ∧
    Dns.Name.Equiv y.name on

/-- The rows of `t` are those of `s` and copies into zone `z` of rows of `s`
`MirrorMatch` picks, one for each such row below `i3`, `bef` rows in all. -/
def MirrorRows (s : responder.Server M Z R B O S X) (z : Usize) (cls : U16) (on : Dns.Name)
    (t : responder.Server M Z R B O S X) (bef i3 : Nat) : Prop :=
  ∃ L : List responder.RecordRow, recordRows MI t = recordRows MI s ++ L ∧
    bef = s.records_len.val + L.length ∧
    (∀ q ∈ L, ∃ j, ∃ hj : j < (recordRows MI s).length, MirrorMatch MI s z cls on j ∧
      q = { (recordRows MI s)[j] with zone := z }) ∧
    (∀ j (hj : j < (recordRows MI s).length), j < i3 → MirrorMatch MI s z cls on j →
      { (recordRows MI s)[j] with zone := z } ∈ L) ∧
    L.length = matchCount (MirrorMatch MI s z cls on) i3 ∧
    L.Pairwise (fun a b => ∃ ja jb, ∃ (hja : ja < (recordRows MI s).length) (hjb : jb < (recordRows MI s).length),
      ja < jb ∧ a = { (recordRows MI s)[ja] with zone := z } ∧ b = { (recordRows MI s)[jb] with zone := z } ∧
      MirrorMatch MI s z cls on ja ∧ MirrorMatch MI s z cls on jb) ∧
    (∀ q ∈ L, ∃ j, ∃ hj : j < (recordRows MI s).length, j < i3 ∧ MirrorMatch MI s z cls on j ∧
      q = { (recordRows MI s)[j] with zone := z })

/-- Two NS rows at `on` of CLASS `cls`, where every RR of the CLASS at or
below `on` is NS at `on`, hold no two copies of one RR: in one zone by
`Cuts.nodup`, in two zones one of them would have its origin at `on`, and its
SOA RR there. -/
theorem cutMatch_apart {config : responder.Config} {s : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s) (hc : Cuts MI s) (on : Dns.Name) (cls : U16)
    (hpl : ∀ j, j < (DnsResponderRun.zoneRows MI s).length → ∀ a ∈ zoneRRs MI s j,
      a.rclass = fin16 cls → Dns.Name.AtOrBelow a.name on →
      (a.type.val = Dns.RRType.ns ∨ a.type.val = 43) ∧ Dns.Name.Equiv a.name on)
    {ja jb : Nat} (hja : ja < (recordRows MI s).length) (hjb : jb < (recordRows MI s).length) (hlt : ja < jb)
    (hca : CutMatch MI s cls on ja) {x y : Dns.RR}
    (hx : x ∈ rrOf (octetsOf MI s) ((recordRows MI s)[ja]'hja))
    (hy : y ∈ rrOf (octetsOf MI s) ((recordRows MI s)[jb]'hjb)) : ¬ Dns.SameRR x y := by
  intro hxy
  have hB := base_of MI hg
  have hzone : ∀ j (hj : j < (recordRows MI s).length),
      ((recordRows MI s)[j]'hj).zone.val < (DnsResponderRun.zoneRows MI s).length := by
    intro j hj
    obtain ⟨xa, hxa⟩ := hg.rows _ (List.getElem_mem hj)
    have hz := hxa.zone
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at hz
    simp at hz
  have hka := hzone ja hja
  have hkb := hzone jb hjb
  have hxm : x ∈ zoneRRs MI s ((recordRows MI s)[ja]'hja).zone.val := (mem_zoneRRs MI s _ x).mpr ⟨ja, hja, rfl, hx⟩
  have hym : y ∈ zoneRRs MI s ((recordRows MI s)[jb]'hjb).zone.val := (mem_zoneRRs MI s _ y).mpr ⟨jb, hjb, rfl, hy⟩
  by_cases hk : ((recordRows MI s)[ja]'hja).zone.val = ((recordRows MI s)[jb]'hjb).zone.val
  · have hnd := hc.nodup _ hka
    simp only [zoneRRs] at hnd
    rw [List.pairwise_filterMap, List.pairwise_filter, List.pairwise_iff_getElem] at hnd
    exact hnd ja jb hja hjb hlt (by simp) (by simp [hk]) x hx y hy hxy
  · obtain ⟨hja', x', hx', -, hxc, hxo⟩ := hca
    have hxx : x' = x := Option.some.inj (hx'.symm.trans hx)
    subst hxx
    have hxcl : x'.rclass = fin16 cls := by rw [(rrOf_fields hx').2.1, hxc]
    have key : ∀ k (hk : k < (DnsResponderRun.zoneRows MI s).length), clOf MI s k = x'.rclass →
        Dns.Name.Equiv x'.name (orgOf MI s k) → False := by
      intro k hk hkc he
      obtain ⟨a, ha, hae, hat⟩ := hB.soa k hk
      have hac : a.rclass = fin16 cls := by rw [(hB.inZone k hk a ha).1, hkc, hxcl]
      have hab : Dns.Name.AtOrBelow a.name on :=
        DnsResponderStoreShare.below_eqv (eqv_trans hae (eqv_trans (eqv_symm he) hxo))
      have := (hpl k hk a ha hac hab).1
      rw [hat] at this
      simp [Dns.RRType.ns, Dns.RRType.soa] at this
    rcases DnsResponderStoreShare.holder_at hB hc.share.owned hka hkb hk hxm hym hxy.1.1 hxy.1.2.1 with h | h
    · exact key _ hka (hB.inZone _ hka x' hxm).1.symm h
    · exact key _ hkb ((hB.inZone _ hkb y hym).1.symm.trans hxy.1.2.1.symm) h

/-- `cut_rows_loop` counts the rows `CutMatch` picks. -/
theorem cut_rows_count (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (x : Slice U8) (on : Dns.Name) (hv : Dns.Name.Valid on)
    (hx : (x.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = on.flat ++ [])
    (cls : U16) :
    ∀ k (n i r : Usize), s.records_len.val - i.val ≤ k → i.val ≤ s.records_len.val →
      responder.store.Server.cut_rows_loop MI s x cls n i = ok r →
      r.val + matchCount (CutMatch MI s cls on) i.val =
        n.val + matchCount (CutMatch MI s cls on) s.records_len.val := by
  intro k
  induction k with
  | zero =>
    intro n i r hk hle h
    rw [responder.store.Server.cut_rows_loop] at h
    have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    have e : i.val = s.records_len.val := by omega
    rw [e]
  | succ k ih =>
    intro n i r hk hle h
    rw [responder.store.Server.cut_rows_loop] at h
    by_cases hlt : i < s.records_len
    swap
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      have e : i.val = s.records_len.val := by simp only [UScalar.lt_equiv, not_lt] at hlt; omega
      rw [e]
    have hi : i.val < s.records_len.val := by simpa using hlt
    obtain ⟨hil, y, b, hrec, hy, hown, hbv⟩ := owned_by_spec MI hlaw hg i hi x 0#usize on [] hv hx
    simp only [hlt, ↓reduceIte, hrec, bind_ok] at h
    obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have hi1e : i1.val = i.val + 1 := by have h' := add_val hi1; simp at h'; omega
    have hrec' := ih n1 i1 r (by omega) (by omega) h
    rw [hi1e] at hrec'
    split at hn1
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨b', hb', hn1⟩ := bind_eq_ok hn1
      rw [hown, ok.injEq] at hb'
      subst hb'
      split at hn1
      · rename_i hbt
        have hm : CutMatch MI s cls on i.val := ⟨hil, y, hy.rr, hc.1, hc.2, hbv.mp hbt⟩
        have e := add_val hn1
        simp at e
        rw [matchCount_succ_pos _ _ hm] at hrec'
        omega
      · rename_i hbf
        rw [ok.injEq] at hn1
        have hm : ¬ CutMatch MI s cls on i.val := by
          rintro ⟨hj', y', hy', -, -, he⟩
          rw [hy.rr, Option.some.injEq] at hy'
          rw [← hy'] at he
          exact hbf (hbv.mpr he)
        rw [matchCount_succ_neg _ _ hm, ← hn1] at hrec'
        exact hrec'
    · rename_i hc
      rw [ok.injEq] at hn1
      have hm : ¬ CutMatch MI s cls on i.val := by
        rintro ⟨hj', y', -, hk', hc', -⟩
        apply hc
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hk', hc'⟩
      rw [matchCount_succ_neg _ _ hm, ← hn1] at hrec'
      exact hrec'

/-- `zone_place_ok` accepting: every zone of the CLASS with the origin at or
below its own has a cut at or above it (the closest such zone delegates the
origin, `cut_of`; a zone above that one has a cut above the closest zone's
origin, `NestedV`). -/
theorem zone_place_ok_place (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    (hn : DnsResponderStoreShare.NestedV (DnsResponderRun.zoneRows MI s).length (orgOf MI s) (clOf MI s)
      (cutsAt MI s))
    (origin : Slice U8) (cls : U16) (on : Dns.Name) (hv : Dns.Name.Valid on) (hx : wireOf origin.val = on.flat)
    (h : responder.store.Server.zone_place_ok MI s origin cls = ok (.Ok ())) :
    ∀ i, i < (DnsResponderRun.zoneRows MI s).length → clOf MI s i = fin16 cls →
      Dns.Name.AtOrBelow on (orgOf MI s i) → ∃ c ∈ cutsAt MI s i, Dns.Name.AtOrBelow on c := by
  have hy0 : (origin.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      on.flat ++ [] := by simpa [wireOf] using hx
  have hB := base_of MI hg
  have hlen := zoneRows_length MI hg
  unfold responder.store.Server.zone_place_ok at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hbz := best_zone_max MI hlaw hg origin 0#usize on [] hv hy0 cls (s.zones_len.val + 1) none 0#usize
    0#usize o (by omega) (by simp) (fun _ j hj => by simp at hj) ho
  intro i hi hci hoi
  cases o with
  | none => exact absurd hoi (hbz.2 rfl i hi hci)
  | some p =>
    obtain ⟨hpl, hpc, hpn, hpmax⟩ := hbz.1 p rfl
    have hpcut : ∃ c ∈ cutsAt MI s p.val, Dns.Name.AtOrBelow on c := by
      simp only at h
      obtain ⟨o1, -, h⟩ := bind_eq_ok h
      obtain ⟨zr, -, h⟩ := bind_eq_ok h
      obtain ⟨c, -, h⟩ := bind_eq_ok h
      split at h
      · simp at h
      obtain ⟨o2, ho2, h⟩ := bind_eq_ok h
      obtain ⟨d, hd, h⟩ := bind_eq_ok h
      split at h
      · rename_i hdt
        cases o2 with
        | none =>
          have : d = false := by simpa using hd.symm
          rw [this] at hdt
          cases hdt
        | some q =>
          have hpv : p.val < s.zones_len.val := by rw [← hlen]; exact hpl
          obtain ⟨hpl', hzp⟩ := zone_view MI hlaw hg p hpv
          obtain ⟨onp, honp⟩ := (hg.zoneRowsOk p.val hpl).origin
          unfold responder.store.Server.cut_of at ho2
          rw [hzp, bind_ok] at ho2
          obtain ⟨⟨hj, y, hy, hyz, hyk, hyb, hyn, hny⟩, -⟩ := cut_of_loop_spec MI hlaw hg p origin 0#usize on []
            hv hy0 _ _ onp honp (s.records_len.val + 1) none 0#usize 0#usize _ (by omega) (by simp)
            (fun _ j hj => by simp at hj) ho2 q rfl
          have hyp : y ∈ zoneRRs MI s p.val := (mem_zoneRRs MI s _ y).mpr ⟨q.val, hj, by rw [hyz], hy⟩
          have hyt : y.type.val = Dns.RRType.ns := by
            rw [(rrOf_fields hy).1, fin16_val, hyk, NS_val]; rfl
          obtain ⟨c, hc, hyc⟩ := (cutsOf_props onp (zoneRRs MI s p.val)).2.2 y hyp hyt hyb hyn
          refine ⟨c, ?_, DnsResponderStoreShare.below_tr hny hyc⟩
          rw [cutsAt_of MI s hpl, orgOf_nameAt MI s hpl honp]
          exact hc
      · simp at h
    by_cases hip : i = p.val
    · rw [hip]; exact hpcut
    · rcases DnsResponderStoreShare.below_total hoi hpn with hb | hb
      · exact absurd (DnsResponderStoreShare.below_of_length hb (hpmax i hi hci hoi))
          (hB.distinct i p.val hi hpl hip (hci.trans hpc.symm))
      · obtain ⟨c, hc, hpc'⟩ := hn i p.val hi hpl hip (hci.trans hpc.symm) hb
        exact ⟨c, hc, DnsResponderStoreShare.below_tr hpn hpc'⟩

/-- What `mirror_cut` keeps of the store `s` it starts from: everything but
the record rows past the first `B1` and the record count, which only grows. -/
structure MirrorKept (s t : responder.Server M Z R B O S X) (B1 : Nat) : Prop where
  zones : t.arenas.zones = s.arenas.zones
  blocked : t.arenas.blocked = s.arenas.blocked
  octets : t.arenas.octets = s.arenas.octets
  stage : t.arenas.stage = s.arenas.stage
  sections : t.arenas.sections = s.arenas.sections
  length : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst t.arenas.records).length =
    (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length
  pre : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst t.arenas.records).take B1 =
    (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).take B1
  count : B1 ≤ t.records_len.val

/-- `mirror_cut_loop` from the store `s`, zone `z` and its row `zr`: every
row it copies into zone `z` is an NS row of another zone owned by `z`'s
origin, so the invariant (but `z`'s apex NS RRs) holds after each copy. -/
theorem mirror_loop_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    (s : responder.Server M Z R B O S X) (z : Usize) (zr : responder.ZoneRow)
    (hzr : responder.store.Server.zone MI s z = ok zr) (hzl : z.val < s.zones_len.val)
    (on : Dns.Name) (hon : NameAt (octetsOf MI s) s.octets_len.val zr.origin.val zr.origin_len.val on)
    (hlenS : (recordRows MI s).length = s.records_len.val)
    (hroomS : s.records_len.val + matchCount (MirrorMatch MI s z zr.class on) s.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length) :
    ∀ k (bef : Usize) (a : responder.Arenas M Z R B O S X) (i3 : Usize)
      (r : Usize × responder.Arenas M Z R B O S X),
      s.records_len.val - i3.val ≤ k →
      StoreGoodW MI (some z.val) config { s with records_len := bef, arenas := a } →
      MirrorKept MI s { s with records_len := bef, arenas := a } s.records_len.val →
      MirrorRows MI s z zr.class on { s with records_len := bef, arenas := a } bef.val i3.val →
      i3.val ≤ s.records_len.val →
      responder.store.Server.mirror_cut_loop MI s.zones_len bef s.blocked_len s.octets_len s.config
        s.truncate a s.scratch z s.records_len zr.origin zr.class i3 = ok r →
      StoreGoodW MI (some z.val) config { s with records_len := r.1, arenas := r.2 } ∧
        MirrorKept MI s { s with records_len := r.1, arenas := r.2 } s.records_len.val ∧
        MirrorRows MI s z zr.class on { s with records_len := r.1, arenas := r.2 } r.1.val
          s.records_len.val := by
  intro k
  induction k with
  | zero =>
    intro bef a i3 r hk hg hkm hmr hi3le h
    rw [responder.store.Server.mirror_cut_loop] at h
    have : ¬ i3 < s.records_len := by simp only [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    have e : i3.val = s.records_len.val := by omega
    rw [e] at hmr
    exact ⟨hg, hkm, hmr⟩
  | succ k ih =>
    intro bef a i3 r hk hg hkm hmr hi3le h
    rw [responder.store.Server.mirror_cut_loop] at h
    by_cases hlt : i3 < s.records_len
    swap
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      have e : i3.val = s.records_len.val := by simp only [UScalar.lt_equiv, not_lt] at hlt; omega
      rw [e] at hmr
      exact ⟨hg, hkm, hmr⟩
    simp only [hlt, ↓reduceIte] at h
    set σ : responder.Server M Z R B O S X := { s with records_len := bef, arenas := a } with hσ
    have hi3 : i3.val < σ.records_len.val := by
      have := hkm.count
      have e : σ.records_len = bef := rfl
      rw [e] at this
      simp only [UScalar.lt_equiv] at hlt; show i3.val < bef.val; omega
    obtain ⟨hil, y, hrec, hy⟩ := row_view MI hlaw hg i3 hi3
    have hi3s : i3.val < s.records_len.val := by simpa using hlt
    have hjs : i3.val < (recordRows MI s).length := by rw [hlenS]; exact hi3s
    have hσo : octetsOf MI σ = octetsOf MI s := by
      show wireOf (listOf _ a.octets) = wireOf (listOf _ s.arenas.octets)
      rw [show a.octets = s.arenas.octets from hkm.octets]
    obtain ⟨L, hL, hbefL, hLc, hLcov, hLn, hLp, hLb⟩ := hmr
    have hrowσ : (recordRows MI σ)[i3.val]'hil = (recordRows MI s)[i3.val]'hjs := by
      rw [List.getElem_of_eq hL hil]
      exact List.getElem_append_left hjs
    have hrrs : rrOf (octetsOf MI s) ((recordRows MI s)[i3.val]'hjs) = some y := by
      rw [← hrowσ, ← hσo]; exact hy.rr
    obtain ⟨row, hrow, h⟩ := bind_eq_ok h
    have hrow' : row = (recordRows MI σ)[i3.val]'hil := by
      have : responder.store.Server.record MI σ i3 = ok row := hrow
      rw [hrec, ok.injEq] at this; exact this.symm
    subst hrow'
    obtain ⟨⟨i4, a1⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨i5, hi5, hnx⟩ := bind_eq_ok h
    have hi5v := add_val hi5
    -- the state goes on with no copy
    have hi5e : i5.val = i3.val + 1 := by have h' := hi5v; simp at h'; omega
    have hstay : i4 = bef → a1 = a → ¬ MirrorMatch MI s z zr.class on i3.val →
        StoreGoodW MI (some z.val) config { s with records_len := r.1, arenas := r.2 } ∧
          MirrorKept MI s { s with records_len := r.1, arenas := r.2 } s.records_len.val ∧
          MirrorRows MI s z zr.class on { s with records_len := r.1, arenas := r.2 } r.1.val
            s.records_len.val := by
      intro e1 e2 hnm; subst e1; subst e2
      refine ih i4 a1 i5 r (by omega) hg hkm ⟨L, hL, hbefL, hLc, fun j hj hj5 hmj => ?_, ?_, hLp,
        fun q hq => ?_⟩ (by omega) hnx
      · by_cases hji : j = i3.val
        · rw [hji] at hmj; exact absurd hmj hnm
        · exact hLcov j hj (by omega) hmj
      · rw [hi5e, matchCount_succ_neg _ _ hnm]; exact hLn
      · obtain ⟨j, hj, hji, hmj, he⟩ := hLb q hq
        exact ⟨j, hj, by omega, hmj, he⟩
    -- zone `z` as the state reads it
    have hzσ : responder.store.Server.zone MI σ z = ok zr := by
      have e : responder.store.Server.zone MI σ z = responder.store.Server.zone MI s z := by
        unfold responder.store.Server.zone
        rw [show σ.arenas.zones = s.arenas.zones from hkm.zones]
      rw [e]; exact hzr
    have hzlσ : z.val < σ.zones_len.val := hzl
    obtain ⟨hzl', hzv⟩ := zone_view MI hlaw hg z hzlσ
    rw [hzσ, ok.injEq] at hzv
    obtain ⟨on2, hon2⟩ := (hg.zoneRowsOk z.val hzl').origin
    rw [← hzv] at hon2
    have hon2e : on2 = on := by
      have h' := hon2
      rw [hσo] at h'
      exact nameAt_unique h' hon
    obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw σ
    split at hp
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨hcz, hck⟩, hcc⟩ := hc
      obtain ⟨o1, ho1, hp⟩ := bind_eq_ok hp
      have ho1' : o1 = oc := by
        have : responder.store.Server.octets MI σ = ok o1 := ho1
        rw [hoc, ok.injEq] at this; exact this.symm
      subst ho1'
      obtain ⟨sn, hsn, hsnv⟩ := DnsEngineNames.zones_same_name_rfc o1 o1 _ zr.origin y.name on2 _ _
        hy.owner.1 hon2.1 (drop_of_nameAt o1 hov hy.owner) (drop_of_nameAt o1 hov hon2)
      obtain ⟨b, hb, hp⟩ := bind_eq_ok hp
      rw [hsn, ok.injEq] at hb
      subst hb
      cases sn with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hp
        refine hstay hp.1.symm hp.2.symm ?_
        rintro ⟨hj', y', hy', -, -, -, he'⟩
        rw [hrrs, Option.some.injEq] at hy'
        rw [← hy', ← hon2e] at he'
        exact absurd (hsnv.mpr he') (by simp)
      | true =>
      simp only [↓reduceIte] at hp
      obtain ⟨s1, hs1, hp⟩ := bind_eq_ok hp
      obtain ⟨⟨i6, t⟩, hpt, hp⟩ := bind_eq_ok hp
      change ok (i6, { a with records := t }) = ok (i4, a1) at hp
      rw [ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      have hs1l := listOf_ok _ _ _ hs1
      split at hpt
      swap
      · exfalso
        rename_i hnroom
        apply hnroom
        have hm3 : MirrorMatch MI s z zr.class on i3.val :=
          ⟨hjs, y, hrrs, by rw [← hrowσ]; exact hcz, by rw [← hrowσ]; exact hck,
            by rw [← hrowσ]; exact hcc, by rw [← hon2e]; exact hsnv.mp rfl⟩
        have hc1 := matchCount_succ_pos (MirrorMatch MI s z zr.class on) i3.val hm3
        have hc2 := matchCount_mono (MirrorMatch MI s z zr.class on) (i3.val + 1) s.records_len.val
          (by omega)
        have hlen1 : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst a.records).length =
            (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length := hkm.length
        rw [hs1l] at hlen1
        have : bef.val < s1.val.length := by omega
        simpa [Slice.length] using this
      rename_i hroomc
      obtain ⟨⟨s2, back⟩, hm, hpt⟩ := bind_eq_ok hpt
      obtain ⟨hm1, hm2⟩ := mut_ok hlaw.2.1 hm
      have hs12 : s2 = s1 := by rw [hs1, ok.injEq] at hm1; exact hm1.symm
      subst hs12
      obtain ⟨s3, hs3, hpt⟩ := bind_eq_ok hpt
      obtain ⟨i7, hi7, hpt⟩ := bind_eq_ok hpt
      rw [ok.injEq, Prod.mk.injEq] at hpt
      obtain ⟨rfl, rfl⟩ := hpt
      have hbl : bef.val < s2.length := by simpa using hroomc
      obtain ⟨s3', hs3', hs3v⟩ := Library.ok_of_spec (Slice.update_spec s2 bef
        { ((recordRows MI σ)[i3.val]'hil) with zone := z } hbl)
      rw [hs3', ok.injEq] at hs3
      subst hs3
      have hi7v : i7.val = bef.val + 1 := by have := add_val hi7; simpa using this
      have hl3 : s3'.length = s2.length := by rw [hs3v]; simp [Slice.length]
      have hlist3 := listOf_ok _ _ _ (hm2 s3' hl3)
      -- the copied row and its RR
      set row' : responder.RecordRow := { ((recordRows MI σ)[i3.val]'hil) with zone := z } with hrow'
      have hrr' : rrOf (octetsOf MI σ) row' = some y := by
        have := hy.rr; unfold rrOf at this ⊢; exact this
      have hyt : y.type.val = 2 := by
        rw [(rrOf_fields hy.rr).1, fin16_val, hck, NS_val]
      have heq : Dns.Name.Equiv on2 y.name := eqv_symm (hsnv.mp rfl)
      have hzoσ : (zoneOf MI σ z.val ((DnsResponderRun.zoneRows MI σ)[z.val]'hzl')).1.origin = on2 := by
        rw [← hzv]; simp only [zoneOf, nameAt_of hon2]; rfl
      have hrules : RulesSans ⟨on2, cutsOf on2 (zoneRRs MI σ z.val)⟩
          (fin16 ((DnsResponderRun.zoneRows MI σ)[z.val]'hzl').class) (zoneRRs MI σ z.val) := by
        have := hg.zones _ (zoneOf_mem MI σ z.val hzl')
        simp only [zoneOf] at this
        rw [← hzv] at this ⊢
        simp only [nameAt_of hon2] at this
        exact this
      have hrowok : RowOk (octetsOf MI σ) σ.octets_len.val (DnsResponderRun.zoneRows MI σ) row' y := by
        refine ⟨hrr', hy.owner, hy.data, hy.flat, ?_, hy.ttl, hy.kind, hy.rdlen⟩
        show ((DnsResponderRun.zoneRows MI σ)[z.val]?).map responder.ZoneRow.class =
          some ((recordRows MI σ)[i3.val]'hil).class
        rw [List.getElem?_eq_getElem hzl', Option.map_some, ← hzv, hcc]
      have hroom' : σ.records_len.val <
          (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst σ.arenas.records).length := by
        show bef.val < _; rw [show σ.arenas.records = a.records from rfl, hs1l]; exact hbl
      have hheld : y ∈ (dataOf MI σ).held := by
        simp only [dataOf, List.mem_filterMap]
        exact ⟨_, List.getElem_mem hil, hy.rr⟩
      have hg' := good_pushed MI hg row' y hrowok hroom'
        (by
          show NewRR (zoneRRs MI σ z.val) y
          exact newRR_ns on2 _ _ hrules y hyt (Or.inl heq))
        (by
          intro hz'
          show Dns.Name.AtOrBelow y.name (zoneOf MI σ z.val ((DnsResponderRun.zoneRows MI σ)[z.val]'hz')).1.origin
          rw [hzoσ]; exact below_of_eqv (eqv_symm heq))
        (fun a ha hab => hg.ttls a ha y hheld hab)
        (by
          intro br hbr m hm
          obtain ⟨m0, hm0, hno⟩ := hg.blocked br hbr
          rw [nameAt_unique hm hm0]
          exact hno y hheld)
        (by
          intro hz'
          show NewDS (zoneOf MI σ z.val ((DnsResponderRun.zoneRows MI σ)[z.val]'hz')).1.origin
            (zoneRRs MI σ z.val) y
          rw [hzoσ]
          exact newDS_ns on2 _ _ hrules y hyt (Or.inl heq))
        (back s3') i7 rfl hi7v
        (by
          rw [hlist3]
          show s3'.val.length = (listOf _ a.records).length
          rw [hs1l]; simpa [Slice.length] using hl3)
        (by
          rw [hlist3, hs3v, Slice.set_val_eq, hi7v, take_set_succ _ _ _ hbl]
          congr 1
          show s2.val.take bef.val = (listOf _ a.records).take bef.val
          rw [hs1l])
      have hm3 : MirrorMatch MI s z zr.class on i3.val :=
        ⟨hjs, y, hrrs, by rw [← hrowσ]; exact hcz, by rw [← hrowσ]; exact hck,
          by rw [← hrowσ]; exact hcc, by rw [← hon2e]; exact eqv_symm heq⟩
      have hrows' : recordRows MI { s with records_len := i7, arenas := { a with records := back s3' } } =
          recordRows MI σ ++ [row'] := by
        show (listOf _ (back s3')).take i7.val = _
        rw [hlist3, hs3v, Slice.set_val_eq, hi7v, take_set_succ _ _ _ hbl]
        congr 1
        show s2.val.take bef.val = (listOf _ a.records).take bef.val
        rw [hs1l]
      have hmr' : MirrorRows MI s z zr.class on { s with records_len := i7, arenas := { a with records := back s3' } }
          i7.val i5.val := by
        have hlenL : (L ++ [row']).length = L.length + 1 := by simp
        have hc1 := matchCount_succ_pos (MirrorMatch MI s z zr.class on) i3.val hm3
        refine ⟨L ++ [row'], by rw [hrows', hL, List.append_assoc], by omega,
          fun q hq => ?_, fun j hj hj5 hmj => ?_, by rw [hi5e]; omega, ?_, fun q hq => ?_⟩
        · rw [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | hq
          · exact hLc q hq
          · refine ⟨i3.val, hjs, hm3, ?_⟩
            rw [hq, hrow', hrowσ]
        · rw [List.mem_append, List.mem_singleton]
          by_cases hji : j = i3.val
          · right
            subst hji
            rw [hrow', hrowσ]
          · left
            exact hLcov j hj (by omega) hmj
        · rw [List.pairwise_append]
          refine ⟨hLp, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton] at hb
          obtain ⟨j, hj, hji, hmj, he⟩ := hLb a ha
          exact ⟨j, i3.val, hj, hjs, hji, he, by rw [hb, hrow', hrowσ], hmj, hm3⟩
        · rw [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | hq
          · obtain ⟨j, hj, hji, hmj, he⟩ := hLb q hq
            exact ⟨j, hj, by omega, hmj, he⟩
          · exact ⟨i3.val, hjs, by omega, hm3, by rw [hq, hrow', hrowσ]⟩
      refine ih i7 { a with records := back s3' } i5 r (by omega) hg' ?_ hmr' (by omega) hnx
      refine ⟨hkm.zones, hkm.blocked, hkm.octets, hkm.stage, hkm.sections, ?_, ?_, ?_⟩
      · show (listOf _ (back s3')).length = _
        rw [hlist3, ← hkm.length]; show s3'.val.length = (listOf _ a.records).length
        rw [hs1l]; simpa [Slice.length] using hl3
      · show (listOf _ (back s3')).take s.records_len.val = _
        rw [hlist3, hs3v, Slice.set_val_eq, List.take_set_of_le (by have := hkm.count; exact this)]
        rw [← hs1l]; exact hkm.pre
      · show s.records_len.val ≤ i7.val
        have := hkm.count
        have e : σ.records_len = bef := rfl
        rw [e] at this
        omega
    · rename_i hc
      rw [ok.injEq, Prod.mk.injEq] at hp
      refine hstay hp.1.symm hp.2.symm ?_
      rintro ⟨hj', y', -, h1, h2, h3, -⟩
      rw [← hrowσ] at h1 h2 h3
      apply hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
      exact ⟨⟨h1, h2⟩, h3⟩

/-- A refused call that left everything read as it was keeps the invariant. -/
theorem good_of_kept {config : responder.Config} {s t : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s) (hk : Kept MI s t) : StoreGoodW MI w config t := by
  refine good_of_view MI hg hk.config ?_ ?_ ?_ hk.zones_len hk.records_len hk.blocked_len
    hk.octets_len ?_ ?_ ?_ hk.octets hk.octets_length hk.stage hk.sections
  · simp only [DnsResponderRun.zoneRows, hk.zones, hk.zones_len]
  · simp only [recordRows, hk.records, hk.records_len]
  · simp only [blockedRows, hk.blocked, hk.blocked_len]
  · rw [hk.zones]
  · rw [hk.records]
  · rw [hk.blocked]

/-- A state whose zone rows are those of `s` and more, its octets kept below
the mark: the view reads the zones of `s` as `s` does. -/
theorem org_extend {config : responder.Config} {s s2 : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s) (extra : List responder.ZoneRow)
    (hz : DnsResponderRun.zoneRows MI s2 = DnsResponderRun.zoneRows MI s ++ extra)
    (hf : Frame (octetsOf MI s) (octetsOf MI s2) s.octets_len.val) :
    ∀ k, k < (DnsResponderRun.zoneRows MI s).length → orgOf MI s2 k = orgOf MI s k ∧ clOf MI s2 k = clOf MI s k := by
  intro k hk
  have hk2 : k < (DnsResponderRun.zoneRows MI s2).length := by rw [hz, List.length_append]; omega
  have he : (DnsResponderRun.zoneRows MI s2)[k]'hk2 = (DnsResponderRun.zoneRows MI s)[k]'hk := by
    rw [List.getElem_of_eq hz hk2]; exact List.getElem_append_left hk
  obtain ⟨n0, hn0⟩ := (hg.zoneRowsOk k hk).origin
  refine ⟨?_, ?_⟩
  · rw [orgOf_eq MI s2 hk2, orgOf_eq MI s hk, he]
    simp only [zoneOf, nameAt_of hn0, nameAt_of (nameAt_frame hn0 hf (le_refl _))]
  · rw [clOf_eq MI s2 hk2, clOf_eq MI s hk, he]

/-- A state whose record rows are those of `s` and rows of zones past those of
`s`, its octets kept below the mark: the zones of `s` hold what they held. -/
theorem rrs_extend {config : responder.Config} {s s2 : responder.Server M Z R B O S X} {w : Option Nat}
    (hg : StoreGoodW MI w config s) (more : List responder.RecordRow)
    (hr : recordRows MI s2 = recordRows MI s ++ more)
    (hm : ∀ r ∈ more, (DnsResponderRun.zoneRows MI s).length ≤ r.zone.val)
    (hf : Frame (octetsOf MI s) (octetsOf MI s2) s.octets_len.val) :
    ∀ k, k < (DnsResponderRun.zoneRows MI s).length → zoneRRs MI s2 k = zoneRRs MI s k := by
  intro k hk
  simp only [zoneRRs]
  rw [hr, List.filter_append]
  have : more.filter (fun r => decide (r.zone.val = k)) = [] := by
    rw [List.filter_eq_nil_iff]; intro r hr'; have := hm r hr'; simp; omega
  rw [this, List.append_nil]
  apply List.filterMap_congr
  intro r hr'
  obtain ⟨x, hx⟩ := hg.rows r (List.mem_of_mem_filter hr')
  exact rrOf_frame hx hf

/-- `add_zone` keeps the invariant. -/
theorem add_zone_good (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s s' : responder.Server M Z R B O S X} (hg : StoreGood MI config s)
    (origin : Slice U8) (cls : U16) (soa_ttl : U32) (soa : Slice U8) (ns : responder.store.Data)
    (res : core.result.Result Usize responder.Refusal)
    (h : responder.store.Server.add_zone MI s origin cls soa_ttl soa ns = ok (res, s')) :
    StoreGood MI config s' := by
  have hgw := hg.toW MI none
  have hmark := hg.sizes.octets
  have hsame : ∀ e, ok (core.result.Result.Err e, s) = ok (res, s') → StoreGood MI config s' := by
    intro e he; rw [ok.injEq, Prod.mk.injEq] at he; rw [← he.2]; exact hg
  unfold responder.store.Server.add_zone at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact hsame _ h
  obtain ⟨on, hv, hx⟩ := names_valid_true origin hb
  have hy0 : (origin.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      on.flat ++ [] := by simpa [wireOf] using hx
  simp only [↓reduceIte] at h
  split at h
  · exact hsame _ h
  rename_i hcl
  have hcls : 1 ≤ cls.val ∧ cls.val < 254 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, ge_iff_le, UScalar.le_equiv, not_le] at hcl
    obtain ⟨⟨h1, h2⟩, -⟩ := hcl
    refine ⟨?_, by scalar_tac⟩
    have : cls.val ≠ 0 := by intro h0; exact h1 (UScalar.eq_of_val_eq (by simpa using h0))
    omega
  have httl : soa_ttl.val < 2 ^ 31 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, ge_iff_le, UScalar.le_equiv, not_le] at hcl
    have := hcl.2; scalar_tac
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  split at h
  · exact hsame _ h
  rename_i hns
  have hnsk : ns.kind = responder.store.NS := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true, not_or,
      not_not] at hns
    exact hns.1
  have hb1t : b1 = true := by
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true, not_or,
      not_not] at hns
    simpa using hns.2
  obtain ⟨b2, hb2, hb2v⟩ := is_blocked_spec MI hlaw hgw origin on hv hx
  obtain ⟨b2', hb2', h⟩ := bind_eq_ok h
  rw [hb2, ok.injEq] at hb2'
  subst hb2'
  cases b2
  swap
  · simp only [↓reduceIte] at h; exact hsame _ h
  have hblk0 := hb2v rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    rw [residual_err e r0 hr0] at h; exact hsame _ h
  | Ok u =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf
  have hpl := zone_place_ok_spec MI hlaw hgw origin cls on hv hx (by cases u; exact hr)
  have hplace := zone_place_ok_place MI hlaw hgw (Cuts.of_good MI hg).nested origin cls on hv hx
    (by cases u; exact hr)
  obtain ⟨i, hcr, h⟩ := bind_eq_ok h
  obtain ⟨rows, hrows, h⟩ := bind_eq_ok h
  obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  obtain ⟨sl1, hsl1, h⟩ := bind_eq_ok h
  split at h
  · exact hsame _ h
  rename_i hroom
  have hrowsv : rows.val = 3 + i.val := by have := add_val hrows; simpa using this
  have hi2v := add_val hi2
  have hsll := listOf_ok _ _ _ hsl
  have hsll1 := listOf_ok _ _ _ hsl1
  have hzroom : s.zones_len.val < (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).length := by
    rw [hsll]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, ge_iff_le, UScalar.le_equiv, not_le,
      gt_iff_lt, UScalar.lt_equiv, not_lt, Slice.len_val] at hroom
    simpa [Slice.length] using hroom.1
  have hrroom : s.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length := by
    rw [hsll1]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, ge_iff_le, UScalar.le_equiv, not_le,
      gt_iff_lt, UScalar.lt_equiv, not_lt, Slice.len_val] at hroom
    have := hroom.2
    simp only [Slice.length] at this ⊢
    omega
  have hrfit : s.records_len.val + 3 + i.val ≤
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length := by
    rw [hsll1]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, ge_iff_le, UScalar.le_equiv, not_le,
      gt_iff_lt, UScalar.lt_equiv, not_lt, Slice.len_val] at hroom
    have := hroom.2
    simp only [Slice.length] at this ⊢
    omega
  obtain ⟨⟨made, s1⟩, hzr, h⟩ := bind_eq_ok h
  obtain ⟨hzerr, hzok⟩ := zone_rows_spec MI hlaw hgw s.zones_len origin cls soa_ttl soa made hzroom
    hrroom on hv hx hzr
  cases made with
  | Err why =>
    change ok (core.result.Result.Err why, { s1 with octets_len := s.octets_len }) = ok (res, s') at h
    rw [ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact StoreGood.ofCuts MI (good_of_kept MI hgw (hzerr why rfl)) (fun _ _ h => by cases h)
      (Cuts.of_kept MI hgw (hzerr why rfl) (Cuts.of_good MI hg))
  | Ok u2 =>
  obtain ⟨dat, hout⟩ := hzok (by cases u2; rfl)
  obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
  obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
  have hi4v : i4.val = s.zones_len.val + 1 := by have := add_val hi4; simpa using this
  have hi5v : i5.val = s.records_len.val + 1 := by have := add_val hi5; simpa using this
  have hg1 := new_zone_good MI hg origin cls soa_ttl soa on hv hx hcls httl hblk0 hpl hzroom hrroom dat
    hout i4 i5 hi4v hi5v
  set s1' : responder.Server M Z R B O S X := { s1 with zones_len := i4, records_len := i5 } with hs1'
  obtain ⟨s2, hm, h⟩ := bind_eq_ok h
  unfold responder.store.Server.mirror_cut at hm
  obtain ⟨zr, hzr0, hm⟩ := bind_eq_ok hm
  obtain ⟨⟨ri, ra⟩, hloop, hm⟩ := bind_eq_ok hm
  change ok { s1' with records_len := ri, arenas := ra } = ok s2 at hm
  rw [ok.injEq] at hm
  have hzl1 : s.zones_len.val < s1'.zones_len.val := by show _ < i4.val; omega
  -- the rows of `s1'`: those of `s`, then the new zone and its SOA row
  have hzl0 := zoneRows_length MI hgw
  have hrl0 := recordRows_length MI hgw
  set zrow : responder.ZoneRow :=
    { origin := s.octets_len, origin_len := Slice.len origin, «class» := cls, soa := s.records_len }
    with hzrow
  set srow : responder.RecordRow :=
    { zone := s.zones_len, owner := s.octets_len, owner_len := Slice.len origin, kind := responder.store.SOA,
      «class» := cls, ttl := soa_ttl, data := dat, data_len := Slice.len soa } with hsrow
  have hzrows1 : DnsResponderRun.zoneRows MI s1' = DnsResponderRun.zoneRows MI s ++ [zrow] := by
    show (listOf _ s1.arenas.zones).take i4.val = _
    rw [hout.zones, hi4v, take_set_succ _ _ _ hzroom]; rfl
  have hrows1 : recordRows MI s1' = recordRows MI s ++ [srow] := by
    show (listOf _ s1.arenas.records).take i5.val = _
    rw [hout.records, hi5v, take_set_succ _ _ _ hrroom]; rfl
  have hrowz : ∀ r ∈ recordRows MI s, r.zone.val < s.zones_len.val := by
    intro r hr; obtain ⟨y, hy⟩ := hgw.rows r hr; have := zone_lt hy; rw [hzl0] at this; exact this
  have hrrOld : ∀ r ∈ recordRows MI s, rrOf (octetsOf MI s1) r = rrOf (octetsOf MI s) r := by
    intro r hr; obtain ⟨x, hx⟩ := hgw.rows r hr; exact rrOf_frame hx hout.octets
  have hol0 : origin.length = on.flat.length := by
    have := congrArg List.length hx; simpa [wireOf] using this
  have honA : NameAt (octetsOf MI s1) s1.octets_len.val s.octets_len.val (Slice.len origin).val on := by
    refine ⟨hv, by simpa using hol0, ?_, ?_⟩
    · rw [hout.octets_len]; simp
    · rw [← hx]; simpa using hout.origin_at
  have hzrz : zr = zrow := by
    obtain ⟨hzl1', hzv⟩ := zone_view MI hlaw hg1 s.zones_len hzl1
    rw [hzr0, ok.injEq] at hzv
    rw [hzv]
    have e := List.getElem_of_eq hzrows1 hzl1'
    rw [e, List.getElem_append_right (by omega)]
    simp [hzl0]
  have hzrc : zr.class = cls := by rw [hzrz]
  -- what `mirror_cut` copies, counted as `cut_rows` counts
  have hmm : ∀ j, j < s.records_len.val →
      (MirrorMatch MI s1' s.zones_len zr.class on j ↔ CutMatch MI s cls on j) := by
    intro j hj
    have hjs : j < (recordRows MI s).length := by rw [hrl0]; exact hj
    have hj1 : j < (recordRows MI s1').length := by rw [hrows1, List.length_append]; omega
    have he : (recordRows MI s1')[j]'hj1 = (recordRows MI s)[j]'hjs := by
      rw [List.getElem_of_eq hrows1 hj1]; exact List.getElem_append_left hjs
    have hrr : rrOf (octetsOf MI s1') ((recordRows MI s)[j]'hjs) =
        rrOf (octetsOf MI s) ((recordRows MI s)[j]'hjs) := hrrOld _ (List.getElem_mem hjs)
    have hzne : ((recordRows MI s)[j]'hjs).zone ≠ s.zones_len := by
      intro hzz; have := hrowz _ (List.getElem_mem hjs); rw [hzz] at this; omega
    constructor
    · rintro ⟨hj', y, hy, -, hk, hc, he'⟩
      rw [he, hrr] at hy
      rw [he] at hk hc
      exact ⟨hjs, y, hy, hk, by rw [hc, hzrc], he'⟩
    · rintro ⟨hj', y, hy, hk, hc, he'⟩
      exact ⟨hj1, y, by rw [he, hrr]; exact hy, by rw [he]; exact hzne, by rw [he]; exact hk,
        by rw [he, hc, hzrc], he'⟩
  have hmmR : ¬ MirrorMatch MI s1' s.zones_len zr.class on s.records_len.val := by
    rintro ⟨hj', y, -, hz', -⟩
    apply hz'
    rw [List.getElem_of_eq hrows1 hj', List.getElem_append_right (by omega)]
    simp [hrl0, hsrow]
  have hcount : matchCount (MirrorMatch MI s1' s.zones_len zr.class on) (s.records_len.val + 1) = i.val := by
    rw [matchCount_succ_neg _ _ hmmR, matchCount_congr _ _ _ hmm]
    have hci := cut_rows_count MI hlaw hgw origin on hv hy0 cls (s.records_len.val + 1) 0#usize 0#usize i
      (by omega) (by simp) hcr
    simp [matchCount] at hci
    omega
  have hon1' : NameAt (octetsOf MI s1') s1'.octets_len.val zr.origin.val zr.origin_len.val on := by
    rw [hzrz]; exact honA
  have hroomS : s1'.records_len.val + matchCount (MirrorMatch MI s1' s.zones_len zr.class on) s1'.records_len.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s1'.arenas.records).length := by
    show i5.val + matchCount (MirrorMatch MI s1' s.zones_len zr.class on) i5.val <
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s1.arenas.records).length
    rw [hi5v, hcount, hout.records, List.length_set]
    omega
  obtain ⟨hg2, hkm2, hmr2⟩ := mirror_loop_spec MI hlaw s1' s.zones_len zr hzr0 hzl1 on hon1'
    (recordRows_length MI hg1) hroomS (s1'.records_len.val + 1)
    s1'.records_len s1'.arenas 0#usize (ri, ra) (by omega) hg1
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_refl _⟩
    ⟨[], (List.append_nil _).symm, by simp, by simp, fun j _ hj0 _ => absurd hj0 (by simp),
      by simp [matchCount], List.Pairwise.nil, fun q hq => absurd hq (by simp)⟩ (by simp) hloop
  have hs2 : s2 = { s1' with records_len := ri, arenas := ra } := hm.symm
  rw [← hs2] at hg2 hkm2 hmr2
  obtain ⟨⟨r1, s3⟩, har, h⟩ := bind_eq_ok h
  obtain ⟨hg3, hout3, hcut3⟩ := add_record_goodW MI hlaw hg2 s.zones_len ns r1 har
  -- the zone rows and the origin of the new zone, through to `s3`
  have hzs3 : s3.arenas.zones = s1.arenas.zones := by
    rw [hout3.grows.zones, hkm2.zones]
  have hzl3 : s3.zones_len = i4 := by
    rw [hout3.grows.zones_len, hs2]
  have hoctl2 : s2.octets_len = s1.octets_len := by rw [hs2]
  have hoct2 : octetsOf MI s2 = octetsOf MI s1 := by
    show wireOf (listOf _ s2.arenas.octets) = wireOf (listOf _ s1.arenas.octets)
    rw [show s2.arenas.octets = s1'.arenas.octets from hkm2.octets]
  have hol : origin.length = on.flat.length := by
    have := congrArg List.length hx; simpa [wireOf] using this
  have hon1 : NameAt (octetsOf MI s1) s1.octets_len.val s.octets_len.val (Slice.len origin).val on := by
    refine ⟨hv, by simpa using hol, ?_, ?_⟩
    · rw [hout.octets_len]; simp
    · rw [← hx]; simpa using hout.origin_at
  have hon3 : NameAt (octetsOf MI s3) s3.octets_len.val s.octets_len.val (Slice.len origin).val on := by
    have hf2 : Frame (octetsOf MI s1) (octetsOf MI s2) s1.octets_len.val :=
      ⟨hout.octets_room, by rw [hoct2]; exact hout.octets_room, by rw [hoct2]⟩
    have hn2 := nameAt_frame hon1 hf2 (le_refl _)
    rw [← hoctl2] at hn2
    exact nameAt_frame hn2 hout3.grows.octets hout3.grows.mark
  -- the policy after `mirror_cut`: `s` with zone `n`, its SOA RR and the NS RRs at its origin
  have hc2 : Cuts MI s2 := by
    obtain ⟨L2, hL2, -, hL2c, hL2cov, -, hL2p, -⟩ := hmr2
    have hcs := Cuts.of_good MI hg
    have hB := base_of MI hgw
    have hzrows2 : DnsResponderRun.zoneRows MI s2 = DnsResponderRun.zoneRows MI s ++ [zrow] := by
      rw [← hzrows1]
      show (listOf _ s2.arenas.zones).take s2.zones_len.val = (listOf _ s1'.arenas.zones).take s1'.zones_len.val
      rw [hkm2.zones, show s2.zones_len = s1'.zones_len by rw [hs2]]
    have hrows2 : recordRows MI s2 = recordRows MI s ++ (srow :: L2) := by
      rw [hL2, hrows1, List.append_assoc]; rfl
    have hf2 : Frame (octetsOf MI s) (octetsOf MI s2) s.octets_len.val := by rw [hoct2]; exact hout.octets
    have hn : (DnsResponderRun.zoneRows MI s).length < (DnsResponderRun.zoneRows MI s2).length := by
      rw [hzrows2, List.length_append]; simp
    have hl2 : (DnsResponderRun.zoneRows MI s2).length = (DnsResponderRun.zoneRows MI s).length + 1 := by
      rw [hzrows2, List.length_append]; simp
    have hzn : (DnsResponderRun.zoneRows MI s2)[(DnsResponderRun.zoneRows MI s).length]'hn = zrow := by
      rw [List.getElem_of_eq hzrows2 hn, List.getElem_append_right (by omega)]
      simp
    have horgcl := org_extend MI hgw [zrow] hzrows2 hf2
    have hon2 : NameAt (octetsOf MI s2) s2.octets_len.val s.octets_len.val (Slice.len origin).val on := by
      rw [hoct2, hoctl2]; exact honA
    have horg' : orgOf MI s2 (DnsResponderRun.zoneRows MI s).length = on := by
      rw [orgOf_eq MI s2 hn, hzn]
      simp only [zoneOf, hzrow, nameAt_of hon2]; rfl
    have hcl' : clOf MI s2 (DnsResponderRun.zoneRows MI s).length = fin16 cls := by
      rw [clOf_eq MI s2 hn, hzn]
    -- the copies' zone is the new one
    have hL2z : ∀ q ∈ L2, q.zone = s.zones_len := by
      intro q hq; obtain ⟨j, hj, -, hqe⟩ := hL2c q hq; rw [hqe]
    have hrrOld2 := rrs_extend MI hgw (srow :: L2) hrows2 (fun r hr => by
      rcases List.mem_cons.mp hr with hr | hr
      · rw [hr, hzl0]
      · rw [hL2z r hr, hzl0]) hf2
    -- the SOA RR
    obtain ⟨soaRR, hsoaok⟩ := hg2.rows srow (by rw [hrows2]; simp)
    have hsoan : soaRR.name = on := by
      have h1 := hsoaok.owner
      rw [hsrow] at h1
      exact nameAt_unique h1 hon2
    have hsoaf := rrOf_fields hsoaok.rr
    -- a copy's RR is that of the row it copies, of the store `s`
    have hcopyrr : ∀ q ∈ L2, ∃ j, ∃ hj : j < (recordRows MI s).length,
        CutMatch MI s cls on j ∧ rrOf (octetsOf MI s2) q = rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) ∧
        q = { (recordRows MI s)[j] with zone := s.zones_len } := by
      intro q hq
      obtain ⟨j, hj, hmj, hqe⟩ := hL2c q hq
      have hjR : j < s.records_len.val := by
        have hj2 : j < s.records_len.val + 1 := by
          have := hj
          rw [hrows1, List.length_append, hrl0] at this
          simpa using this
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj2) with h' | h'
        · exact h'
        · exact (hmmR (by rw [← h']; exact hmj)).elim
      have hjs : j < (recordRows MI s).length := by rw [hrl0]; exact hjR
      have he : (recordRows MI s1')[j]'hj = (recordRows MI s)[j]'hjs := by
        rw [List.getElem_of_eq hrows1 hj]; exact List.getElem_append_left hjs
      refine ⟨j, hjs, (hmm j hjR).mp hmj, ?_, by rw [hqe, he]⟩
      rw [hqe, he, hoct2]
      have e : rrOf (octetsOf MI s1) { (recordRows MI s)[j]'hjs with zone := s.zones_len } =
          rrOf (octetsOf MI s1) ((recordRows MI s)[j]'hjs) := by unfold rrOf; rfl
      rw [e]
      exact hrrOld _ (List.getElem_mem hjs)
    -- a copy of row `j`, read in `s2`, is row `j`'s RR in `s`
    have hcopy2 : ∀ j (hj : j < (recordRows MI s1').length), MirrorMatch MI s1' s.zones_len zr.class on j →
        ∃ hjs : j < (recordRows MI s).length, CutMatch MI s cls on j ∧
          rrOf (octetsOf MI s2) { (recordRows MI s1')[j]'hj with zone := s.zones_len } =
            rrOf (octetsOf MI s) ((recordRows MI s)[j]'hjs) := by
      intro j hj hmj
      have hjR : j < s.records_len.val := by
        have hj2 : j < s.records_len.val + 1 := by
          have := hj
          rw [hrows1, List.length_append, hrl0] at this
          simpa using this
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj2) with h' | h'
        · exact h'
        · exact (hmmR (by rw [← h']; exact hmj)).elim
      have hjs : j < (recordRows MI s).length := by rw [hrl0]; exact hjR
      have he : (recordRows MI s1')[j]'hj = (recordRows MI s)[j]'hjs := by
        rw [List.getElem_of_eq hrows1 hj]; exact List.getElem_append_left hjs
      refine ⟨hjs, (hmm j hjR).mp hmj, ?_⟩
      rw [he, hoct2]
      have e : rrOf (octetsOf MI s1) { (recordRows MI s)[j]'hjs with zone := s.zones_len } =
          rrOf (octetsOf MI s1) ((recordRows MI s)[j]'hjs) := by unfold rrOf; rfl
      rw [e]
      exact hrrOld _ (List.getElem_mem hjs)
    have hz2n : zoneRRs MI s2 (DnsResponderRun.zoneRows MI s).length =
        soaRR :: L2.filterMap (rrOf (octetsOf MI s2)) := by
      simp only [zoneRRs]
      rw [hrows2, List.filter_append]
      have h1 : (recordRows MI s).filter (fun r => decide (r.zone.val = (DnsResponderRun.zoneRows MI s).length)) = [] := by
        rw [List.filter_eq_nil_iff]; intro r hr; have := hrowz r hr; simp; omega
      have h3 : (srow :: L2).filter (fun r => decide (r.zone.val = (DnsResponderRun.zoneRows MI s).length)) =
          srow :: L2 := by
        rw [List.filter_eq_self]
        intro q hq
        rcases List.mem_cons.mp hq with hq | hq
        · rw [hq, hsrow]; simp [hzl0]
        · rw [hL2z q hq]; simp [hzl0]
      rw [h1, h3, List.nil_append, List.filterMap_cons_some hsoaok.rr]
    -- `zone_place_ok`'s check, read on the zone RRs
    have hplR : ∀ j, j < (DnsResponderRun.zoneRows MI s).length → ∀ a ∈ zoneRRs MI s j,
        a.rclass = fin16 cls → Dns.Name.AtOrBelow a.name on →
        (a.type.val = Dns.RRType.ns ∨ a.type.val = 43) ∧ Dns.Name.Equiv a.name on := by
      intro j _ a ha hac hab
      obtain ⟨r, hr, -, hra⟩ := (mem_zoneRRs MI s j a).mp ha
      obtain ⟨hat, hacl, -⟩ := rrOf_fields hra
      obtain ⟨hk, he⟩ := hpl r hr a hra (fin16_inj (hacl.symm.trans hac)) hab
      refine ⟨?_, he⟩
      rw [hat, fin16_val]
      exact hk.imp (fun h => by simp [h, NS_val, Dns.RRType.ns])
        (fun h => by simp [h, DS_val])
    have hshare := DnsResponderStoreShare.Share.add_zone hB hcs.share on (fin16 cls) soaRR
      (L2.filterMap (rrOf (octetsOf MI s2))) (orgOf MI s2) (clOf MI s2) (zoneRRs MI s2)
      (fun k hk => (horgcl k hk).1) horg' (fun k hk => (horgcl k hk).2) hcl' hrrOld2 hz2n hplR
      ⟨by rw [hsoan]; exact eqv_refl _, by
        rw [hsoaf.1, fin16_val]; show responder.store.SOA.val = Dns.RRType.soa; rw [SOA_val]; rfl,
        hsoaf.2.1⟩
      (by
        intro c hc
        obtain ⟨q, hq, hqc⟩ := List.mem_filterMap.mp hc
        obtain ⟨j, hj, ⟨hj', y, hy, hk, hcl, he⟩, hqr, -⟩ := hcopyrr q hq
        rw [hqr, hy, Option.some.injEq] at hqc
        rw [← hqc]
        have hzj := hrowz _ (List.getElem_mem hj)
        refine ⟨((recordRows MI s)[j]'hj).zone.val, by rw [hzl0]; exact hzj,
          (mem_zoneRRs MI s _ y).mpr ⟨j, hj, rfl, hy⟩, ?_, ?_, he⟩
        · rw [(rrOf_fields hy).1, fin16_val, hk, NS_val]; rfl
        · rw [(rrOf_fields hy).2.1, hcl])
      (by
        intro j _ b hb hbt hbc hbe
        obtain ⟨r, hr, -, hrb⟩ := (mem_zoneRRs MI s j b).mp hb
        obtain ⟨hbt', hbc', -⟩ := rrOf_fields hrb
        have hR : r < s.records_len.val := by rw [← hrl0]; exact hr
        have hcm : CutMatch MI s cls on r := ⟨hr, b, hrb, by
          rw [UScalar.eq_equiv, NS_val]; rw [hbt', fin16_val] at hbt; exact hbt,
          fin16_inj (hbc'.symm.trans hbc), hbe⟩
        have hr1 : r < (recordRows MI s1').length := by rw [hrows1, List.length_append]; omega
        have hin := hL2cov r hr1 (by show r < i5.val; omega) ((hmm r hR).mpr hcm)
        have he : (recordRows MI s1')[r]'hr1 = (recordRows MI s)[r]'hr := by
          rw [List.getElem_of_eq hrows1 hr1]; exact List.getElem_append_left hr
        rw [he] at hin
        refine List.mem_filterMap.mpr ⟨_, hin, ?_⟩
        rw [hoct2]
        have e : rrOf (octetsOf MI s1) { (recordRows MI s)[r]'hr with zone := s.zones_len } =
            rrOf (octetsOf MI s1) ((recordRows MI s)[r]'hr) := by unfold rrOf; rfl
        rw [e, hrrOld _ (List.getElem_mem hr)]
        exact hrb)
    have hcuts2 : ∀ k, k < (DnsResponderRun.zoneRows MI s).length → cutsAt MI s2 k = cutsAt MI s k := by
      intro k hk
      rw [cutsAt_of MI s2 (by omega), cutsAt_of MI s hk, (horgcl k hk).1, hrrOld2 k hk]
    have hnest := DnsResponderStoreShare.NestedV.add_zone hB hcs.nested on (fin16 cls) (orgOf MI s2)
      (clOf MI s2) (cutsAt MI s2) (fun k hk => (horgcl k hk).1) horg' (fun k hk => (horgcl k hk).2) hcl'
      hcuts2 hplR hplace
    -- no zone holds two copies of one RR: the old zones are as in `s`; the
    -- new one holds its SOA RR and one copy of each NS row at its origin
    have hcopies : (L2.filterMap (rrOf (octetsOf MI s2))).Pairwise (fun a b => ¬ Dns.SameRR a b) := by
      rw [List.pairwise_filterMap]
      refine List.Pairwise.imp (fun {a b} hab => ?_) hL2p
      obtain ⟨ja, jb, hja, hjb, hlt, rfl, rfl, hma, hmb⟩ := hab
      intro x hx y hy hxy
      obtain ⟨hjas, hca, hra⟩ := hcopy2 ja hja hma
      obtain ⟨hjbs, -, hrb⟩ := hcopy2 jb hjb hmb
      rw [hra] at hx
      rw [hrb] at hy
      exact cutMatch_apart MI hgw hcs on cls hplR hjas hjbs hlt hca hx hy hxy
    have hnd2 : ∀ k, k < (DnsResponderRun.zoneRows MI s2).length →
        (zoneRRs MI s2 k).Pairwise (fun a b => ¬ Dns.SameRR a b) := by
      intro k hk
      rw [hl2] at hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | hk
      · rw [hrrOld2 k hk]; exact hcs.nodup k hk
      · subst hk
        rw [hz2n, List.pairwise_cons]
        refine ⟨fun c hc hsc => ?_, hcopies⟩
        obtain ⟨q, hq, hqc⟩ := List.mem_filterMap.mp hc
        obtain ⟨j, hj, ⟨hj', y, hy, hk, -, -⟩, hqr, -⟩ := hcopyrr q hq
        rw [hqr, hy, Option.some.injEq] at hqc
        subst hqc
        have h6 : soaRR.type.val = Dns.RRType.soa := by
          rw [hsoaf.1, fin16_val]; show responder.store.SOA.val = Dns.RRType.soa; rw [SOA_val]; rfl
        have h2 : y.type.val = Dns.RRType.ns := by rw [(rrOf_fields hy).1, fin16_val, hk, NS_val]; rfl
        rw [hsc.1.2.2.1, h2] at h6
        simp [Dns.RRType.ns, Dns.RRType.soa] at h6
    exact ⟨by rw [hl2]; exact hshare, by rw [hl2]; exact hnest, hnd2⟩
  cases r1 with
  | Ok u3 =>
    change ok (core.result.Result.Ok s.zones_len, s3) = ok (res, s') at h
    rw [ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    refine StoreGood.ofCuts MI hg3 (fun p hp hw => ?_) (hcut3 hc2)
    rw [Option.some.injEq] at hw
    subst hw
    obtain ⟨n, hnv, hnx, y, hy, hyt, hye⟩ := hout3.added (by cases u3; rfl)
    have hn0 : (ns.owner.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
        n.flat ++ [] := by simpa [wireOf] using hnx
    obtain ⟨b1', hb1', hb1v⟩ := DnsEngineNames.zones_same_name_rfc ns.owner origin 0#usize 0#usize n on
      [] [] hnv hv hn0 hy0
    rw [hb1, ok.injEq] at hb1'
    subst hb1'
    have hnon : Dns.Name.Equiv n on := hb1v.mp hb1t
    have hzr3 : (DnsResponderRun.zoneRows MI s3)[s.zones_len.val]'hp =
        { origin := s.octets_len, origin_len := Slice.len origin, «class» := cls, soa := s.records_len } := by
      simp only [DnsResponderRun.zoneRows, hzs3, hzl3, hout.zones]
      simp [hzroom]
    have hrules := hg3.zones _ (zoneOf_mem MI s3 s.zones_len.val hp)
    rw [hzr3] at hrules ⊢
    have hzo : (zoneOf MI s3 s.zones_len.val
        { origin := s.octets_len, origin_len := Slice.len origin, «class» := cls, soa := s.records_len }).1.origin = on := by
      simp only [zoneOf, nameAt_of hon3]; rfl
    refine ⟨y, hy, by rw [hzo]; exact eqv_trans hye hnon, ?_, ?_⟩
    · exact (hrules.2.2.2.2 y hy).1
    · rw [hyt, fin16_val, hnsk, NS_val]; rfl
  | Err why =>
    change ok (core.result.Result.Err why,
      { s3 with zones_len := s.zones_len, records_len := s.records_len, octets_len := s.octets_len }) =
      ok (res, s') at h
    rw [ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    have hk3 := hout3.kept why rfl
    have eZ : DnsResponderRun.zoneRows MI { s3 with zones_len := s.zones_len, records_len := s.records_len, octets_len := s.octets_len } = DnsResponderRun.zoneRows MI s := by
      show (listOf _ s3.arenas.zones).take s.zones_len.val = (listOf _ s.arenas.zones).take s.zones_len.val
      rw [hzs3, hout.zones, List.take_set_of_le (le_refl _)]
    have eR : recordRows MI { s3 with zones_len := s.zones_len, records_len := s.records_len, octets_len := s.octets_len } = recordRows MI s := by
      show (listOf _ s3.arenas.records).take s.records_len.val =
        (listOf _ s.arenas.records).take s.records_len.val
      rw [hk3.records]
      have hpre := hkm2.pre
      have e1 : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s2.arenas.records).take s.records_len.val =
          ((listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s2.arenas.records).take s1'.records_len.val).take
            s.records_len.val := by
        rw [List.take_take, Nat.min_eq_left (by show _ ≤ i5.val; omega)]
      rw [e1, hpre, List.take_take, Nat.min_eq_left (by show _ ≤ i5.val; omega)]
      show (listOf _ s1.arenas.records).take s.records_len.val = _
      rw [hout.records, List.take_set_of_le (le_refl _)]
    have eF : Frame (octetsOf MI s) (octetsOf MI { s3 with zones_len := s.zones_len, records_len := s.records_len, octets_len := s.octets_len }) s.octets_len.val := by
      show Frame (octetsOf MI s) (octetsOf MI s3) s.octets_len.val
      have h13 := hk3.octets
      rw [hoct2, hoctl2] at h13
      exact frame_trans hout.octets h13 (by rw [hout.octets_len]; omega)
    refine StoreGood.ofCuts MI (good_of_view MI hgw ?_ eZ eR ?_ rfl rfl ?_ rfl ?_ ?_ ?_ eF ?_ ?_ ?_)
      (fun _ _ h => by cases h)
      (Cuts.of_view MI (SameView.of_frame MI hgw eZ eR eF) (Cuts.of_good MI hg))
    · show s3.config = s.config
      rw [hk3.config, hs2]; exact hout.config
    · show (listOf _ s3.arenas.blocked).take s3.blocked_len.val = (listOf _ s.arenas.blocked).take s.blocked_len.val
      rw [hk3.blocked, hk3.blocked_len, hkm2.blocked, hs2]
      show (listOf _ s1.arenas.blocked).take s1.blocked_len.val = _
      rw [hout.blocked, hout.blocked_len]
    · show s3.blocked_len = s.blocked_len
      rw [hk3.blocked_len, hs2]; exact hout.blocked_len
    · show (listOf _ s3.arenas.zones).length = _
      rw [hzs3, hout.zones, List.length_set]
    · show (listOf _ s3.arenas.records).length = _
      rw [hk3.records, hkm2.length]
      show (listOf _ s1.arenas.records).length = _
      rw [hout.records, List.length_set]
    · show (listOf _ s3.arenas.blocked).length = _
      rw [hk3.blocked, hkm2.blocked]
      show (listOf _ s1.arenas.blocked).length = _
      rw [hout.blocked]
    · show (octetsOf MI s3).length = _
      rw [hk3.octets_length, hoct2, hout.octets_length]
    · intro st hst
      obtain ⟨st1, hst1, hl1⟩ := hout.stage st hst
      have hst2 : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s2.arenas.stage = ok st1 := by
        rw [hkm2.stage]; exact hst1
      obtain ⟨st3, hst3, hl3⟩ := hk3.stage st1 hst2
      exact ⟨st3, hst3, by rw [hl3, hl1]⟩
    · show s3.arenas.sections = s.arenas.sections
      rw [hk3.sections, hkm2.sections]; exact hout.sections

end AddZone

/-! ## The store calls of a run -/

/-- Every store call of a run (`add_zone`, `add_record`, `block`) keeps the
invariant. -/
theorem called_good {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}
    (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} (hg : StoreGood MI config s) (c : Call) (a : Returned)
    (hc : Called MI s c a s') (hu : ∀ l r addrs q o k, c ≠ .udp l r addrs q o k)
    (ht : ∀ k st o b a', c ≠ .tcp k st o b a') : StoreGood MI config s' := by
  cases c with
  | udp l r addrs q o k => exact absurd rfl (hu l r addrs q o k)
  | tcp k st o b a' => exact absurd rfl (ht k st o b a')
  | addZone o cl t so ns =>
    cases a <;> simp only [Called] at hc
    exact add_zone_good MI hlaw hg o cl t so ns _ hc
  | addRecord zone rec =>
    cases a <;> simp only [Called] at hc
    exact add_record_good MI hlaw hg zone rec _ hc
  | block nm =>
    cases a <;> simp only [Called] at hc
    exact block_good MI hlaw hg nm _ hc

/-- `DnsResponderLift.AnswerContracts.store` for `StoreGood`. -/
theorem store_good {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} :
    DnsResponderArena.MemoryLawful MI → ∀ config s c a s',
      StoreGood MI config s →
      (∀ l r addrs q o k, c ≠ .udp l r addrs q o k) → (∀ k st o b a', c ≠ .tcp k st o b a') →
      Called MI s c a s' → StoreGood MI config s' :=
  fun hlaw _ _ c a _ hg hu ht hc => called_good hlaw hg c a hc hu ht

/-! ## What a row gives the encoder -/

/-- Every row in use is an RR the encoder writes (`Dns.Wire.RRFits`: valid
owner, not OPT, RDATA of its TYPE's form, RDLENGTH below 2^16), and an SRV row
in class IN has the SRV form (RFC 2782). -/
theorem rowOk_rrFits {o : Dns.Bytes} {lim : Nat} {zs : List responder.ZoneRow}
    {r : responder.RecordRow} {x : Dns.RR} (h : RowOk o lim zs r x) (hlim : lim ≤ o.length) :
    Dns.Wire.RRFits x ∧ (x.type.val = 33 → x.rclass.val = Dns.RRClass.inet →
      ∃ fixed n, x.rdata = .fields fixed [n] [] ∧ fixed.length = 6 ∧ n.Valid) := by
  have hrr := h.rr
  unfold rrOf at hrr
  split at hrr
  swap
  · cases hrr
  rename_i nn dd tt hnn hdd
  simp only [Option.some.injEq] at hrr
  subst hrr
  have hd := h.data
  have hfits := DnsEncFlat.decodeRData_fits o false _ hdd (by omega) (by omega)
  have hlen : (Dns.flatRData dd).length = r.data_len.val := by
    have := congrArg List.length h.flat
    simp only [Dns.slice, List.length_take, List.length_drop] at this
    omega
  refine ⟨⟨h.owner.1, ?_, hfits, by rw [hlen]; exact h.rdlen⟩, ?_⟩
  · show (fin16 r.kind).val ≠ 41; rw [fin16_val]; exact h.kind.2.1
  · intro ht hc
    have ht' : r.kind.val = 33 := ht
    have hc' : r.class.val = 1 := hc
    have hfmt : Dns.rdataFormat r.kind.val r.class.val = .srv := by
      rw [ht', hc']; decide
    rw [hfmt] at hfits
    cases dd <;> simp only [Dns.Wire.RData.Fits] at hfits
    rename_i f ns t
    obtain ⟨hv, ⟨hf6, hk⟩, htl⟩ := hfits
    simp only [Dns.Wire.ExtTail] at htl
    match ns, hk, hv with
    | [n], _, hv => exact ⟨f, n, by rw [htl], hf6, hv n (List.mem_singleton_self _)⟩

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
  by_cases hnc : config.nocookie_udp_bytes_max < 512#u16
  · simp [hnc] at h
  simp only [hnc, ↓reduceIte] at h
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
  obtain ⟨fits, hfitRun, hfits⟩ := DnsResponderNewBound.stage_fits_spec (Slice.len stage)
  rw [hfitRun, bind_ok] at h
  by_cases hfit : fits = true
  swap
  · simp [hfit] at h
  by_cases hstage : Slice.len stage < size
  · simp [hstage] at h
  simp [hstage, hfit] at h
  have hhead : stage.length + 65600 ≤ Usize.max := by
    simpa [Slice.len_val] using hfits.mp hfit
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  simp only [ok.injEq, Option.some.injEq] at h
  subst h
  have hlen : ∀ (s' : responder.Server M Z R B O S X), s'.arenas = arenas →
      (octetsOf MI s').length = octets.length := by
    intro s' hs'
    simp only [octetsOf, wireOf, List.length_map, hs']
    rw [listOf_ok _ _ _ hoct]
  refine ⟨⟨rfl, by scalar_tac, by simp, by simp, by simp, by simp, sections, stage, hsec, hst,
      ?_, ?_, ?_, hhead⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro i j hi; simp [DnsResponderRun.zoneRows] at hi
  · intro i j hi; simp [DnsResponderRun.zoneRows] at hi
  · unfold DnsResponderStoreShare.OwnedV
    intro i j hi; simp [DnsResponderRun.zoneRows] at hi
  · intro z hz; simp [DnsResponderRun.zoneRows] at hz

end DnsResponderStore

#print axioms DnsResponderStore.new_good
#print axioms DnsResponderStore.block_good
#print axioms DnsResponderStore.add_record_good
#print axioms DnsResponderStore.add_zone_good
#print axioms DnsResponderStore.called_good
#print axioms DnsResponderStore.store_good
#print axioms DnsResponderStore.StoreGood.frame
#print axioms DnsResponderStore.rowOk_rrFits
