import DnsEngine.Effect.Responder.Store.DataClass
import DnsEngine.Lemmas.Responder.Lift
import DnsEncFlat
import DnsEngine.Lemmas.Responder.Encodable
import DnsEngine.Lemmas.Responder.Store.ZoneShare
import DnsEngine.Effect.Zones.ValidName
import DnsEngine.Effect.Zones.NameEnd
import DnsEngine.Lemmas.Responder.Store.SpecFields

/-! # The responder's store invariant

`DnsResponderLift.AnswerContracts` asks for an invariant `Good` that
`build_in` establishes and `add_zone`, `add_record` and `block` keep.
`StoreGood` is that invariant, read through `DnsResponderRun.dataOf`:

* `Sizes`: the configuration the server was made with, the arena sizes
  `build_in` checked (sections, stage), and every count within its arena.
* `RowOk`: every record row in use reads, in the octets in use, as a valid
  owner name in line and an RDATA the spec decodes (`rrOf`), written as the
  encoder writes it (`Dns.flatRData`); its zone is a zone in use, its CLASS
  that zone's, its TTL below 2^31 (RFC 2181 8) and its TYPE one a zone holds
  (RFC 6895 3.1, RFC 1035 3.2.3).
* `Apart`: the data of two rows is in separate octets, unless they are one row in two zones.
* `Marked`: the mark `cut` of an NS row says whether its owner is a cut of the row's zone.
* `ZoneRowOk`: every zone row in use has a valid origin in line, a CLASS
  of data, and its SOA row (RFC 1035 4.2.1).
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
  own has a cut at or above that origin (`zone_place_ok`, `mirror_cut`).
* `owned`: such an outer zone holds nothing at or below the inner origin but
  NS and DS RRs at it (`DnsResponderStoreShare.OwnedV`, the store's policy
  the two fields above are kept by).

`built_good`, `add_zone_out`, `add_record_good` and `block_good` prove that
`build_in` establishes it and every store call keeps it (`store_good` is
`AnswerContracts.store`), with `encodableSound` for `Server::encodable`. `add_zone` runs `add_record`
on a zone that has its SOA RR but not yet its apex NS RRs; `StoreGoodW` is the
invariant short of that zone's apex NS RRs, and the proofs of the calls are
made for it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun
open DnsEffect.Responder.Store (DataClass)

namespace DnsResponderStore


/-- The octets `o` hold at `at_` the valid name `n` uncompressed, in `len`
octets, all before `lim`. -/
def NameAt (o : Dns.Bytes) (lim at_ len : Nat) (n : Dns.Name) : Prop :=
  Dns.Name.Valid n ∧ len = n.flat.length ∧ at_ + len ≤ lim ∧ Dns.slice o at_ len = n.flat

/-- `NameAt` from its facts, by name. -/
theorem NameAt.intro {o : Dns.Bytes} {lim at_ len : Nat} {n : Dns.Name} (valid : Dns.Name.Valid n)
    (len_eq : len = n.flat.length) (room : at_ + len ≤ lim) (flat : Dns.slice o at_ len = n.flat) :
    NameAt o lim at_ len n :=
  ⟨valid, len_eq, room, flat⟩

/-- A TYPE a zone may hold: not reserved (0), not a Meta-TYPE (OPT 41, TKEY
249, TSIG 250; RFC 6895 3.1), not a QTYPE (251 to 255; RFC 1035 3.2.3). -/
structure ZoneType (k : Nat) : Prop where
  ne_zero : k ≠ 0
  ne_opt : k ≠ 41
  ne_tkey : k ≠ 249
  ne_tsig : k ≠ 250
  not_qtype : k < 251 ∨ 255 < k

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

/-- Two record rows are one row, in one zone or in two, or the octets of their data are apart. A row that two zones share is written once
(`cut_partner`, `mirror_cut`), and every other row has octets of its own. -/
def Apart (a b : responder.RecordRow) : Prop :=
  a = { b with zone := a.zone, cut := a.cut } ∨ a.data.val + a.data_len.val ≤ b.data.val ∨ b.data.val + b.data_len.val ≤ a.data.val

theorem Apart.symm {a b : responder.RecordRow} (apart : Apart a b) : Apart b a := by
  rcases apart with same | before | after
  · exact .inl (by rw [same])
  · exact .inr (.inr before)
  · exact .inr (.inl after)

/-- A row stays apart from the others when it is given to another zone, or marked. -/
theorem Apart.moved {a b : responder.RecordRow} (apart : Apart a b) (z : Usize) (cut : Bool) : Apart a { b with zone := z, cut } := apart

/-- One more row that is apart from the rows in use keeps them all apart. -/
theorem apart_snoc {rows : List responder.RecordRow} {row : responder.RecordRow} (apart : ∀ a ∈ rows, ∀ b ∈ rows, Apart a b)
    (new : ∀ a ∈ rows, Apart a row) : ∀ a ∈ rows ++ [row], ∀ b ∈ rows ++ [row], Apart a b := by
  simp only [List.mem_append, List.mem_singleton]
  rintro a (old | rfl) b (old' | rfl)
  · exact apart a old b old'
  · exact new a old
  · exact (new b old').symm
  · exact .inl rfl

/-- Zone row `row`, at index `z` of the zone rows, with record rows `rs`. -/
structure ZoneSoaAt (rs : List responder.RecordRow) (z : Nat) (row : responder.ZoneRow)
    (r : responder.RecordRow) : Prop where
  row_eq : rs[row.soa.val]? = some r
  zone_eq : r.zone.val = z
  kind_soa : r.kind.val = Dns.RRType.soa
  owner_eq : r.owner = row.origin
  owner_len_eq : r.owner_len = row.origin_len

structure ZoneRowOk (o : Dns.Bytes) (lim : Nat) (rs : List responder.RecordRow) (z : Nat)
    (row : responder.ZoneRow) : Prop where
  origin : ∃ n, NameAt o lim row.origin.val row.origin_len.val n
  cls : DataClass row.class.val
  soa : ∃ r, ZoneSoaAt rs z row r

/-- RFC 6672 2.4: "Resource records MUST NOT exist at any subdomain of the
owner of a DNAME RR"; an owner has one DNAME RR. -/
def DnameRules (rs : List Dns.RR) : Prop :=
  ∀ d ∈ rs, d.type.val = 39 →
    (∀ r ∈ rs, Dns.Name.AtOrBelow r.name d.name → Dns.Name.Equiv r.name d.name) ∧
    ∀ d' ∈ rs, d'.type.val = 39 → Dns.Name.Equiv d'.name d.name → d' = d

/-- The rules of one zone's configured data. -/
structure ZoneRules (z : Dns.Zone) (cls : Fin (2 ^ 16)) (rs : List Dns.RR) : Prop where
  zone_structure : Dns.ZoneStructure z cls rs
  cname_exclusive : Dns.CnameExclusive rs
  dname_rules : DnameRules rs
  ttls_uniform : Dns.ZoneTtlsUniform rs
  in_zone : ∀ r ∈ rs, r.rclass = cls ∧ Dns.Name.AtOrBelow r.name z.origin

/-- RFC 2181 5.2 over every RR held: one TTL per RRSet. -/
def HeldTtls (held : List Dns.RR) : Prop :=
  ∀ a ∈ held, ∀ b ∈ held, Dns.SameRRSet a b → a.ttlRaw = b.ttlRaw

/-- RFC 1035 4.2.1, RFC 2181 6.1: the zone has NS RRs at its origin (the
second conjunct of `Dns.ZoneStructure`). -/
def ApexNs (z : Dns.Zone) (cls : Fin (2 ^ 16)) (rs : List Dns.RR) : Prop :=
  ∃ r ∈ rs, Dns.Name.Equiv r.name z.origin ∧ r.rclass = cls ∧ r.type.val = Dns.RRType.ns

theorem apexNs_iff {z : Dns.Zone} {cls : Fin (2 ^ 16)} {rs : List Dns.RR} :
    ApexNs z cls rs ↔ ∃ r, NsAt cls rs z.origin r := by
  simp only [ApexNs, nsAt_iff]

/-- `Dns.ZoneStructure` but its apex NS RRs: a zone `add_zone` is still
adding, before its NS record. -/
structure StructureSans (z : Dns.Zone) (cls : Fin (2 ^ 16)) (configured : List Dns.RR) : Prop where
  origin_valid : Dns.Name.Valid z.origin
  soa : ∃ s, SoaRR z cls configured s
  cuts_ok : ∀ c ∈ z.cuts, CutOk z cls configured c
  cuts_disjoint : z.cuts.Pairwise (fun a b => ¬ Dns.Name.AtOrBelow a b ∧ ¬ Dns.Name.AtOrBelow b a)
  ns_under_cut : ∀ r ∈ configured, r.rclass = cls → r.type.val = Dns.RRType.ns →
    Dns.Name.AtOrBelow r.name z.origin → ¬ Dns.Name.Equiv r.name z.origin →
    ∃ c ∈ z.cuts, Dns.Name.AtOrBelow r.name c
  nxt_unique : Dns.ZoneNxtUnique configured
  ds_at_cut : ∀ r ∈ configured, r.rclass = cls → r.type.val = 43 → ∃ c ∈ z.cuts, Dns.Name.Equiv r.name c

theorem zoneStructure_iff (z : Dns.Zone) (cls : Fin (2 ^ 16)) (rs : List Dns.RR) :
    Dns.ZoneStructure z cls rs ↔ ApexNs z cls rs ∧ StructureSans z cls rs := by
  rw [zoneStructure_fields]
  constructor
  · intro h
    exact ⟨apexNs_iff.mpr h.apex_ns, {
      origin_valid := h.origin_valid, soa := h.soa, cuts_ok := h.cuts_ok,
      cuts_disjoint := h.cuts_disjoint, ns_under_cut := h.ns_under_cut, nxt_unique := h.nxt_unique,
      ds_at_cut := h.ds_at_cut }⟩
  · intro ⟨b, s⟩
    exact {
      origin_valid := s.origin_valid, apex_ns := apexNs_iff.mp b, soa := s.soa, cuts_ok := s.cuts_ok,
      cuts_disjoint := s.cuts_disjoint, ns_under_cut := s.ns_under_cut, nxt_unique := s.nxt_unique,
      ds_at_cut := s.ds_at_cut }

theorem ZoneRules.cuts_ok {z : Dns.Zone} {cls : Fin (2 ^ 16)} {rs : List Dns.RR}
    (h : ZoneRules z cls rs) : ∀ c ∈ z.cuts, CutOk z cls rs c :=
  ((zoneStructure_iff z cls rs).mp h.zone_structure).2.cuts_ok

/-- `ZoneRules` but the apex NS RRs. -/
structure RulesSans (z : Dns.Zone) (cls : Fin (2 ^ 16)) (rs : List Dns.RR) : Prop where
  structure_sans : StructureSans z cls rs
  cname_exclusive : Dns.CnameExclusive rs
  dname_rules : DnameRules rs
  ttls_uniform : Dns.ZoneTtlsUniform rs
  in_zone : ∀ r ∈ rs, r.rclass = cls ∧ Dns.Name.AtOrBelow r.name z.origin

theorem zoneRules_iff (z : Dns.Zone) (cls : Fin (2 ^ 16)) (rs : List Dns.RR) :
    ZoneRules z cls rs ↔ ApexNs z cls rs ∧ RulesSans z cls rs := by
  constructor
  · intro h
    obtain ⟨a, s⟩ := (zoneStructure_iff z cls rs).mp h.zone_structure
    exact ⟨a, {
      structure_sans := s, cname_exclusive := h.cname_exclusive, dname_rules := h.dname_rules,
      ttls_uniform := h.ttls_uniform, in_zone := h.in_zone }⟩
  · intro ⟨a, r⟩
    exact {
      zone_structure := (zoneStructure_iff z cls rs).mpr ⟨a, r.structure_sans⟩,
      cname_exclusive := r.cname_exclusive, dname_rules := r.dname_rules,
      ttls_uniform := r.ttls_uniform, in_zone := r.in_zone }

section Inv

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The configuration, the arena sizes `build_in` checked, and every count
within its arena. -/
structure ArenasReadyAt (s : responder.Server M Z R B O S X)
    (sec : Slice fictionet_proto_dns.dns_message.Record) (st : Slice U8) : Prop where
  sections_ref : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok sec
  stage_ref : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st
  sections_ge : 2 ≤ sec.length
  sections_le : sec.length ≤ 65536
  stage_room : (octetsOf MI s).length * 2 + (sec.length - 1) * 2 * 255 + 271 ≤ st.length
  stage_max : st.length + 65600 ≤ Usize.max

/-- `ArenasReadyAt` reads only the sections, the stage and the octets: a
server with those kept is ready the same way. -/
theorem ArenasReadyAt.frame {s s' : responder.Server M Z R B O S X}
    {sec : Slice fictionet_proto_dns.dns_message.Record} {st : Slice U8} (har : ArenasReadyAt MI s sec st)
    (hsec : s'.arenas.sections = s.arenas.sections) (hst : s'.arenas.stage = s.arenas.stage)
    (hoc : octetsOf MI s' = octetsOf MI s) : ArenasReadyAt MI s' sec st := by
  refine { har with sections_ref := ?_, stage_ref := ?_, stage_room := ?_ }
  · rw [hsec]; exact har.sections_ref
  · rw [hst]; exact har.stage_ref
  · rw [hoc]; exact har.stage_room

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
  arenas : ∃ sec st, ArenasReadyAt MI s sec st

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

/-- The mark of `row`, read in the octets `o`, is right if its zone has these cuts: an NS row is marked exactly when its owner is one of
them. Rows of a zone and an owner in `but` are left out. -/
def RowMarked (o : Dns.Bytes) (cuts : Nat → List Dns.Name) (but : Nat → Dns.Name → Prop) (row : responder.RecordRow) : Prop :=
  row.kind = responder.store.NS → ∀ x, rrOf o row = some x → ¬ but row.zone.val x.name →
    (row.cut = true ↔ ∃ c ∈ cuts row.zone.val, Dns.Name.Equiv x.name c)

/-- The marks of the record rows are right, but for the zones and owners in `but`. -/
def Marked (s : responder.Server M Z R B O S X) (but : Nat → Dns.Name → Prop) : Prop :=
  ∀ row ∈ recordRows MI s, RowMarked (octetsOf MI s) (cutsAt MI s) but row

/-- The marks are right in every zone but `w`, which `add_zone` is still adding. -/
def MarkedW (w : Option Nat) (s : responder.Server M Z R B O S X) : Prop := Marked MI s fun k _ => w = some k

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
  rrsets : ∀ i j (_hi : i < (zoneRows MI s).length) (_hj : j < (zoneRows MI s).length), i ≠ j →
    ∀ a ∈ zoneRRs MI s i, ∀ b ∈ zoneRRs MI s j, Dns.SameRRSet a b →
      a.type.val = Dns.RRType.ns ∧ ∃ c ∈ zoneRRs MI s i, Dns.SameRR c b
  nested : ∀ i j (hi : i < (zoneRows MI s).length) (hj : j < (zoneRows MI s).length), i ≠ j →
    (zoneRows MI s)[i].class = (zoneRows MI s)[j].class →
    Dns.Name.AtOrBelow (zoneOf MI s j (zoneRows MI s)[j]).1.origin (zoneOf MI s i (zoneRows MI s)[i]).1.origin →
    ∃ c ∈ (zoneOf MI s i (zoneRows MI s)[i]).1.cuts, Dns.Name.AtOrBelow (zoneOf MI s j (zoneRows MI s)[j]).1.origin c
  owned : DnsResponderStoreShare.OwnedV (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s)
  apart : ∀ a ∈ recordRows MI s, ∀ b ∈ recordRows MI s, Apart a b
  /-- No zone holds two copies of one RR (RFC 2181 5: an RRSet holds no
  duplicate RRs; `add_record` adds an RR the zone holds once). -/
  nodup : ∀ z, z < (zoneRows MI s).length → (zoneRRs MI s z).Pairwise (fun a b => ¬ Dns.SameRR a b)
  marked : MarkedW MI none s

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
  apart : ∀ a ∈ recordRows MI s, ∀ b ∈ recordRows MI s, Apart a b
  apex : ∀ p (hp : p < (zoneRows MI s).length), w ≠ some p →
    ApexNs (zoneOf MI s p (zoneRows MI s)[p]).1 (zoneOf MI s p (zoneRows MI s)[p]).2.1
      (zoneOf MI s p (zoneRows MI s)[p]).2.2

theorem zoneOf_mem (s : responder.Server M Z R B O S X) (p : Nat) (hp : p < (zoneRows MI s).length) :
    zoneOf MI s p (zoneRows MI s)[p] ∈ (dataOf MI s).zones := by
  simp only [dataOf, List.mem_map]
  exact ⟨(_, p), List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hp]), rfl⟩

theorem StoreGood.toW {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) (w : Option Nat) : StoreGoodW MI w config s :=
  {
    sizes := hg.sizes,
    rows := hg.rows,
    zoneRowsOk := hg.zoneRowsOk,
    zones := (fun zd hzd => ((zoneRules_iff _ _ _).mp (hg.zones zd hzd)).2),
    ttls := hg.ttls,
    origins := hg.origins,
    apart := hg.apart,
    blocked := hg.blocked,
    apex := (fun p hp _ => ((zoneRules_iff _ _ _).mp (hg.zones _ (zoneOf_mem MI s p hp))).1) }

theorem StoreGood.ofW {config : responder.Config} {s : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s)
    (hw : ∀ p (hp : p < (zoneRows MI s).length), w = some p →
      ApexNs (zoneOf MI s p (zoneRows MI s)[p]).1 (zoneOf MI s p (zoneRows MI s)[p]).2.1
        (zoneOf MI s p (zoneRows MI s)[p]).2.2)
    (hr : ∀ i j (_hi : i < (zoneRows MI s).length) (_hj : j < (zoneRows MI s).length), i ≠ j →
      ∀ a ∈ zoneRRs MI s i, ∀ b ∈ zoneRRs MI s j, Dns.SameRRSet a b →
        a.type.val = Dns.RRType.ns ∧ ∃ c ∈ zoneRRs MI s i, Dns.SameRR c b)
    (hn : ∀ i j (hi : i < (zoneRows MI s).length) (hj : j < (zoneRows MI s).length), i ≠ j →
      (zoneRows MI s)[i].class = (zoneRows MI s)[j].class →
      Dns.Name.AtOrBelow (zoneOf MI s j (zoneRows MI s)[j]).1.origin (zoneOf MI s i (zoneRows MI s)[i]).1.origin →
      ∃ c ∈ (zoneOf MI s i (zoneRows MI s)[i]).1.cuts, Dns.Name.AtOrBelow (zoneOf MI s j (zoneRows MI s)[j]).1.origin c)
    (ho : DnsResponderStoreShare.OwnedV (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zoneRRs MI s))
    (hnd : ∀ z, z < (zoneRows MI s).length → (zoneRRs MI s z).Pairwise (fun a b => ¬ Dns.SameRR a b))
    (hm : MarkedW MI none s) : StoreGood MI config s := by
  refine {
    sizes := hg.sizes,
    rows := hg.rows,
    zoneRowsOk := hg.zoneRowsOk,
    zones := (fun zd hzd => ?_),
    ttls := hg.ttls,
    origins := hg.origins,
    apart := hg.apart,
    blocked := hg.blocked,
    rrsets := hr,
    nested := hn,
    owned := ho,
    nodup := hnd,
    marked := hm }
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
  obtain ⟨sec, st, har⟩ := hg.sizes.arenas
  obtain ⟨st', hst', hstl⟩ := hst st har.stage_ref
  obtain ⟨sec', hsec', hsecl⟩ := hsec sec har.sections_ref
  exact {
    sizes := {
      sameConfig := hg.sizes.sameConfig,
      payload := hg.sizes.payload,
      zones := hg.sizes.zones, records := hg.sizes.records,
      blocked := hg.sizes.blocked, octets := hg.sizes.octets,
      arenas := ⟨sec', st', {
        sections_ref := hsec', stage_ref := hst',
        sections_ge := by have := har.sections_ge; omega,
        sections_le := by have := har.sections_le; omega,
        stage_room := by rw [hsecl, hstl]; exact har.stage_room,
        stage_max := by rw [hstl]; exact har.stage_max }⟩ },
    rows := hg.rows, zoneRowsOk := hg.zoneRowsOk, zones := hg.zones,
    ttls := hg.ttls, origins := hg.origins, blocked := hg.blocked, apart := hg.apart, apex := hg.apex }

theorem StoreGood.frame {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : StoreGood MI config s) (t : S) (t2 : X) (sc : fictionet_proto_dns.dns_message.Scratch)
    (hst : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t = ok st' ∧ st'.length = st.length)
    (hsec : ∀ rs, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rs →
      ∃ rs', MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref t2 = ok rs' ∧
        rs'.length = rs.length) :
    StoreGood MI config { s with arenas := { s.arenas with stage := t, sections := t2 }, scratch := sc } :=
  StoreGood.ofW MI (StoreGoodW.frame MI (hg.toW MI none) t t2 sc hst hsec) (fun _ _ h => by cases h)
    hg.rrsets hg.nested hg.owned hg.nodup hg.marked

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

/-- The data of a row is as long as the row says. -/
theorem rowOk_dataLength {o : Dns.Bytes} {lim : Nat} {zs : List responder.ZoneRow} {r : responder.RecordRow} {x : Dns.RR}
    (h : RowOk o lim zs r x) (hle : lim ≤ o.length) : r.data_len.val = (Dns.flatRData x.rdata).length := by
  have := congrArg List.length h.flat
  have hd := h.data
  simp only [Dns.slice, List.length_take, List.length_drop] at this
  omega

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
  have hlen : r.data_len.val = (Dns.flatRData x.rdata).length := rowOk_dataLength h hlo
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
    refine {
      rr := ?_,
      owner := hown',
      data := (by omega),
      flat := hfl',
      zone := h.zone,
      ttl := h.ttl,
      kind := h.kind,
      rdlen := h.rdlen }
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

/-- The name `n` in line in `x` at `here`: its labels valid, at most 255
octets from `a`. -/
structure NameFrom (x : Slice U8) (a here : Usize) (n : Dns.Name) : Prop where
  labels : ∀ l ∈ n, Dns.Label.Valid l
  at_ : Dns.Wire.At (wireOf x.val) here.val n.flat
  room : here.val - a.val + n.flat.length ≤ 255

/-- The walk of `valid_name` from `here` that answers yes: the labels that
follow, each 1 to 63 octets, end in the root, at most 255 octets from `a`. -/
theorem validName_true {x : Slice U8} {a here : Usize} {b : Bool}
    (hw : DnsEffect.Zones.ValidName x a here b) (hb : b = true) (ha : a.val ≤ here.val) :
    ∃ n : Dns.Name, NameFrom x a here n := by
  match hw with
  | .past .. => cases hb
  | .long .. => cases hb
  | .root (zero := zero) .. =>
    obtain ⟨hl, h0⟩ := List.getElem?_eq_some_iff.mp zero
    have hlt : here.val - a.val < 255 := of_decide_eq_true hb
    refine ⟨[], { labels := by simp, at_ := ⟨(wireOf x.val).drop (here.val + 1), ?_⟩, room := ?_ }⟩
    · rw [wire_drop_cons x.val here.val hl, h0]; simp [Dns.Name.flat]
    · simp [Dns.Name.flat]; omega
  | .label (next := next) (tag := tag) (read := read) (nonzero := nonzero) (short := short) (skip := skip)
      (rest := rest) =>
    obtain ⟨hl, htg⟩ := List.getElem?_eq_some_iff.mp read
    have htag : 1 ≤ tag.val ∧ tag.val ≤ 63 := by
      refine ⟨?_, short⟩
      have : tag.val ≠ 0 := fun hz => nonzero (by scalar_tac)
      omega
    obtain ⟨n, hn⟩ := validName_true rest hb (by omega)
    have hlabels := hn.labels; have hlen := hn.room
    obtain ⟨post, hpost⟩ := hn.at_
    have hne : (n.flat).length ≥ 1 := by simp [Dns.Name.flat]
    have hroom : next.val + n.flat.length ≤ x.length := by
      have := congrArg List.length hpost
      simp only [List.length_drop, List.length_append, wireOf, List.length_map] at this
      simp only [Slice.length]; omega
    refine ⟨((wireOf x.val).drop (here.val + 1)).take tag.val :: n,
      { labels := ?_, at_ := ⟨post, ?_⟩, room := ?_ }⟩
    · intro l hl'
      simp only [List.mem_cons] at hl'
      rcases hl' with rfl | hl'
      · constructor <;> simp [wireOf] <;> simp only [Slice.length] at hroom <;> omega
      · exact hlabels l hl'
    · have hlab : (((wireOf x.val).drop (here.val + 1)).take tag.val).length = tag.val := by
        simp [wireOf]; simp only [Slice.length] at hroom; omega
      rw [flat_cons, hlab, wire_drop_cons x.val here.val hl, htg]
      have : UInt8.ofBitVec tag.bv = tag.val.toUInt8 := by
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        simp
      rw [this, List.cons_append, List.append_assoc, ← hpost]
      congr 1
      have hd : (wireOf x.val).drop next.val =
          ((wireOf x.val).drop (here.val + 1)).drop tag.val := by
        rw [List.drop_drop]; congr 1; omega
      rw [hd]
      exact (List.take_append_drop _ _).symm
    · rw [flat_cons]
      simp only [List.length_cons, List.length_append, List.length_take, List.length_drop,
        wireOf, List.length_map]
      simp only [Slice.length] at hroom
      omega

/-- The walk of `name_end` over a name in line: it ends at the octet after
its root. -/
theorem nameEnd_flat (x : Slice U8) (n : Dns.Name) :
    ∀ (here : Usize), (∀ l ∈ n, Dns.Label.Valid l) →
      Dns.Wire.At (wireOf x.val) here.val n.flat → here.val + n.flat.length ≤ Usize.max →
      ∃ e, DnsEffect.Zones.NameEnd x here e ∧ e.val = here.val + n.flat.length := by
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
    obtain ⟨z, -, hzv⟩ := Library.ok_of_spec (UScalar.add_spec (x := here) (y := 1#usize)
      (by simp [Dns.Name.flat] at hmax; scalar_tac))
    exact ⟨z, .root (by rw [List.getElem?_eq_getElem hl, hz]) (by scalar_tac),
      by simp [Dns.Name.flat] at hzv ⊢; scalar_tac⟩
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
    obtain ⟨t1, -, ht1⟩ := Library.ok_of_spec (UScalar.add_spec (x := here) (y := 1#usize)
      (by scalar_tac))
    obtain ⟨h1, -, hh1v⟩ := Library.ok_of_spec (UScalar.add_spec (x := t1)
      (y := UScalar.cast .Usize (x.val[here.val]'hl)) (by scalar_tac))
    have hh1' : h1.val = here.val + 1 + l.length := by scalar_tac
    have hat : Dns.Wire.At (wireOf x.val) h1.val (Dns.Name.flat ls) := by
      refine ⟨post, ?_⟩
      rw [hh1', ← List.drop_drop, hrest, List.append_assoc,
        List.drop_append_of_le_length (by simp)]
      simp
    obtain ⟨e, he, hev⟩ := ih h1 (fun l' hl' => hv l' (List.mem_cons_of_mem _ hl')) hat (by omega)
    refine ⟨e, .label (List.getElem?_eq_getElem hl) hnz (by omega) he, ?_⟩
    rw [flat_cons]; simp only [List.length_cons, List.length_append]; omega

/-- `name_end` of a name in line: the octet after its root. -/
theorem name_end_flat (x : Slice U8) (n : Dns.Name) (here : Usize)
    (hv : ∀ l ∈ n, Dns.Label.Valid l) (hat : Dns.Wire.At (wireOf x.val) here.val n.flat)
    (hm : here.val + n.flat.length ≤ Usize.max) :
    ∃ e, zones.name_end x here = ok e ∧ e.val = here.val + n.flat.length := by
  obtain ⟨e, he, hev⟩ := nameEnd_flat x n here hv hat hm
  exact ⟨e, (DnsEffect.Zones.name_end_effect x here e).mpr he, hev⟩

theorem fin16_val (k : U16) : (fin16 k).val = k.val := rfl

/-! ## What a row gives the encoder -/

/-- RDATA of the SRV form: six fixed octets and one valid name. -/
@[mk_iff srvShape_iff]
structure SrvShape (rd : Dns.RData) (fixed : Dns.Bytes) (n : Dns.Name) : Prop where
  rdata_eq : rd = .fields fixed [n] []
  fixed_len : fixed.length = 6
  name_valid : n.Valid

/-- The data of an SRV record in the class IN has one target (RFC 2782). -/
theorem srv_target {rd : Dns.RData} (fits : Dns.Wire.RData.Fits (Dns.rdataFormat 33 Dns.RRClass.inet) rd) :
    ∃ fixed n, rd = .fields fixed [n] [] ∧ fixed.length = 6 ∧ n.Valid := by
  rw [show Dns.rdataFormat 33 Dns.RRClass.inet = .srv by decide] at fits
  cases rd <;> simp only [Dns.Wire.RData.Fits] at fits
  rename_i f ns t
  obtain ⟨hv, ⟨hf6, hk⟩, htl⟩ := fits
  simp only [Dns.Wire.ExtTail] at htl
  match ns, hk, hv with
  | [n], _, hv =>
    exact ⟨f, n, (srvShape_iff _ f n).mp
      { rdata_eq := by rw [htl], fixed_len := hf6, name_valid := hv n (List.mem_singleton_self _) }⟩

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
  have hlen : (Dns.flatRData dd).length = r.data_len.val := (rowOk_dataLength h hlim).symm
  refine ⟨rrFits_iff.mpr
    { name_valid := h.owner.1, not_opt := ?_, fits := hfits, rdlen := by rw [hlen]; exact h.rdlen }, ?_⟩
  · show (fin16 r.kind).val ≠ 41; rw [fin16_val]; exact h.kind.ne_opt
  · intro ht hc
    have ht' : r.kind.val = 33 := ht
    have hc' : r.class.val = 1 := hc
    rw [ht', hc'] at hfits
    exact srv_target hfits

end DnsResponderStore

