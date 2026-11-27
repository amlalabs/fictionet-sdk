import DnsResponderLift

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

end Inv

/-! ## The constructor -/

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
