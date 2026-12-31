import DnsEngine.Lemmas.Responder.Store.Good
import DnsEngine.Lemmas.Responder.Undecoded
import DnsEngine.Lemmas.Responder.Writes.Answer
import DnsEngine.Top.Loaded.Address
import DnsEngine.Top.Loaded.InZone

/-! # The tables hold what the program loaded

`Tables` is the server that runs, after any calls: its zones are the ones that were loaded, and together they hold the RRs that were given and
no others. The builder and each call keep it (`tables`). The store's own rules then say which zone has which RR (`Tables.serves`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore
open DnsEffect.Responder.Store (soaOctets dataOctets)
open DnsResponderLookupSets (sameRRSet_trans)

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {udp : Nat} {loads : Loads} {s s' : responder.Server M Z R B O S X}
  {zone : responder.store.Zone} {handle : Usize} {r : Dns.RR}

/-! ## What one more load gives -/

/-- A zone that was loaded, as an origin and a class. -/
def apexOf (zone : responder.store.Zone) : Apex := (nameOf zone.origin, fin16 zone.class)

theorem gives_zone : ({ loads with zones := loads.zones ++ [(handle, zone)] } : Loads).Gives r ↔ loads.Gives r ∨
    RecordRR (fin16 zone.class) (nameOf zone.origin) 6#u16 zone.soa_ttl_s (wireOf (soaOctets zone.soa)) r ∨
    RecordRR (fin16 zone.class) (nameOf zone.origin) 2#u16 zone.name_server_ttl_s (wireOf (dataOctets (.Ns zone.name_server))) r := by
  constructor
  · rintro (⟨mem, is⟩ | ⟨mem, is⟩ | ⟨mem, is⟩)
    · rcases List.mem_append.mp mem with old | new
      · exact .inl (.soa old is)
      · cases List.mem_singleton.mp new; exact .inr (.inl is)
    · rcases List.mem_append.mp mem with old | new
      · exact .inl (.nameServer old is)
      · cases List.mem_singleton.mp new; exact .inr (.inr is)
    · exact .inl (.record mem is)
  · have new : (handle, zone) ∈ loads.zones ++ [(handle, zone)] := by simp
    rintro ((⟨mem, is⟩ | ⟨mem, is⟩ | ⟨mem, is⟩) | is | is)
    · exact .soa (List.mem_append_left _ mem) is
    · exact .nameServer (List.mem_append_left _ mem) is
    · exact .record mem is
    · exact .soa new is
    · exact .nameServer new is

theorem gives_record {record : records.Record} : ({ loads with records := loads.records ++ [(zone, record)] } : Loads).Gives r ↔ loads.Gives r ∨
    RecordRR (fin16 zone.class) (nameOf record.owner) (typeOf record.data) record.ttl_s (wireOf (dataOctets record.data)) r := by
  constructor
  · rintro (⟨mem, is⟩ | ⟨mem, is⟩ | ⟨mem, is⟩)
    · exact .inl (.soa mem is)
    · exact .inl (.nameServer mem is)
    · rcases List.mem_append.mp mem with old | new
      · exact .inl (.record old is)
      · cases List.mem_singleton.mp new; exact .inr is
  · rintro ((⟨mem, is⟩ | ⟨mem, is⟩ | ⟨mem, is⟩) | is)
    · exact .soa mem is
    · exact .nameServer mem is
    · exact .record (List.mem_append_left _ mem) is
    · exact .record (by simp) is

theorem gives_blocked {blocked : List names.Name} : ({ loads with blocked } : Loads).Gives r ↔ loads.Gives r := by
  constructor <;> rintro (⟨mem, is⟩ | ⟨mem, is⟩ | ⟨mem, is⟩)
  all_goals first | exact .soa mem is | exact .nameServer mem is | exact .record mem is

theorem kind_typeOf (data : records.Data) : data.kind = ok (typeOf data) := by
  cases data <;> simp [records.Data.kind, typeOf, records.RecordType.A, records.RecordType.AAAA, records.RecordType.NS, records.RecordType.CNAME,
    records.RecordType.PTR, records.RecordType.MX, records.RecordType.SRV, records.RecordType.TXT]

/-! ## The tables -/

variable (MI) in
structure Tables (udp : Nat) (loads : Loads) (s : responder.Server M Z R B O S X) : Prop where
  good : ∃ config, StoreGood MI config s ∧ min config.udp_payload.val config.udp_reply_bytes.val = udp
  zones : (dataOf MI s).zones.map (fun z => (z.1.origin, z.2.1)) = loads.zones.map fun z => apexOf z.2
  /-- The handle of a zone is its place. -/
  handles : ∀ {i : Nat} {handle : Usize} {zone : responder.store.Zone}, loads.zones[i]? = some (handle, zone) → handle.val = i
  given : ∀ r ∈ (dataOf MI s).held, loads.Gives r
  /-- Each record is one that has an RR. -/
  read : ∀ record ∈ loads.records, ∃ r, RecordRR (fin16 record.1.class) (nameOf record.2.owner) (typeOf record.2.data) record.2.ttl_s
    (wireOf (dataOctets record.2.data)) r
  kept : ∀ r, loads.Gives r → ∃ y ∈ (dataOf MI s).held, Dns.SameRR y r ∧ y.ttlRaw = r.ttlRaw
  blocked : blockedNames MI s = loads.blocked.map nameOf

theorem data_apexes : (dataOf MI s).zones.map (fun z => (z.1.origin, z.2.1)) = apexes (zoneRows MI s).length (orgOf MI s) (clOf MI s) :=
  List.ext_getElem (by simp [dataOf, apexes]) fun k inData _ => by
    have inUse : k < (zoneRows MI s).length := by simpa [dataOf] using inData
    simp [dataOf, apexes, orgOf_eq MI s inUse, clOf_eq MI s inUse, zoneOf]

theorem Tables.count (tables : Tables MI udp loads s) : (zoneRows MI s).length = loads.zones.length := by
  simpa [dataOf] using congrArg List.length tables.zones

/-- The zone that was loaded with a handle has the number of the handle. -/
theorem Tables.loaded_at (tables : Tables MI udp loads s) {zone : responder.store.Zone} (isZone : (handle, zone) ∈ loads.zones) :
    handle.val < (zoneRows MI s).length ∧ nameOf zone.origin = orgOf MI s handle.val ∧ fin16 zone.class = clOf MI s handle.val := by
  obtain ⟨i, at_⟩ := List.getElem?_of_mem isZone
  obtain ⟨inUse, isAt⟩ := List.getElem?_eq_some_iff.mp at_
  rw [tables.handles at_, tables.count]
  have apex := List.getElem_of_eq (data_apexes.symm.trans tables.zones) (i := i) (by simpa [apexes, tables.count] using inUse)
  simp only [apexes, List.getElem_map, List.getElem_range, isAt, apexOf, Prod.mk.injEq] at apex
  exact ⟨inUse, apex.1.symm, apex.2.symm⟩

/-- A call that keeps the data keeps the tables. -/
theorem Tables.same (tables : Tables MI udp loads s) (good : ∀ {config}, StoreGood MI config s → StoreGood MI config s')
    (data : dataOf MI s' = dataOf MI s) : Tables MI udp loads s' where
  good := tables.good.imp fun _ => .imp_left good
  zones := data ▸ tables.zones
  handles := tables.handles
  given := data ▸ tables.given
  read := tables.read
  kept := data ▸ tables.kept
  blocked := (congrArg Dns.Run.ServedData.blocked data).trans tables.blocked

theorem Tables.of_made {limits : responder.Limits} (made : (engine MI).New limits udp s) : Tables MI udp ⟨[], [], []⟩ s := by
  obtain ⟨_, builder, arenas, run, -, isUdp⟩ := made
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, fields⟩ := DnsEffect.Responder.built MI builder arenas s run
  have empty : dataOf MI s = ⟨[], [], []⟩ := by
    simp [dataOf, zoneRows, recordRows, blockedNames, blockedRows, fields.zones_len, fields.records_len, fields.blocked_len]
  exact { good := ⟨_, built_good MI builder arenas s run, isUdp⟩, zones := by rw [empty]; rfl, handles := nofun,
          given := by rw [empty]; nofun, read := nofun, blocked := congrArg Dns.Run.ServedData.blocked empty
          kept := by rintro r (⟨mem, _⟩ | ⟨mem, _⟩ | ⟨mem, _⟩) <;> cases mem }

theorem Tables.add_zone (hlaw : DnsResponderArena.MemoryLawful MI) (tables : Tables MI udp loads s) (origin : NameOk zone.origin)
    (added : responder.store.Server.add_zone MI s zone = ok (.Ok handle, s')) :
    Tables MI udp { loads with zones := loads.zones ++ [(handle, zone)] } s' := by
  obtain ⟨config, good, isUdp⟩ := tables.good
  obtain ⟨on, named⟩ := origin
  have out := add_zone_out MI hlaw good named added
  obtain ⟨rfl, new⟩ := out.added _ rfl
  obtain ⟨x, y, _, isSoa, tookSoa, isNs, tookNs⟩ := new.held
  rw [← nameOf_eq named, show responder.store.SOA = 6#u16 from UScalar.eq_of_val_eq SOA_val] at isSoa
  rw [← nameOf_eq named, show responder.store.NS = 2#u16 from UScalar.eq_of_val_eq NS_val] at isNs
  exact {
    good := ⟨config, out.good, isUdp⟩
    zones := by
      have before := tables.zones
      rw [data_apexes] at before ⊢
      rw [List.map_append, ← before, new.one, apexes, List.range_succ, List.map_append]
      congr 1
      · exact List.map_congr_left fun k inUse => by rw [(new.old k (List.mem_range.mp inUse)).1, (new.old k (List.mem_range.mp inUse)).2]
      · simp [new.origin, new.rclass, apexOf, nameOf_eq named]
    handles := fun {i handle zone} at_ => by
      rcases Nat.lt_or_ge i loads.zones.length with old | last
      · exact tables.handles (by rwa [List.getElem?_append_left old] at at_)
      · have inside := (List.getElem?_eq_some_iff.mp at_).1
        obtain rfl : i = loads.zones.length := by simp at inside; omega
        obtain ⟨rfl, -⟩ := by simpa using at_
        exact (zoneRows_length MI (good.toW MI none)).symm.trans tables.count
    given := fun r mem => gives_zone.mpr <| by
      rcases tookNs.new r mem with old | rfl
      · rcases tookSoa.new r old with old | rfl
        · exact .inl (tables.given r old)
        · exact .inr (.inl isSoa)
      · exact .inr (.inr isNs)
    read := tables.read
    kept := fun r gives => by
      rcases gives_zone.mp gives with old | is | is
      · exact tookNs.keeps (tookSoa.keeps (tables.kept r old))
      · exact is.unique isSoa ▸ tookNs.keeps tookSoa.copy
      · exact is.unique isNs ▸ tookNs.copy
    blocked := (out.room.names MI (good.toW MI none) out.octets).trans tables.blocked }

theorem Tables.add_record (hlaw : DnsResponderArena.MemoryLawful MI) (tables : Tables MI udp loads s) (isZone : (handle, zone) ∈ loads.zones)
    {record : records.Record} (owner : NameOk record.owner)
    (added : responder.store.Server.add_record MI s handle record = ok (.Ok (), s')) :
    Tables MI udp { loads with records := loads.records ++ [(zone, record)] } s' := by
  obtain ⟨config, good, isUdp⟩ := tables.good
  obtain ⟨_, named⟩ := id owner
  obtain ⟨-, out, -⟩ := add_record_goodW MI hlaw (good.toW MI none) handle record named (kind_typeOf _) _ added
  have grows := out.grows
  have rows : zoneRows MI s' = zoneRows MI s := by simp only [zoneRows, grows.zones, grows.zones_len]
  have same := org_extend MI (good.toW MI none) [] (rows.trans (List.append_nil _).symm) grows.octets
  obtain ⟨x, is, took⟩ := out.took rfl
  rw [← (tables.loaded_at isZone).2.2, ← nameOf_eq named] at is
  exact {
    good := ⟨config, add_record_good MI hlaw good handle record owner _ added, isUdp⟩
    zones := by
      rw [← tables.zones, data_apexes, data_apexes, rows]
      exact List.map_congr_left fun k inUse => by rw [(same k (List.mem_range.mp inUse)).1, (same k (List.mem_range.mp inUse)).2]
    handles := tables.handles
    given := fun r mem => gives_record.mpr <| by
      rcases took.new r mem with old | rfl
      · exact .inl (tables.given r old)
      · exact .inr is
    read := fun other mem => by
      rcases List.mem_append.mp mem with old | new
      · exact tables.read other old
      · exact List.mem_singleton.mp new ▸ ⟨x, is⟩
    kept := fun r gives => by
      rcases gives_record.mp gives with old | new
      · exact took.keeps (tables.kept r old)
      · exact new.unique is ▸ took.copy
    blocked := (grows.room.names MI (good.toW MI none) grows.octets).trans tables.blocked }

/-- `block` keeps the zones and the RRs. -/
theorem Tables.block (hlaw : DnsResponderArena.MemoryLawful MI) (tables : Tables MI udp loads s) {blocked : names.Name} (isName : NameOk blocked)
    {result : core.result.Result Unit responder.Refusal} (call : responder.store.Server.block MI s blocked = ok (result, s'))
    {names : List names.Name} (now : blockedNames MI s' = names.map nameOf) : Tables MI udp { loads with blocked := names } s' := by
  obtain ⟨config, good, isUdp⟩ := tables.good
  have out := block_out MI hlaw (good.toW MI none) isName.choose_spec call
  have data := (SameView.of_frame MI (good.toW MI none) out.zones out.records out.octets).data
  have zones : (dataOf MI s').zones = (dataOf MI s).zones := congrArg (·.zones) data
  have held : (dataOf MI s').held = (dataOf MI s).held := congrArg (·.held) data
  exact {
    good := ⟨config, block_good MI hlaw good _ isName _ call, isUdp⟩
    zones := (congrArg (List.map _) zones).trans tables.zones
    handles := tables.handles
    given := fun r mem => gives_blocked.mpr (tables.given r (held ▸ mem))
    read := tables.read
    kept := fun r gives => held ▸ tables.kept r (gives_blocked.mp gives)
    blocked := now }

theorem Tables.rowsShort (hlaw : DnsResponderArena.MemoryLawful MI) (tables : Tables MI udp loads s) : DnsResponderLookupFrame.RowsShort MI s :=
  have ⟨_, good, _⟩ := tables.good
  DnsResponderLookup.storeGood_rowsShort MI hlaw good

/-- A call that changes the frame alone keeps the tables. -/
theorem Tables.frame (tables : Tables MI udp loads s) (frame : DnsResponderBare.Frame MI s s') : Tables MI udp loads s' :=
  tables.same (frame.good ·) frame.data

/-- What a program loaded into the server that runs is what its tables hold. -/
theorem tables (hlaw : DnsResponderArena.MemoryLawful MI) {limits : responder.Limits} (given : Given (engine MI) limits udp loads s) :
    Tables MI udp loads s := by
  induction given with
  | made made => exact .of_made made
  | zone _ origin call before => exact before.add_zone hlaw origin call
  | record _ isZone owner call before => exact before.add_record hlaw isZone owner call
  | zoneRefused _ origin call before =>
    have ⟨_, good, _⟩ := before.good
    exact before.same (fun good => (add_zone_out MI hlaw good origin.choose_spec call).good)
      ((add_zone_out MI hlaw good origin.choose_spec call).refused _ rfl)
  | @recordRefused _ _ _ handle record _ _ owner call before =>
    have ⟨_, good, _⟩ := before.good
    have ⟨_, out, _⟩ := add_record_goodW MI hlaw (good.toW MI none) handle record owner.choose_spec (kind_typeOf _) _ call
    exact before.same (add_record_good MI hlaw · handle record owner _ call) ((out.kept _ rfl).data MI (good.toW MI none))
  | blocked _ isName call before =>
    have ⟨_, good, _⟩ := before.good
    have ⟨n, named⟩ := id isName
    exact before.block hlaw isName call
      (by simp [((block_out MI hlaw (good.toW MI none) named call).taken rfl).1, before.blocked, nameOf_eq named])
  | blockRefused _ isName call before =>
    have ⟨_, good, _⟩ := before.good
    exact before.block hlaw isName call
      (((block_out MI hlaw (good.toW MI none) isName.choose_spec call).refused _ rfl).1.trans before.blocked)
  | answered _ call before => exact before.frame (DnsResponderWrites.answer_writes hlaw (before.rowsShort hlaw) call).frame
  | truncated _ call before => exact before.frame (DnsResponderWrites.truncated_writes hlaw (before.rowsShort hlaw) call).frame
  | served _ call before => exact before.frame (DnsResponderWrites.serve_frame hlaw (before.rowsShort hlaw) call)

/-! ## The zones -/

/-- Every RR that is held is one of a zone. -/
theorem held_zone {config : responder.Config} (good : StoreGood MI config s) :
    r ∈ (dataOf MI s).held ↔ ∃ k < (zoneRows MI s).length, r ∈ zoneRRs MI s k := by
  constructor
  · intro mem
    obtain ⟨row, mem, reads⟩ := (held_row MI).mp mem
    obtain ⟨j, inUse, rfl⟩ := List.getElem_of_mem mem
    exact ⟨_, (zone_of_row MI (good.toW MI none) inUse).1, (mem_zoneRRs MI s _ r).mpr ⟨j, inUse, rfl, reads⟩⟩
  · rintro ⟨_, -, mem⟩
    exact mem_held MI mem

/-- The data of the server that runs is what the program loaded. -/
theorem Tables.serves (tables : Tables MI udp loads s) : Serves loads (dataOf MI s) := by
  obtain ⟨config, good, -⟩ := tables.good
  have base := base_of MI (good.toW MI none)
  have rules := Cuts.of_good MI good
  have zoneAt {z} (mem : z ∈ (dataOf MI s).zones) : ∃ k, ∃ inUse : k < (zoneRows MI s).length, z = zoneOf MI s k (zoneRows MI s)[k] := by
    simp only [dataOf, List.mem_map] at mem
    obtain ⟨⟨_, k⟩, mem, rfl⟩ := mem
    obtain ⟨inUse, isRow⟩ := List.mem_zipIdx' mem
    exact ⟨k, inUse, congrArg (zoneOf MI s k) isRow⟩
  have apex {k : Nat} (inUse : k < (zoneRows MI s).length) :
      ((zoneOf MI s k (zoneRows MI s)[k]).1.origin, (zoneOf MI s k (zoneRows MI s)[k]).2.1) = (orgOf MI s k, clOf MI s k) := by
    rw [orgOf_eq MI s inUse, clOf_eq MI s inUse]; rfl
  refine { apexes := tables.zones, cuts := ?_, given := ?_, all := ?_, once := ?_, held := fun r => ?_, blocked := tables.blocked }
  · intro z mem
    obtain ⟨k, _, rfl⟩ := zoneAt mem
    rfl
  · intro z mem r inZone
    obtain ⟨k, inUse, rfl⟩ := zoneAt mem
    refine ⟨tables.given r ((held_zone good).mpr ⟨k, inUse, inZone⟩), ?_⟩
    rw [data_apexes, apex inUse]
    exact isIn base rules.share.owned inUse inZone
  · intro z mem r gives there
    obtain ⟨k, inUse, rfl⟩ := zoneAt mem
    rw [data_apexes, apex inUse] at there
    obtain ⟨y, held, same, ttl⟩ := tables.kept r gives
    obtain ⟨j, inUse', inZone⟩ := (held_zone good).mp held
    have isCut (k) (inUse : k < (zoneRows MI s).length) (c) (mem : c ∈ cutsAt MI s k) :
        ∃ a ∈ zoneRRs MI s k, a.type.val = Dns.RRType.ns ∧ Dns.Name.Equiv a.name c := by
      rw [cutsAt_eq MI s inUse] at mem
      obtain ⟨a, isNs⟩ := ((good.zones _ (zoneOf_mem MI s k inUse)).cuts_ok c mem).ns
      exact ⟨a, isNs.mem, isNs.type, isNs.owner⟩
    have placed := held_in base rules.share rules.nested isCut inUse inUse' inZone same there
    rw [cutsAt_eq MI s inUse] at placed
    refine placed.imp_left fun ⟨copy, mem, is⟩ => ⟨copy, mem, is, Eq.trans ?_ ttl⟩
    exact good.ttls copy ((held_zone good).mpr ⟨k, inUse, mem⟩) y held (sameRRSet_trans is.1 (sameRRSet_symm same.1))
  · intro z mem
    obtain ⟨k, inUse, rfl⟩ := zoneAt mem
    exact good.nodup k inUse
  · rw [held_zone good]
    constructor
    · rintro ⟨k, inUse, mem⟩
      exact ⟨_, zoneOf_mem MI s k inUse, mem⟩
    · rintro ⟨z, isZone, mem⟩
      obtain ⟨k, inUse, rfl⟩ := zoneAt isZone
      exact ⟨k, inUse, mem⟩

end DnsLoaded
