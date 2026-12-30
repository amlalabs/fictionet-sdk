import DnsEngine.Lemmas.Responder.Takes.Zone
import DnsEngine.Lemmas.Responder.Store.Good
import DnsEngine.Top.Loaded.Example
import DnsEngine.Top.Loaded.Reply

/-! # The server that runs passes the program of `Example.lean`

The builder makes a server with slices for its tables, the server accepts the zone and the address, and what it answers to the query is the
right reply. So `engine_answers` says something of a server that can be made. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderTakes DnsEffect.Responder

set_option autoImplicit false

namespace DnsLoaded.Witness

open Example

def builder : responder.builder.Builder Unit where
  limits := { zones := 1#usize, records := 3#usize, blocked := 0#usize, octets := 64#usize, reply_records := 1#usize }
  config := DnsBuild.responderConfig
  allocator := ()

/-- A table of `length` rows. -/
def table {T : Type} (row : T) (length : Usize) : Slice T := Slice.from (List.replicate length.val row) (by simp; scalar_tac)

theorem table_len {T : Type} (row : T) (length : Usize) : (table row length).len = length :=
  UScalar.eq_of_val_eq (by simp [table])

/-- The tables that the builder asks for. -/
def tables (need : responder.Layout) : responder.Arenas Unit (Slice responder.ZoneRow) (Slice responder.RecordRow) (Slice responder.BlockedRow)
    (Slice U8) (Slice U8) (Slice fictionet_proto_dns.dns_message.Record) :=
  DnsBuild.arenas (table responder.ZoneRow.EMPTY need.zones) (table responder.RecordRow.EMPTY need.records)
    (table { «name» := 0#usize, len := 0#usize } need.blocked) (table 0#u8 need.octets) (table 0#u8 need.stage)
    (table { «name» := ⟨⟨0#usize, 0#usize⟩⟩, kind := 0#u16, «class» := 0#u16, ttl := 0#u32, data := ⟨0#usize, 0#usize⟩ } need.sections)

/-- The program loads its zone and its address. -/
theorem loaded : ∃ s, Loaded (engine DnsBuild.sliceMemory) 1 zone 0#usize [host 60#u32 1#u8] s := by
  have hlaw := DnsResponderArena.sliceMemory_lawful
  obtain ⟨need, laid, isNeed⟩ := builder_layout_takes builder (by simp [builder]) (by simp [builder])
    ⟨by simp [builder], by simp [builder], by simp [builder]; scalar_tac⟩
  obtain ⟨new, made⟩ := build_in_takes DnsBuild.sliceMemory builder (tables need) laid rfl rfl rfl rfl rfl rfl (by simp [tables, table_len])
  match built _ _ _ _ made with
  | .mk (fields := fields) .. =>
  have zones : (listOf DnsBuild.sliceMemory.coreconvertAsRefSelf_ZonesSliceZoneRowInst new.arenas.zones).length = 1 := by
    rw [fields.arenas, listOf_ok _ _ _ rfl]; simp [tables, table, isNeed.zones, builder]
  have records : (listOf DnsBuild.sliceMemory.coreconvertAsRefSelf_RecordsSliceRecordRowInst new.arenas.records).length = 3 := by
    rw [fields.arenas, listOf_ok _ _ _ rfl]; simp [tables, table, isNeed.records, builder]
  have cap : (octetsOf DnsBuild.sliceMemory new).length = 64 := by
    rw [octetsOf, fields.arenas, listOf_ok _ _ _ rfl]; simp [wireOf, tables, table, isNeed.octets, builder]
  have origin_length : (DnsEffect.Names.nameBytes origin).length = 3 := by decide +kernel
  have soa_length : (DnsEffect.Responder.Store.soaOctets zone.soa).length = 26 := by decide +kernel
  obtain ⟨s1, zoneAdded, bare, room⟩ := add_zone_takes hlaw (built_good _ _ _ _ made)
    ⟨fields.zones_len, fields.records_len, fields.blocked_len⟩ (zone := zone) (rd := .soa [[97]] [[97]] 1 1 1 1 1) (rows := 0) (octets := 7)
    origin_named origin_named (by decide) (by decide) (by decide) (by decide +kernel) ⟨origin_named.valid, origin_named.valid⟩
    (by rw [soa_length]; decide) (by omega)
    ⟨by rw [fields.records_len, records]; decide, by rw [fields.octets_len, cap]; simp only [zone, origin_length] at *; rw [soa_length]; decide⟩
  obtain ⟨s2, recordAdded, -⟩ := bare.add_record hlaw (rec := host 60#u32 1#u8) (kind := responder.store.A) (rd := .a 0xC0000201) (rows := 0)
    (octets := 0) origin_named (DnsEffect.Responder.Store.a_kind _) (.inl rfl) (fun r mem => by
      rw [DnsEffect.Responder.Store.A_eq]
      rcases bare.one.rrs r mem with soa | ⟨ns, -⟩
      · rw [soa]; decide
      · rw [ns]; decide) (by decide) (by decide) (DnsEffect.Responder.Store.write_a_takes _) (by decide +kernel) (by decide +kernel)
    (by rw [DnsEffect.Responder.Store.A_eq]; trivial)
    (by rwa [show (DnsEffect.Names.nameBytes (host 60#u32 1#u8).owner).length = 3 from origin_length])
  have isNew : (engine DnsBuild.sliceMemory).New 1 new := ⟨Unit, builder, tables need, made, rfl⟩
  exact ⟨s2, .record (.zone isNew origin_ok zoneAdded) origin_ok recordAdded⟩

/-- What it then answers to the query is the right reply. -/
theorem answered : ∃ s, Loaded (engine DnsBuild.sliceMemory) 1 zone 0#usize [host 60#u32 1#u8] s ∧
    ∀ {out : Slice U8}, RustSlice out → out.length = 512 → ∀ {outcome s' out'},
      (engine DnsBuild.sliceMemory).answer s .Udp (octets (Dns.Encode.message question)) out .Never = ok (outcome, s', out') →
      ∃ length, outcome = .Reply length ∧ wireOf (out'.val.take length.val) = right :=
  loaded.imp fun _ loaded => ⟨loaded, right_asked (engine_answers DnsResponderArena.sliceMemory_lawful) loaded⟩

end DnsLoaded.Witness
