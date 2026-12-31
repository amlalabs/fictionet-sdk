import DnsEngine.Lemmas.Lib.InRust
import DnsEngine.Top.Loaded.Alias
import DnsEngine.Lemmas.Responder.Store.Good
import DnsEngine.Lemmas.Responder.Undecoded
import DnsEngine.Lemmas.Responder.Writes.Answer

/-! # What the tables of a loaded server hold

`Holds` is the server that runs, once a program has loaded it: its tables have the one zone, the owners and the addresses that were loaded, and
NS records and aliases that were loaded alone. The builder and each call keep it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderBare DnsEffect.Responder.Store

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- No slice is so long that the counts that go past its end leave a `usize`. -/
theorem RustSlice.short {octets : Slice U8} (isSlice : RustSlice octets) : octets.length + 65600 ≤ Usize.max :=
  Library.room_after_isize isSlice

/-- The tables of `s` hold `zone`, whose handle is `handle`, and `records`. A reply has room for `most` records. -/
structure Holds (most : Nat) (zone : responder.store.Zone) (handle : Usize) (records : List records.Record)
    (s : responder.Server M Z R B O S X) : Prop where
  good : ∃ config, StoreGood MI config s
  handle_eq : handle.val = 0
  one : (zoneRows MI s).length = 1
  origin : orgOf MI s 0 = nameOf zone.origin
  cls : clOf MI s 0 = fin16 zone.class
  unblocked : s.blocked_len.val = 0
  room : (listOf MI.coreconvertAsRefSelf_SectionsSliceRecordInst s.arenas.sections).length = most + 1
  addresses : zone.class = 1#u16 → ∀ n, addressRRs n (zoneRRs MI s 0) = addressesAt n records
  servers : ∀ r ∈ zoneRRs MI s 0, r.type.val = Dns.RRType.ns → r.name = nameOf zone.origin ∨
    ∃ record ∈ records, IsNs record.data ∧ r.name = nameOf record.owner
  owners : ∀ record ∈ records, ∃ r ∈ zoneRRs MI s 0, Dns.Name.Equiv r.name (nameOf record.owner)
  aliases : ∀ r ∈ zoneRRs MI s 0, ∀ target, AliasTo r target → ∃ record ∈ records, aliasTarget record.data = some target

variable {MI} {most : Nat} {zone : responder.store.Zone} {handle : Usize} {given : List records.Record}
  {s s' : responder.Server M Z R B O S X}

/-- A call that changes the frame alone keeps the tables. -/
theorem Holds.frame (held : Holds MI most zone handle given s) (frame : Frame MI s s') : Holds MI most zone handle given s' := by
  obtain ⟨config, good⟩ := held.good
  have good' := frame.good good
  obtain ⟨sec, _, ready⟩ := good.sizes.arenas
  obtain ⟨stage, sections, scratch, by_⟩ := frame
  obtain ⟨sec', view', same⟩ := by_.sections sec ready.sections_ref
  have room := held.room
  rw [listOf_ok _ _ _ ready.sections_ref] at room
  obtain rfl := by_.eq
  exact { held with
    good := ⟨config, good'⟩
    room := by rw [listOf_ok _ _ _ view']; exact same.trans room }

/-- A new server and its first zone. -/
theorem Holds.of_zone (hlaw : DnsResponderArena.MemoryLawful MI) {limits : responder.Limits} {udp : Nat} (made : (engine MI).New limits udp s)
    (inReply : limits.reply_records.val = most)
    (named : NameOk zone.origin) (added : responder.store.Server.add_zone MI s zone = ok (.Ok handle, s')) : Holds MI most zone handle [] s' := by
  obtain ⟨A, builder, arenas, run, rfl, -⟩ := made
  have good := built_good MI builder arenas s run
  obtain ⟨_, laid, _, _, viewSections, _, _, sectionsLength, -, -, -, fields⟩ := DnsEffect.Responder.built MI builder arenas s run
  obtain ⟨on, named⟩ := named
  have out := add_zone_out MI hlaw good named added
  obtain ⟨rfl, zoneAdded⟩ := out.added _ rfl
  have alone := zoneAdded.only good (by rw [fields.zones_len]; rfl)
  have on_eq := nameOf_eq named
  exact {
    good := ⟨_, out.good⟩
    handle_eq := by rw [fields.zones_len]; rfl
    one := alone.one
    origin := alone.origin.trans on_eq.symm
    cls := alone.cls
    unblocked := by rw [zoneAdded.room.blocked_len, fields.blocked_len]; rfl
    room := by
      rw [zoneAdded.sections, fields.arenas, listOf_ok _ _ _ viewSections]
      have := laid.sections
      simp only [Slice.length] at sectionsLength
      omega
    addresses := fun _ n => List.filter_eq_nil_iff.mpr fun r mem => by
      rcases alone.rrs r mem with soa | ⟨ns, _⟩ <;> simp [*, Dns.RRType.a, Dns.RRType.soa, Dns.RRType.ns]
    servers := fun r mem ns => .inl <| by
      rcases alone.rrs r mem with soa | ⟨_, atOrigin⟩
      · rw [soa] at ns; cases ns
      · exact atOrigin.trans on_eq.symm
    owners := nofun
    aliases := fun r mem target isAlias => by
      rcases alone.rrs r mem with type | ⟨type, _⟩ <;> cases isAlias <;> simp_all [Dns.RRType.soa, Dns.RRType.ns, Dns.RRType.cname] }

theorem Holds.here (held : Holds MI most zone handle given s) : 0 < (zoneRows MI s).length := by rw [held.one]; exact Nat.one_pos

/-- An RR of the zone has the zone's class, and is at or below its origin. -/
theorem Holds.in_zone (held : Holds MI most zone handle given s) {r : Dns.RR} (mem : r ∈ zoneRRs MI s 0) :
    r.rclass = fin16 zone.class ∧ Dns.Name.AtOrBelow r.name (nameOf zone.origin) := by
  obtain ⟨_, good⟩ := held.good
  obtain ⟨rclass, below⟩ := (base_of MI (good.toW MI none)).inZone 0 held.here r mem
  exact ⟨rclass.trans held.cls, held.origin ▸ below⟩

/-- One more record that was accepted. -/
theorem Holds.add_record (hlaw : DnsResponderArena.MemoryLawful MI) {record : records.Record} (held : Holds MI most zone handle given s)
    (named : NameOk record.owner) (added : responder.store.Server.add_record MI s handle record = ok (.Ok (), s')) :
    Holds MI most zone handle (given ++ [record]) s' := by
  obtain ⟨config, good⟩ := held.good
  obtain ⟨n, isName⟩ := named
  obtain ⟨kind, isKind⟩ := data_kind_ok record.data
  obtain ⟨-, out, -⟩ := add_record_goodW MI hlaw (good.toW MI none) handle record isName isKind _ added
  have grows := out.grows
  have accepted := out.added rfl
  obtain rfl : handle = 0#usize := UScalar.eq_of_val_eq held.handle_eq
  have good' := add_record_good MI hlaw good 0#usize record ⟨n, isName⟩ _ added
  have rows : zoneRows MI s' = zoneRows MI s := by simp only [zoneRows, grows.zones, grows.zones_len]
  obtain ⟨m, isOrigin⟩ := (good.zoneRowsOk 0 held.here).origin
  have origin : orgOf MI s' 0 = orgOf MI s 0 := by
    rw [orgOf_nameAt MI s held.here isOrigin]
    exact orgOf_nameAt MI s' (rows ▸ held.here) (by simp only [rows]; exact nameAt_frame isOrigin grows.octets grows.mark)
  exact {
    good := ⟨config, good'⟩
    handle_eq := rfl
    one := rows ▸ held.one
    origin := origin.trans held.origin
    cls := by rw [← held.cls]; simp only [clOf, rows]
    unblocked := by rw [grows.room.blocked_len]; exact held.unblocked
    room := by rw [grows.sections]; exact held.room
    addresses := fun inet m => by
      have cls : fin16 zone.class = Dns.bits 16 Dns.RRClass.inet := by rw [inet]; rfl
      exact addressesAt_accepted isName isKind (fun r mem => (held.in_zone mem).1.trans cls) (held.addresses inet)
        (held.cls.trans cls ▸ accepted) m
    servers := fun r mem ns => by
      have old : r ∈ zoneRRs MI s 0 → _ := fun mem => (held.servers r mem ns).imp_right fun ⟨other, isGiven, nameServer⟩ =>
        (⟨other, List.mem_append_left _ isGiven, nameServer⟩ : ∃ record' ∈ given ++ [record], IsNs record'.data ∧ r.name = nameOf record'.owner)
      cases accepted with
      | held _ _ _ same => exact old (same ▸ mem)
      | added read _ more =>
        rcases List.mem_append.mp (more ▸ mem) with mem | new
        · exact old mem
        · obtain rfl := List.mem_singleton.mp new
          rw [read.type, fin16_val] at ns
          exact .inr ⟨record, by simp, isNs_of isKind ns, read.owner.trans (nameOf_eq isName).symm⟩
    owners := fun other isGiven => by
      rcases List.mem_append.mp isGiven with old | new
      · obtain ⟨r, mem, same⟩ := held.owners other old
        cases accepted with
        | held _ _ _ rows => exact ⟨r, rows ▸ mem, same⟩
        | added _ _ rows => exact ⟨r, rows ▸ List.mem_append_left _ mem, same⟩
      · obtain rfl := List.mem_singleton.mp new
        obtain ⟨r, mem, -, same⟩ := accepted.holds
        exact ⟨r, mem, nameOf_eq isName ▸ same⟩
    aliases := fun r mem target isAlias => by
      have old (mem : r ∈ zoneRRs MI s 0) : ∃ other ∈ given ++ [record], aliasTarget other.data = some target := by
        obtain ⟨other, isGiven, same⟩ := held.aliases r mem target isAlias
        exact ⟨other, List.mem_append_left _ isGiven, same⟩
      cases accepted with
      | held _ _ _ rows => exact old (rows ▸ mem)
      | added read _ rows =>
        rcases List.mem_append.mp (rows ▸ mem) with mem | new
        · exact old mem
        · obtain rfl := List.mem_singleton.mp new
          exact ⟨record, by simp, aliasTarget_eq isKind read isAlias⟩ }

theorem Holds.rowsShort (hlaw : DnsResponderArena.MemoryLawful MI) (held : Holds MI most zone handle given s) :
    DnsResponderLookupFrame.RowsShort MI s :=
  DnsResponderLookup.storeGood_rowsShort MI hlaw held.good.choose_spec

/-- What a program loaded into the server that runs is what its tables hold. -/
theorem holds_loaded (hlaw : DnsResponderArena.MemoryLawful MI) (loaded : Loaded (engine MI) most zone handle given s) :
    Holds MI most zone handle given s := by
  induction loaded with
  | zone made inReply origin added => exact .of_zone hlaw made inReply origin added
  | record _ owner added before => exact before.add_record hlaw owner added
  | answered _ _ _ call before => exact before.frame (DnsResponderWrites.answer_writes hlaw (before.rowsShort hlaw) call).frame
  | truncated _ _ _ call before => exact before.frame (DnsResponderWrites.truncated_writes hlaw (before.rowsShort hlaw) call).frame
  | served _ _ _ _ call before => exact before.frame (DnsResponderWrites.serve_frame hlaw (before.rowsShort hlaw) call)

end DnsLoaded
