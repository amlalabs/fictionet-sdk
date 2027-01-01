import DnsEngine.Lemmas.Responder.Takes.Misfit
import DnsEngine.Top.Loaded.Checks

/-! # Why `add_staged` refuses a record

It is `add_record` once the data is encoded: the record is no RR, the server holds something against it, or a table is full. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderTakes
open DnsEffect.Responder.Store (add_staged_effect)
open DnsEffect.Names

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- The rows that a record of this TYPE may take. -/
def rowsOfKind (kind : U16) : Nat := if kind = 2#u16 then 2 else 1

/-- Why the server `s` refuses a record for the zone `zone`. -/
inductive Refused (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (zone : Nat) (n : Dns.Name) (kind : U16) (ttl : U32)
    (data : Dns.Bytes) : responder.Refusal → Prop
  | noZone (none : (zoneRows MI s).length ≤ zone) : Refused MI s zone n kind ttl data .Zone
  | noRR (inUse : zone < (zoneRows MI s).length) (none : ¬ Readable (clOf MI s zone) n kind ttl data) : Refused MI s zone n kind ttl data .Data
  | fault {r : Dns.RR} {why : responder.Refusal} (inUse : zone < (zoneRows MI s).length) (is : Stands (clOf MI s zone) n kind ttl data r)
      (fault : StoreFault MI s zone r why) : Refused MI s zone n kind ttl data why
  | rows (full : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length <
      s.records_len.val + rowsOfKind kind) :
      Refused MI s zone n kind ttl data .NoRoom
  | octets (full : (octetsOf MI s).length < s.octets_len.val + (n.flat.length + data.length)) : Refused MI s zone n kind ttl data .NoRoom

variable {config : responder.Config} {w : Option Nat} {s s' : responder.Server M Z R B O S X} {zone len : Usize}
  {x data : Slice U8} {kind : U16} {ttl : U32} {n : Dns.Name}

theorem add_staged_refused (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGoodW MI w config s) (cuts : Cuts MI s)
    (front : DnsEffect.Responder.Store.Front MI s len data) (valid : n.Valid) (wire : wireOf x.val = n.flat) {why : responder.Refusal}
    (run : responder.store.Server.add_staged MI s zone x kind ttl len = ok (.Err why, s')) :
    Refused MI s zone.val n kind ttl (wireOf data.val) why := by
  have count := zoneRows_length MI good
  have owner_length : n.flat.length = x.length := by rw [← wire]; simp [wireOf]
  have data_length : (wireOf data.val).length = data.length := by simp [wireOf]
  have inUse (held : ¬ zone ≥ s.zones_len) : zone.val < (zoneRows MI s).length := by rw [count]; scalar_tac
  cases (add_staged_effect MI front ..).mp run with
  | noZone past => exact .noZone (by rw [count]; scalar_tac)
  | noPartner held _ partner =>
    obtain ⟨r, stands, -⟩ := exists_stands (clOf MI s zone.val) n kind ttl (wireOf data.val) (.txt [])
    obtain ⟨rfl, noPlace⟩ := cut_partner_refused hlaw good cuts (inUse held) (r := r) (stands.owner ▸ valid) (stands.owner ▸ wire) stands.type partner
    exact .fault (inUse held) stands (.outside noPlace)
  | refused held _ partner checks =>
    obtain ⟨rfl, none⟩ | ⟨r, stands, fault⟩ := record_ok_refused hlaw good cuts (inUse held) valid wire partner checks
    · exact .noRR (inUse held) none
    · exact .fault (inUse held) stands fault
  | atCut held _ _ _ refused =>
    obtain ⟨r, stands, -⟩ := exists_stands (clOf MI s zone.val) n kind ttl (wireOf data.val) (.txt [])
    cases delegation_ok_answer hlaw good (inUse held) (r := r) (stands.owner ▸ valid) (stands.owner ▸ wire) stands.type refused with
    | clash mem clash other => exact .fault (inUse held) stands (.conflict mem (fun same => other (sameRRSet_iff.mp same.1).type) clash)
    | noCut isDs none => exact .fault (inUse held) stands (.outside (.noCut isDs none))
  | @noRoom _ pair _ _ checked _ need view full =>
    obtain ⟨held, _, partner, _, _⟩ := checked
    have out := cut_partner_ok MI hlaw good zone (count ▸ inUse held) x kind n valid wire pair partner
    have most : (DnsEffect.Responder.Store.AddRecord.room pair).val ≤ rowsOfKind kind := by
      cases pair with
      | none => unfold rowsOfKind; split <;> simp [DnsEffect.Responder.Store.AddRecord.room]
      | some => rw [rowsOfKind, out.kind_ns, DnsEffect.Responder.Store.NS_eq]; simp [DnsEffect.Responder.Store.AddRecord.room]
    refine .rows ?_
    rw [listOf_ok _ _ _ view]
    have := add_val need
    scalar_tac
  | ownerFails _ _ owner =>
    obtain ⟨rfl, full⟩ := append_misfit hlaw owner
    exact .octets (by simp only at full; omega)
  | dataFails _ _ owner write =>
    obtain ⟨rfl, full⟩ := second_misfit hlaw owner write
    exact .octets (by simp only at full; omega)
  | notEncodable checked _ appended encode =>
    obtain ⟨held, read, _, _, _⟩ := checked
    obtain ⟨first, second⟩ := appended
    obtain ⟨_, zoneRow⟩ := zone_view MI hlaw good zone (count ▸ inUse held)
    obtain rfl := DnsEffect.Lib.ok_inj (read.symm.trans zoneRow)
    refine .noRR (inUse held) fun is => ?_
    obtain ⟨⟨_, reads⟩, type, _, short, _⟩ := is
    have fits := reads.fits
    rw [clOf_eq MI s (inUse held), fin16_val] at fits
    exact not_encodable hlaw good valid wire type (good.zoneRowsOk _ (inUse held)).cls.ne_any first second encode
      (data_length ▸ short) reads.flat fits

theorem Refused.of_kept (good : StoreGoodW MI w config s) (kept : Kept MI s s') {k : Nat} {data : Dns.Bytes} {why : responder.Refusal}
    (refused : Refused MI s' k n kind ttl data why) : Refused MI s k n kind ttl data why := by
  have view := SameView.of_kept MI good kept
  obtain ⟨org, cls, cuts, rrs⟩ := view.funs
  have count : (zoneRows MI s').length = (zoneRows MI s).length := by rw [view.rows]
  have names := kept.room.names MI good kept.octets
  cases refused with
  | noZone none => exact .noZone (count ▸ none)
  | noRR inUse none => exact .noRR (count ▸ inUse) (cls ▸ none)
  | fault inUse is fault =>
    refine .fault (count ▸ inUse) (cls ▸ is) ?_
    cases fault with
    | blocked mem below => exact .blocked (names ▸ mem) below
    | outside noPlace =>
      refine .outside ?_
      cases noPlace with
      | notIn out => exact .notIn (by rwa [org, cls, count] at out)
      | noCut isDs none => exact .noCut isDs (cuts ▸ none)
      | notDelegated isNs inUse rclass origin isCut higher none =>
        exact .notDelegated isNs (count ▸ inUse) (cls ▸ rclass) (org ▸ origin) (cuts ▸ isCut) higher (rrs ▸ none)
    | conflict mem other clash => exact .conflict (rrs ▸ mem) other (org ▸ clash)
    | ttl inUse mem same other => exact .ttl (count ▸ inUse) (rrs ▸ mem) same other
  | rows full => exact .rows (by rwa [kept.records, kept.records_len] at full)
  | octets full => exact .octets (by rwa [kept.octets_length, kept.octets_len] at full)

/-- Why `add_record` refuses a record: a text of it is too long, or the reason is one of `add_staged`. -/
theorem add_record_refused (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGoodW MI w config s) (cuts : Cuts MI s) {record : records.Record}
    (named : IsName record.owner n) (isKind : record.data.kind = ok kind) {why : responder.Refusal}
    (run : responder.store.Server.add_record MI s zone record = ok (.Err why, s')) :
    why = .Data ∧ DnsEffect.Responder.Store.LongText record.data ∨
      Refused MI s zone.val n kind record.ttl_s (wireOf (DnsEffect.Responder.Store.dataOctets record.data)) why := by
  cases (DnsEffect.Responder.Store.add_record_effect MI s zone record _ s').mp run with
  | refused wrote =>
    obtain ⟨rfl, long⟩ | wrong := wrote_refused MI hlaw good (DnsEffect.Responder.Store.write_data_fills record.data) wrote
    · exact .inr (.octets (by simp only [wireOf, List.length_map]; omega))
    · exact .inl wrong
  | staged wrote isKind' add =>
    obtain rfl := DnsEffect.Lib.ok_inj (isKind.symm.trans isKind')
    have kept := wrote_kept MI hlaw good (DnsEffect.Responder.Store.write_data_fills record.data) wrote
    obtain ⟨data, isData, front⟩ := wrote_front MI hlaw (DnsEffect.Responder.Store.write_data_fills record.data) wrote
    exact .inr (.of_kept good kept
      (isData ▸ add_staged_refused hlaw (good_of_kept MI good kept) (.of_kept MI good kept cuts) front named.1 named.2 add))

end DnsLoaded
