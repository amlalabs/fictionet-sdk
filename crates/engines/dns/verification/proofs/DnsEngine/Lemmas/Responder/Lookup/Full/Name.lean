import DnsEngine.Effect.Responder.Resolve.Negative
import DnsEngine.Lemmas.Responder.Lookup.Absent.Walk
import DnsEngine.Lemmas.Responder.Lookup.Exact.Cell
import DnsEngine.Lemmas.Responder.Lookup.Full.Addresses
import DnsEngine.Lemmas.Responder.Lookup.Full.Scan
import DnsEngine.Lemmas.Responder.Lookup.Once

/-! # The records of a name fail to go in only when too many are due

`node` puts the RRs of the last name in the answer, and then the addresses that they ask for, or the SOA when there is none. They
are demanded (`OwedAt`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderLookupExact DnsResponderLookupSets
open DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsResponderFull

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {most extra : Nat} {demand : Demand}
  {part : responder.resolve.Part} {L : Secs} {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}

/-- The SOA of zone `z` is demanded. -/
def SoaOwed (MI : responder.Memory M Z R B O S X) (demand : Demand) (s : responder.Server M Z R B O S X) (z : Nat) : Prop :=
  ∀ y ∈ zoneRRs MI s z, y.type.val = Dns.RRType.soa → Dns.Name.Equiv y.name (orgOf MI s z) → demand.authority y

theorem soaOwed_keeps {k : Nat} (keeps : Keeps MI k s s') {z : Nat} : SoaOwed MI demand s' z = SoaOwed MI demand s z := by
  obtain ⟨_, _, rfl, -⟩ := keeps
  rfl

/-- The RRs of zone `z` that are `taken` are demanded, as `put` writes them, with their addresses. When there is none the SOA is demanded. -/
structure OwedAt (MI : responder.Memory M Z R B O S X) (demand : Demand) (s : responder.Server M Z R B O S X) (z : Nat) (taken : Dns.RR → Prop)
    (put : Dns.RR → Dns.RR) : Prop where
  rows : ∀ y ∈ zoneRRs MI s z, taken y → demand.answer (put y)
  soa : (∀ y ∈ zoneRRs MI s z, ¬ taken y) → SoaOwed MI demand s z
  addresses : demand.Addresses (UsableNow MI s)

/-- The SOA record goes in the authority section. -/
theorem soa_full (law : DnsResponderArena.MemoryLawful MI) (saying : Saying MI config most demand .Answer L s rp extra)
    (few : extra ≤ 255 + (octetsOf MI s).length) {z : Usize} (isZone : z.val < s.zones_len.val)
    (owed : SoaOwed MI demand s z.val) {zone : responder.ZoneRow} {row : responder.RecordRow}
    {minimum : U32} (soa : Negative.Soa MI s z zone row minimum) {r : core.result.Result Usize responder.resolve.Full}
    (add : responder.resolve.Server.add MI s rp .Authority zone.soa .Own = ok (r, s', rp')) : Comes most demand (fun _ => Ends MI s' rp') r := by
  obtain ⟨zoneRead, read⟩ := soa
  have good := saying.good
  obtain ⟨zoneInUse, zoneRead'⟩ := zone_view MI law (good.toW MI none) z isZone
  obtain rfl := DnsEffect.Lib.ok_inj (zoneRead.symm.trans zoneRead')
  obtain ⟨_, soa⟩ := (good.zoneRowsOk z.val zoneInUse).soa
  obtain ⟨inUse, is⟩ := List.getElem?_eq_some_iff.mp soa.row_eq
  have lt := inUse
  rw [recordRows_length MI (good.toW MI none)] at lt
  obtain ⟨_, y, read', rowOk⟩ := row_view MI law (good.toW MI none) _ lt
  obtain rfl := DnsEffect.Lib.ok_inj (read.symm.trans read')
  have asked := owed y ((DnsResponderStore.mem_zoneRRs MI s _ y).mpr ⟨_, inUse, by rw [is, soa.zone_eq], rowOk.rr⟩)
    (by rw [(rrOf_fields rowOk.rr).1, fin16_val, is]; exact soa.kind_soa) (by
      have named := nameAt_of rowOk.owner
      rw [is, soa.owner_eq, soa.owner_len_eq] at named
      rw [orgOf_eq MI s zoneInUse]
      simp only [zoneOf, named, Option.getD_some]
      exact eqv_refl _)
  have := owner_short rowOk
  have := rowOk.data
  have := good.sizes.octets
  rcases saying.add law (part := .Authority) (by simp [rank]) (owner := .Own) (m := y.name) (extra' := 2 * (octetsOf MI s).length) read rowOk lt
    (fun _ _ is => nomatch is) (.authority asked (by simp [saying.isOpen.1])) (by simp only [ownerLen]; omega) le_rfl add with
    ⟨moves, saying⟩ | ⟨due, many⟩
  · exact .on (saying.ends (by rw [(keeps_rows MI moves.keeps).2.1]))
  · exact .full due many

/-- The answer that there is no such record, or no such name. -/
theorem negative_full (law : DnsResponderArena.MemoryLawful MI) (saying : Saying MI config most demand .Answer L s rp extra)
    (few : extra ≤ 255 + (octetsOf MI s).length) {z : Usize} (isZone : z.val < s.zones_len.val) {rcode : U16}
    (owed : SoaOwed MI demand s z.val)
    {r : core.result.Result Unit responder.resolve.Full} (run : responder.resolve.Server.negative MI s rp z rcode = ok (r, s', rp')) :
    Comes most demand (fun _ => Ends MI s' rp') r := by
  have saying : Saying MI config most demand .Answer L s { rp with rcode := rcode } extra :=
    { saying with built := saying.built.withHead rfl rfl rfl rfl rfl rfl, staged := saying.staged }
  cases (negative_effect ..).mp run with
  | full soa add =>
    cases soa_full law saying few isZone owed soa add with
    | full due many => exact .full due many
  | added soa add _ _ _ put =>
    cases soa_full law saying few isZone owed soa add with
    | on ends =>
      obtain ⟨size, stage, room⟩ := ends
      exact .on ⟨size, (put_keeps MI law _ _ _ 0 put).stageLen stage law, room⟩

/-- The addresses that the answer asks for. -/
theorem additional_full (law : DnsResponderArena.MemoryLawful MI) (saying : Saying MI config most demand .Answer L s rp extra)
    (few : extra ≤ (octetsOf MI s).length) (addresses : demand.Addresses (UsableNow MI s))
    {r : core.result.Result Unit responder.resolve.Full} (run : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) :
    Comes most demand (fun _ => Ends MI s' rp') r := by
  obtain ⟨_, _, built⟩ := saying.built
  have nothing : addressData MI s L = 0 := addressData_none (by rw [saying.isOpen.2.1, saying.isOpen.2.2]; rfl)
  have saying : Saying MI config most demand (pickPart .All) L s rp (extra + addressData MI s L) :=
    { saying with isOpen := trivial, staged := nothing ▸ saying.staged }
  unfold responder.resolve.Server.additional at run
  cases addresses_full law saying few (by have := built.answers_len; omega) addresses run with
  | on one =>
    obtain ⟨L', one⟩ := one
    exact .on (one.saying.ends (by have := addressData_le (MI := MI) (s := s') L'; have := (keeps_rows MI one.moves.keeps).2.1 ▸ few; omega))
  | full due many => exact .full due many

/-- `y` is an RR of `m`, of a TYPE that the walk `wants`. -/
def AtName (m : Dns.Name) (wants : Nat → Prop) (y : Dns.RR) : Prop := Dns.Name.Equiv y.name m ∧ wants y.type.val

/-- Which row the scan takes, said of the RR that the row holds. -/
theorem cell_takes {z : Usize} {wants : Nat → Prop} {m : Dns.Name} {i : Usize} {row : responder.RecordRow} {taken : Bool}
    {inUse : i.val < (recordRows MI s).length} {y : Dns.RR} (cell : Cell MI s z wants m i row taken inUse y) :
    taken = true ↔ ZoneRow MI s z i.val y ∧ AtName m wants y := by
  obtain rfl := cell.is_row
  have rr := cell.row_ok.rr
  rw [cell.taken_iff, AtName, (rrOf_fields rr).1, fin16_val]
  exact ⟨fun ⟨zone, selects, owner⟩ => ⟨⟨inUse, zone, rr⟩, owner, selects⟩, fun ⟨⟨_, zone, _⟩, owner, selects⟩ => ⟨zone, selects, owner⟩⟩

theorem OwedAt.keeps {k : Nat} (keeps : Keeps MI k s s') {z : Nat} {taken : Dns.RR → Prop} {put : Dns.RR → Dns.RR}
    (owed : OwedAt MI demand s z taken put) : OwedAt MI demand s' z taken put := by
  obtain ⟨rows, octets, -⟩ := keeps_rows MI keeps
  have data : zoneRRs MI s' z = zoneRRs MI s z := by unfold zoneRRs; rw [rows, octets]
  exact ⟨data ▸ owed.rows, by rw [data, soaOwed_keeps keeps]; exact owed.soa, usableNow_keeps keeps ▸ owed.addresses⟩

/-- A row that the scan takes is added once, on an empty answer too, where nothing is compared. -/
theorem put_adds (law : DnsResponderArena.MemoryLawful MI) (saying : Saying MI config most demand .Answer L s rp extra) {z : Usize} {qtype : U16}
    {fresh : Bool} {m : Dns.Name} {i : Usize} {added : I32} {row : responder.RecordRow} {inUse : i.val < (recordRows MI s).length} {y : Dns.RR}
    (cell : Cell MI s z (Dns.QuestionSelectsType qtype.val) m i row true inUse y)
    (scan : Scan MI s z (AtName m (Dns.QuestionSelectsType qtype.val)) id (fun _ => fresh = false) L.an i.val added)
    (holds : ZoneRow MI s z i.val y) (isTaken : AtName m (Dns.QuestionSelectsType qtype.val) y)
    {r : core.result.Result Unit responder.resolve.Full} (put : Node.Put MI s rp i fresh r s' rp') :
    DnsResponderLookupNoDup.AddsOnce MI s rp L i y r s' rp' := by
  have new (isFresh : fresh = true) := scan.new saying.good (fun _ _ _ _ => id) holds isTaken (by simp [isFresh])
  cases put with
  | add isFresh add => exact .added (new isFresh) add
  | addFull isFresh add => exact .full (new isFresh) add
  | once _ once => exact DnsResponderLookupNoDup.add_once_adds law saying.good saying.built cell.read cell.row_ok once

/-- One more record of `m` goes in the answer. -/
theorem node_row_full (law : DnsResponderArena.MemoryLawful MI) {z : Usize} {qtype : U16} {m : Dns.Name} {i : Usize} {row : responder.RecordRow}
    {inUse : i.val < (recordRows MI s).length} {y : Dns.RR} (saying : Saying MI config most demand .Answer L s rp (spent MI s z i.val))
    (cell : Cell MI s z (Dns.QuestionSelectsType qtype.val) m i row true inUse y) (asked : demand.answer y) (new : ∀ x ∈ L.an, ¬ Dns.SameRR x y)
    {r : core.result.Result Usize responder.resolve.Full} (add : responder.resolve.Server.add MI s rp .Answer i .Own = ok (r, s', rp')) :
    Comes most demand (fun _ => Moves MI rp.staged.val s rp s' rp' ∧
      Saying MI config most demand .Answer (L.add .Answer y) s' rp' (spent MI s' z (i.val + 1))) r := by
  obtain rfl := cell.is_row
  have := owner_short cell.row_ok
  have := spent_row inUse (cell.taken_iff.mp rfl).1
  have := spent_le saying.good z (i.val + 1)
  rcases saying.add law le_rfl (owner := .Own) (m := y.name) (extra' := spent MI s z (i.val + 1)) cell.read cell.row_ok cell.lt
    (fun _ _ is => nomatch is) (.answer asked new) (by simp only [ownerLen]; omega) (by omega) add with ⟨moves, saying⟩ | ⟨due, many⟩
  · exact .on ⟨moves, spent_keeps moves.keeps z _ ▸ saying⟩
  · exact .full due many

/-- The records that `node` puts in the answer for a name without an alias. -/
theorem node_walk_full (law : DnsResponderArena.MemoryLawful MI) {z at_ : Usize} {qtype : U16} {fresh : Bool} {m : Dns.Name} (valid : m.Valid)
    {i : Usize} {added : I32} {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    (walk : Node.Walk MI z at_ qtype fresh s rp added i r s' rp') (saying : Saying MI config most demand .Answer L s rp (spent MI s z i.val))
    (staged : StagedName MI s rp at_ m) (isZone : z.val < s.zones_len.val)
    (scan : Scan MI s z (AtName m (Dns.QuestionSelectsType qtype.val)) id (fun _ => fresh = false) L.an i.val added)
    (owed : OwedAt MI demand s z.val (AtName m (Dns.QuestionSelectsType qtype.val)) id) :
    Comes most demand (After MI config most demand s' rp') r := by
  induction walk generalizing L with
  | pass cell step _ ih =>
    obtain ⟨inUse, y, cell⟩ := node_cell MI law saying.good valid staged cell
    refine ih (saying.mono (spent_mono (by omega))) staged isZone (scan.pass step fun y' row isTaken => ?_) owed
    obtain rfl := Option.some.inj (cell.row_ok.rr.symm.trans (cell.is_row ▸ row.2.2))
    exact nomatch (cell_takes cell).mpr ⟨row, isTaken⟩
  | put cell put count step _ ih =>
    obtain ⟨inUse, y, cell⟩ := node_cell MI law saying.good valid staged cell
    obtain ⟨row, isTaken⟩ := (cell_takes cell).mp rfl
    cases put_adds law saying cell scan row isTaken put with
    | present => exact ih (saying.mono (spent_mono (by omega))) staged isZone (scan.take step count row isTaken fun _ => .inl) owed
    | added new add =>
      cases node_row_full law saying cell (owed.rows y row.held isTaken) new add with
      | on one =>
        obtain ⟨moves, saying⟩ := one
        exact ih (step ▸ saying) (staged.moves MI law moves) ((keeps_rows MI moves.keeps).2.2.2 ▸ isZone)
          ((scan.take step count row isTaken (by simp [Secs.add])).keeps moves.keeps) (owed.keeps moves.keeps)
  | full cell put =>
    obtain ⟨inUse, y, cell⟩ := node_cell MI law saying.good valid staged cell
    obtain ⟨row, isTaken⟩ := (cell_takes cell).mp rfl
    cases put_adds law saying cell scan row isTaken put with
    | full new add =>
      cases node_row_full law saying cell (owed.rows y row.held isTaken) new add with
      | full due many => exact .full due many
  | nodata past run =>
    exact (negative_full law saying ((spent_le saying.good z _).trans (Nat.le_add_left ..)) isZone (owed.soa (scan.nothing saying.good past))
      run).done
  | answered _ _ run => exact (additional_full law saying (spent_le saying.good z _) owed.addresses run).done

end DnsResponderFull
