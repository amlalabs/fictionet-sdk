import DnsEngine.Top.Loaded.Answer
import DnsEngine.Lemmas.Responder.Store.Accepted
import DnsEngine.Effect.Responder.Store.WriteData

/-! # The addresses of a zone, one accepted record at a time

`addressRRs` reads the addresses of a name out of the RRs of a zone. If they are those that were loaded, they are so after one more
record is accepted (`addressesAt_accepted`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsEffect.Responder.Store

set_option autoImplicit false

namespace DnsLoaded

/-- The name of a `Name` that holds one. -/
theorem nameOf_eq {nm : names.Name} {n : Dns.Name} (named : IsName nm n) : nameOf nm = n := by
  have flat := named.flat
  rw [DnsEffect.Names.nameBytes_val] at flat
  have long : nm.wire.val.length = 255 := nm.wire.property
  have : nm.len.val ≤ 255 := by scalar_tac
  have whole : NameAt (wireOf nm.wire.val) nm.len.val 0 nm.len.val n :=
    .intro named.valid (by rw [← flat]; simp [wireOf]; omega) (by omega) (by simpa [Dns.slice, wireOf, List.map_take] using flat)
  rw [nameOf, nameAt_of whole]; rfl

/-- The octets of the address in the data that a program gave: those of its RDATA, for the TYPE A. -/
theorem addressOf_eq {data : records.Data} {kind : U16} (isKind : data.kind = ok kind) :
    addressOf data = if kind.val = Dns.RRType.a then some (wireOf (dataOctets data)) else none := by
  cases data <;>
    simp only [records.Data.kind, records.RecordType.A, records.RecordType.AAAA, records.RecordType.NS, records.RecordType.CNAME,
      records.RecordType.PTR, records.RecordType.MX, records.RecordType.SRV, records.RecordType.TXT, ok.injEq] at isKind <;>
    subst isKind <;> simp [addressOf, dataOctets, Dns.RRType.a]

theorem isNs_of {data : records.Data} {kind : U16} (isKind : data.kind = ok kind) (ns : kind.val = Dns.RRType.ns) : IsNs data := by
  cases data <;>
    simp only [records.Data.kind, records.RecordType.A, records.RecordType.AAAA, records.RecordType.NS, records.RecordType.CNAME,
      records.RecordType.PTR, records.RecordType.MX, records.RecordType.SRV, records.RecordType.TXT, ok.injEq] at isKind <;>
    subst isKind <;> simp_all [IsNs, Dns.RRType.ns]

theorem address_of_fits {rdata : Dns.RData} (fits : Dns.Wire.RData.Fits .a rdata) : ∃ address, rdata = .a address := by
  cases rdata <;> simp_all [Dns.Wire.RData.Fits, Dns.Wire.ExtFits, Dns.Wire.ExtLayout]

/-- An A record that a program gave is the RR that the server reads from it. -/
theorem addressRecord_eq {record : records.Record} {n : Dns.Name} {kind : U16} {x : Dns.RR} (named : IsName record.owner n)
    (isKind : record.data.kind = ok kind) (isA : kind.val = Dns.RRType.a)
    (read : RecordRR (Dns.bits 16 Dns.RRClass.inet) n kind record.ttl_s (wireOf (dataOctets record.data)) x) :
    addressRecord record = some x := by
  obtain ⟨owner, type, rclass, ttlRaw, fits, flat⟩ := read
  rw [isA, show Dns.rdataFormat Dns.RRType.a (Dns.bits 16 Dns.RRClass.inet).val = .a from rfl] at fits
  obtain ⟨address, isAddress⟩ := address_of_fits fits
  have same : Dns.bits 32 (Dns.beNat (Dns.beBytes 4 address.val)) = address := by
    rw [Dns.Wire.beNat_beBytes]
    exact Fin.ext (by simp only [Dns.bits]; have := address.isLt; omega)
  cases x
  subst owner type rclass ttlRaw isAddress
  simp only [addressRecord, addressOf_eq isKind, isA, ↓reduceIte, Option.map_some, flat, Dns.flatRData, same, nameOf_eq named]
  rw [show Dns.bits 16 Dns.RRType.a = fin16 kind from Fin.ext (by rw [fin16_val, isA]; rfl)]

open Classical in
/-- The addresses of the name `n` among the RRs `rrs`. -/
noncomputable def addressRRs (n : Dns.Name) (rrs : List Dns.RR) : List Dns.RR :=
  rrs.filter fun r => r.type.val = Dns.RRType.a ∧ Dns.Name.Equiv r.name n

theorem addressesAt_append (n : Dns.Name) (record : records.Record) (records : List records.Record) :
    addressesAt n (records ++ [record]) =
      match addressRecord record with
      | some x => if Dns.Name.Equiv x.name n then addOnce (addressesAt n records) x else addressesAt n records
      | none => addressesAt n records := by
  unfold addressesAt
  rw [List.filterMap_append, List.filter_append, List.foldl_append]
  cases read : addressRecord record with
  | none => simp [read]
  | some x => by_cases same : Dns.Name.Equiv x.name n <;> simp [read, same]

theorem addressRRs_append (n : Dns.Name) (rrs : List Dns.RR) (x : Dns.RR) :
    addressRRs n (rrs ++ [x]) =
      if x.type.val = Dns.RRType.a ∧ Dns.Name.Equiv x.name n then addressRRs n rrs ++ [x] else addressRRs n rrs := by
  unfold addressRRs
  rw [List.filter_append]
  split <;> simp [*]

/-- If the zone holds the addresses that were loaded, it does so after it accepts one more record. -/
theorem addressesAt_accepted {before after : List Dns.RR} {record : records.Record} {records : List records.Record}
    {n : Dns.Name} {kind : U16} (named : IsName record.owner n) (isKind : record.data.kind = ok kind)
    (inet : ∀ r ∈ before, r.rclass = Dns.bits 16 Dns.RRClass.inet) (loaded : ∀ m, addressRRs m before = addressesAt m records)
    (accepted : Accepted (Dns.bits 16 Dns.RRClass.inet) n kind record.ttl_s (wireOf (dataOctets record.data)) before after)
    (m : Dns.Name) : addressRRs m after = addressesAt m (records ++ [record]) := by
  rw [addressesAt_append, ← loaded m]
  by_cases isA : kind.val = Dns.RRType.a
  · cases accepted with
    | @added x read new rows =>
      have typeA : x.type.val = Dns.RRType.a := by rw [read.type, fin16_val, isA]
      rw [rows, addressRRs_append, addressRecord_eq named isKind isA read]
      by_cases asked : Dns.Name.Equiv x.name m
      · have fresh : x.rdata ∉ (addressRRs m before).map (·.rdata) := by
          intro old
          obtain ⟨y, mem, same⟩ := List.mem_map.mp old
          obtain ⟨here, isAddress⟩ := List.mem_filter.mp mem
          obtain ⟨yA, yName⟩ := of_decide_eq_true isAddress
          exact new y here (DnsResponderLookupExact.sameRR_of_data (eqv_trans yName (eqv_symm asked))
            ((inet y here).trans read.rclass.symm) (Fin.ext (yA.trans typeA.symm)) ⟨by rw [same], fun _ => same⟩)
        simp [typeA, asked, addOnce, fresh]
      · simp [asked]
    | @held y mem type owner same readable rows =>
      obtain ⟨x, read⟩ := readable (by rw [isA]; decide)
      rw [rows, addressRecord_eq named isKind isA read]
      by_cases asked : Dns.Name.Equiv x.name m
      · have one := same x read
        have fits := read.fits
        rw [isA, show Dns.rdataFormat Dns.RRType.a (Dns.bits 16 Dns.RRClass.inet).val = .a from rfl] at fits
        have data : y.rdata = x.rdata := by
          have := one.2
          obtain ⟨address, isAddress⟩ := address_of_fits fits
          rw [isAddress] at this ⊢
          cases isData : y.rdata <;> rw [isData] at this <;> cases this
          rfl
        have old : x.rdata ∈ (addressRRs m before).map (·.rdata) :=
          List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨mem, decide_eq_true
            ⟨by rw [type, fin16_val, isA], eqv_trans one.1.1 asked⟩⟩, data⟩
        simp [asked, addOnce, old]
      · simp [asked]
  · have none : addressRecord record = none := by simp [addressRecord, addressOf_eq isKind, isA]
    rw [none]
    cases accepted with
    | added read _ rows => simp [rows, addressRRs_append, read.type, fin16_val, isA]
    | held _ _ _ _ _ rows => rw [rows]

end DnsLoaded
