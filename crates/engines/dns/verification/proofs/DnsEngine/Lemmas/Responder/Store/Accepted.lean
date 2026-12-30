import DnsEngine.Lemmas.Responder.Store.Shared
import DnsEngine.Lemmas.Responder.Store.SameDataTrue
import DnsEngine.Effect.Responder.Store.Held

/-! # The RRs of a zone after a record is accepted

`add_record` puts the RR of the record after the RRs of the zone, unless the zone holds a copy of it (RFC 2181 5). `Accepted` says so;
`held_accepted` is the second case. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore

/-- `x` is the RR of the CLASS `cls` with the owner `n`, the TYPE `kind`, the TTL `ttl` and the RDATA octets `data`. -/
structure RecordRR (cls : Fin (2 ^ 16)) (n : Dns.Name) (kind : U16) (ttl : U32) (data : Dns.Bytes) (x : Dns.RR) : Prop where
  owner : x.name = n
  type : x.type = fin16 kind
  rclass : x.rclass = cls
  ttlRaw : x.ttlRaw = fin32 ttl
  fits : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val cls.val) x.rdata
  flat : data = Dns.flatRData x.rdata

/-- A zone took a record: its RRs were `before` and are `after`. If it held the record already, the RDATA of a TYPE that is compared octet
for octet is known to be good; the names in the others are compared alone. -/
inductive Accepted (cls : Fin (2 ^ 16)) (n : Dns.Name) (kind : U16) (ttl : U32) (data : Dns.Bytes) (before after : List Dns.RR) : Prop
  | added {x : Dns.RR} (record : RecordRR cls n kind ttl data x) (new : ∀ y ∈ before, ¬ Dns.SameRR y x) (rows : after = before ++ [x])
  | held {y : Dns.RR} (mem : y ∈ before) (type : y.type = fin16 kind) (owner : Dns.Name.Equiv y.name n)
      (same : ∀ x, RecordRR cls n kind ttl data x → Dns.SameRR y x)
      (readable : ¬ ((2 ≤ kind.val ∧ kind.val ≤ 9) ∨ kind.val = 12 ∨ kind.val = 14 ∨ kind.val = 15) → ∃ x, RecordRR cls n kind ttl data x)
      (rows : after = before)

/-- After it, the zone has an RR of that owner and TYPE. -/
theorem Accepted.holds {cls : Fin (2 ^ 16)} {n : Dns.Name} {kind : U16} {ttl : U32} {data : Dns.Bytes} {before after : List Dns.RR}
    (accepted : Accepted cls n kind ttl data before after) : ∃ y ∈ after, y.type = fin16 kind ∧ Dns.Name.Equiv y.name n := by
  cases accepted with
  | @added x record _ rows => exact ⟨x, by simp [rows], record.type, by rw [record.owner]; exact eqv_refl _⟩
  | @held y mem type owner _ _ rows => exact ⟨y, rows ▸ mem, type, owner⟩

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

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

/-- `held` saying yes: the zone holds the record. -/
theorem held_accepted (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (owner : Slice U8) (kind : U16) (ttl : U32) (data : Slice U8) (n : Dns.Name) (hv : Dns.Name.Valid n)
    (hx : wireOf owner.val = n.flat)
    (h : responder.store.Server.held MI s zone owner kind data = ok true) :
    Accepted (clOf MI s zone.val) n kind ttl (wireOf data.val) (zoneRRs MI s zone.val) (zoneRRs MI s zone.val) := by
  have hy0 : (owner.val.drop (0#usize).val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) =
      n.flat ++ [] := by simpa [wireOf] using hx
  rcases DnsEffect.Responder.Store.Scan.firstHit
      ((DnsEffect.Responder.Store.held_effect MI s zone owner kind data true).mp h) with
    ⟨k, hk⟩ | ⟨hm, -⟩
  swap
  · cases hm
  match hk.answer.2 with
  | .mk (read := read) (cond := cond) (octets := octets) (owned := owned) (same := same) =>
    obtain ⟨hil, y, b, ho⟩ := owned_by_row MI hlaw hg k hk.lt owner 0#usize n [] hv hy0
    have hy := ho.row
    rw [ho.record, ok.injEq] at read
    subst read
    rw [ho.owned, ok.injEq] at owned
    subst owned
    simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
    obtain ⟨inZone, isKind⟩ := cond
    obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
    rw [hoc, ok.injEq] at octets
    subst octets
    obtain ⟨type, rclass, -⟩ := rrOf_fields hy.rr
    have limit := hg.sizes.octets
    have cls : y.rclass = clOf MI s zone.val := by
      obtain ⟨zr, isRow, same⟩ := Option.map_eq_some_iff.mp hy.zone
      rw [clOf, ← inZone, isRow, rclass, ← same]
    have fits := rowOk_fits hy limit
    have clsVal : ((recordRows MI s)[k.val]'hil).class.val = (clOf MI s zone.val).val := by rw [← cls, rclass, fin16_val]
    rw [isKind, clsVal] at fits
    have long := congrArg List.length hy.flat
    have inside := hy.data
    have most := oc.property
    have octetsLength : (octetsOf MI s).length = oc.val.length := by simp [hov, wireOf]
    simp only [Dns.slice, List.length_take, List.length_drop] at long
    have at_ : Dns.Wire.At (wireOf oc.val) _ (Dns.flatRData y.rdata) := hov ▸ at_of_slice hy.flat
    rw [isKind] at same
    refine .held ((mem_zoneRRs MI s _ y).mpr ⟨k.val, hil, by rw [inZone], hy.rr⟩) (type.trans (by rw [isKind])) (ho.equiv.mp rfl)
      (fun x record => ?_) (fun octetwise => ⟨{ y with «name» := n, ttlRaw := fin32 ttl }, ?_⟩) rfl
    · have dataLength := congrArg List.length record.flat
      simp only [wireOf, List.length_map] at dataLength
      refine DnsResponderLookupExact.sameRR_of_data (by rw [record.owner]; exact ho.equiv.mp rfl) (cls.trans record.rclass.symm)
        (type.trans (by rw [isKind, record.type])) ?_
      rw [type, fin16_val, isKind]
      exact DnsResponderLookupExact.same_data_true kind (clOf MI s zone.val).val oc data _ _ 0#usize (Slice.len data) y.rdata x.rdata
        fits record.fits at_ (by omega) ⟨[], by simp [record.flat]⟩ (by simpa [Slice.length] using dataLength) (by omega) (by scalar_tac)
        same
    · exact { owner := rfl, type := type.trans (by rw [isKind]), rclass := cls, ttlRaw := rfl, fits,
              flat := (DnsResponderLookupExact.same_data_octets octetwise at_ (by omega) (Dns.Wire.at_whole _) (by simp [wireOf]) same).symm }

end DnsResponderStore
