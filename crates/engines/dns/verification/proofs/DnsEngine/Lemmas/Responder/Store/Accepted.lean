import DnsEngine.Inv.Responder.RecordRR
import DnsEngine.Lemmas.Responder.Store.Shared
import DnsEngine.Lemmas.Responder.Store.SameDataReads
import DnsEngine.Effect.Responder.Store.Held

/-! # The RRs of a zone after a record is accepted

`add_record` puts the RR of the record after the RRs of the zone, unless the zone holds a copy of it (RFC 2181 5). `Accepted` says so;
`held_copy` finds the copy. `Took` is the same of all zones together, where the RR may be there twice, in the zones above and below a cut. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore

/-- A zone took a record: its RRs were `before` and are `after`. The record's RR `x` is new and the last of them, or the zone held a copy
`y` of it already. -/
inductive Accepted (cls : Fin (2 ^ 16)) (n : Dns.Name) (kind : U16) (ttl : U32) (data : Dns.Bytes) (before after : List Dns.RR) : Prop
  | added {x : Dns.RR} (record : RecordRR cls n kind ttl data x) (new : ∀ y ∈ before, ¬ Dns.SameRR y x) (rows : after = before ++ [x])
  | held {x y : Dns.RR} (record : RecordRR cls n kind ttl data x) (mem : y ∈ before) (same : Dns.SameRR y x) (rows : after = before)

/-- The server took the RR `x`: it holds what it held, `before`, and a copy of `x` with its TTL, and nothing else. -/
structure Took (x : Dns.RR) (before after : List Dns.RR) : Prop where
  old : before ⊆ after
  new : ∀ r ∈ after, r ∈ before ∨ r = x
  copy : ∃ y ∈ after, Dns.SameRR y x ∧ y.ttlRaw = x.ttlRaw

/-- A copy that was held is held still. -/
theorem Took.keeps {x r : Dns.RR} {before after : List Dns.RR} (took : Took x before after)
    (copy : ∃ y ∈ before, Dns.SameRR y r ∧ y.ttlRaw = r.ttlRaw) : ∃ y ∈ after, Dns.SameRR y r ∧ y.ttlRaw = r.ttlRaw :=
  copy.imp fun _ => .imp_left (took.old ·)

/-- A record gives one RR: its octets are read in one way. -/
theorem RecordRR.unique {cls : Fin (2 ^ 16)} {n : Dns.Name} {kind : U16} {ttl : U32} {data : Dns.Bytes} {x y : Dns.RR}
    (isX : RecordRR cls n kind ttl data x) (isY : RecordRR cls n kind ttl data y) : x = y := by
  have reads {x : Dns.RR} (is : RecordRR cls n kind ttl data x) :
      ∃ tbl, Dns.decodeRData data false [] (Dns.rdataFormat kind.val cls.val) 0 (0 + data.length) = .ok (x.rdata, tbl) := by
    rw [is.flat]; exact Dns.Wire.decodeRData_enc _ _ _ _ _ is.fits (Dns.Wire.at_whole _)
  obtain ⟨_, readX⟩ := reads isX
  obtain ⟨_, readY⟩ := reads isY
  rw [readX, Except.ok.injEq, Prod.mk.injEq] at readY
  cases x; cases y
  simp only [Dns.RR.mk.injEq]
  exact ⟨isX.owner.trans isY.owner.symm, isX.type.trans isY.type.symm, isX.rclass.trans isY.rclass.symm, isX.ttlRaw.trans isY.ttlRaw.symm, readY.1⟩

/-- After it, the zone has the RRs that it had and a copy of the RR of the record. -/
theorem Accepted.copy {cls : Fin (2 ^ 16)} {n : Dns.Name} {kind : U16} {ttl : U32} {data : Dns.Bytes} {before after : List Dns.RR}
    (accepted : Accepted cls n kind ttl data before after) :
    before ⊆ after ∧ ∃ x y, RecordRR cls n kind ttl data x ∧ y ∈ after ∧ Dns.SameRR y x := by
  cases accepted with
  | @added x record _ rows => exact ⟨by simp [rows], x, x, record, by simp [rows], sameRR_refl x⟩
  | held record mem same rows => exact ⟨by simp [rows], _, _, record, rows ▸ mem, same⟩

/-- After it, the zone has an RR of that owner and TYPE. -/
theorem Accepted.holds {cls : Fin (2 ^ 16)} {n : Dns.Name} {kind : U16} {ttl : U32} {data : Dns.Bytes} {before after : List Dns.RR}
    (accepted : Accepted cls n kind ttl data before after) : ∃ y ∈ after, y.type = fin16 kind ∧ Dns.Name.Equiv y.name n := by
  obtain ⟨-, x, y, record, mem, same⟩ := accepted.copy
  have set_ := sameRRSet_iff.mp same.1
  exact ⟨y, mem, set_.type.trans record.type, record.owner ▸ set_.owner⟩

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
theorem held_copy (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s) (zone : Usize)
    (owner : Slice U8) (kind : U16) (ttl : U32) (data : Slice U8) (n : Dns.Name) (hv : Dns.Name.Valid n)
    (hx : wireOf owner.val = n.flat) (notSoa : kind ≠ responder.store.SOA)
    (h : responder.store.Server.held MI s zone owner kind data = ok true) :
    ∃ x, RecordRR (clOf MI s zone.val) n kind ttl (wireOf data.val) x ∧ ∃ y ∈ zoneRRs MI s zone.val, Dns.SameRR y x := by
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
    have whole : Dns.Wire.At (wireOf data.val) (0#usize : Usize).val (wireOf data.val) := Dns.Wire.at_whole _
    have octets : (Slice.len data).val = (wireOf data.val).length := by simp [wireOf]
    obtain ⟨rdata, fitsX, flat⟩ := DnsResponderLookupExact.same_data_reads notSoa _ fits at_ (by omega) whole octets same
    refine ⟨{ y with «name» := n, ttlRaw := fin32 ttl, rdata },
      { owner := rfl, type := type.trans (by rw [isKind]), rclass := cls, ttlRaw := rfl, fits := fitsX, flat },
      y, (mem_zoneRRs MI s _ y).mpr ⟨k.val, hil, by rw [inZone], hy.rr⟩, DnsResponderLookupExact.sameRR_of_data (ho.equiv.mp rfl) rfl rfl ?_⟩
    rw [type, fin16_val, isKind]
    exact DnsResponderLookupExact.same_data_true kind _ oc data _ _ 0#usize (Slice.len data) y.rdata rdata fits fitsX at_ (by omega)
      (by rw [← flat]; exact whole) (octets.trans (congrArg _ flat)) (by omega) (by scalar_tac) same

end DnsResponderStore
