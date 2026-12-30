import DnsEngine.Lemmas.Responder.Store.AddRecord1
import DnsEngine.Lemmas.Responder.Store.CoveredType
import DnsEngine.Lemmas.Responder.Store.SameRoom
import DnsEngine.Top.Loaded.Clashes
import DnsEngine.Top.Loaded.Outside

/-! # The checks of a record, when they refuse it

`record_ok` checks a new record against what the server holds. It refuses only a record that no zone can hold (`Readable`), or one that a name to
block, the zone or an RRset that is held rules out (`StoreFault`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore
open DnsEffect.Responder.Store (record_ok_effect ttl_ok_effect storable_eq)

set_option autoImplicit false

namespace DnsLoaded

/-- `r` stands for the record with this owner, TYPE, TTL and data: it is the RR of the record, if there is one. -/
structure Stands (cls : Fin (2 ^ 16)) (n : Dns.Name) (kind : U16) (ttl : U32) (data : Dns.Bytes) (r : Dns.RR) : Prop where
  owner : r.name = n
  type : r.type = fin16 kind
  rclass : r.rclass = cls
  ttlRaw : r.ttlRaw = fin32 ttl
  read : ∀ x, RecordRR cls n kind ttl data x → r = x

/-- An RR stands for each record. It has the data `other` if the record is no RR. -/
theorem exists_stands (cls : Fin (2 ^ 16)) (n : Dns.Name) (kind : U16) (ttl : U32) (data : Dns.Bytes) (other : Dns.RData) :
    ∃ r, Stands cls n kind ttl data r ∧ (RecordRR cls n kind ttl data r ∨ r.rdata = other) := by
  by_cases reads : ∃ x, RecordRR cls n kind ttl data x
  · obtain ⟨x, is⟩ := reads
    exact ⟨x, ⟨is.owner, is.type, is.rclass, is.ttlRaw, fun _ => is.unique⟩, .inl is⟩
  · exact ⟨⟨n, fin16 kind, cls, fin32 ttl, other⟩, ⟨rfl, rfl, rfl, rfl, fun x is => (reads ⟨x, is⟩).elim⟩, .inr rfl⟩

/-- A zone of the CLASS `cls` can hold the record. -/
structure Readable (cls : Fin (2 ^ 16)) (n : Dns.Name) (kind : U16) (ttl : U32) (data : Dns.Bytes) : Prop where
  read : ∃ r, RecordRR cls n kind ttl data r
  type : ZoneType kind.val
  notSoa : kind.val ≠ 6
  short : data.length < 2 ^ 16
  ttl : ttl.val < 2 ^ 31

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {w : Option Nat}
  {s : responder.Server M Z R B O S X} {zone : Usize} {x data : Slice U8} {kind : U16} {ttl : U32} {n : Dns.Name}

/-- What the server `s` has against the RR `r` in its zone `i`. -/
inductive StoreFault (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (i : Nat) (r : Dns.RR) : responder.Refusal → Prop
  | blocked {m : Dns.Name} (mem : m ∈ blockedNames MI s) (below : Dns.Name.AtOrBelow r.name m) : StoreFault MI s i r .Blocked
  | outside (noPlace : NoPlace MI s i r) : StoreFault MI s i r .Outside
  | conflict {y : Dns.RR} (mem : y ∈ zoneRRs MI s i) (other : ¬ Dns.SameRR y r) (clash : Clash (orgOf MI s i) y r ∨ Clash (orgOf MI s i) r y) :
      StoreFault MI s i r .Conflict
  | ttl {j : Nat} {y : Dns.RR} (inUse : j < (zoneRows MI s).length) (mem : y ∈ zoneRRs MI s j) (same : Dns.SameRRSet y r)
      (other : y.ttlRaw ≠ r.ttlRaw) : StoreFault MI s i r .Ttl

/-- `held` found no copy of the record, so it is not one of the RRs of the zone. A record that is no RR has no copy either. -/
theorem not_held (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGoodW MI w config s) (inUse : zone.val < (zoneRows MI s).length)
    (valid : n.Valid) (wire : wireOf x.val = n.flat) (new : responder.store.Server.held MI s zone x kind data = ok false) {r : Dns.RR}
    (is : Stands (clOf MI s zone.val) n kind ttl (wireOf data.val) r)
    (reads : RecordRR (clOf MI s zone.val) n kind ttl (wireOf data.val) r ∨ r.rdata = .txt []) {y : Dns.RR} (mem : y ∈ zoneRRs MI s zone.val) :
    ¬ Dns.SameRR y r := by
  obtain ⟨j, inside, inZone, row⟩ := (mem_zoneRRs MI s _ y).mp mem
  rcases reads with read | none
  · have fits := read.fits
    rw [clOf_eq MI s inUse, fin16_val] at fits
    exact held_false MI hlaw good zone x kind data n valid wire r (is.owner ▸ eqv_refl _) is.type _ fits read.flat (fun _ => rfl) new
      j inside y row (UScalar.eq_of_val_eq inZone)
  · -- an RR that is held has at least one text in a TXT record
    intro same
    obtain ⟨y', ok⟩ := good.rows _ (List.getElem_mem inside)
    obtain rfl := Option.some.inj (ok.rr.symm.trans row)
    have fits := rowOk_fits ok good.sizes.octets
    have empty := same.2
    rw [none] at empty
    cases data : y'.rdata <;> simp only [data, Dns.RData.canon, reduceCtorEq, Dns.RData.txt.injEq] at empty
    subst empty
    rw [data] at fits
    revert fits
    cases Dns.rdataFormat _ _ <;> simp [Dns.Wire.RData.Fits]

/-- `ttl_ok` refuses a record only if a row of its RRset has another TTL. -/
theorem ttl_ok_refused (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGoodW MI w config s) {zr : responder.ZoneRow}
    (cls : clOf MI s zone.val = fin16 zr.class) (valid : n.Valid) (wire : wireOf x.val = n.flat) {why : responder.Refusal}
    (run : responder.store.Server.ttl_ok MI s zr.class x kind ttl data = ok (.Err why)) :
    why = .Ttl ∧ ∃ j < (zoneRows MI s).length, ∃ y ∈ zoneRRs MI s j, ∃ r, Stands (clOf MI s zone.val) n kind ttl (wireOf data.val) r ∧
      (RecordRR (clOf MI s zone.val) n kind ttl (wireOf data.val) r ∨ r.rdata = y.rdata) ∧
      Dns.Name.Equiv y.name r.name ∧ y.rclass = r.rclass ∧ y.type = r.type ∧ y.covered = r.covered ∧ y.ttlRaw ≠ r.ttlRaw := by
  obtain ⟨cover, isCover, walk⟩ := (ttl_ok_effect ..).mp run
  obtain ⟨k, hit⟩ | ⟨passed, -⟩ := walk.firstHit
  swap
  · cases passed
  obtain ⟨is, read, cond, octets, owned, covers, same⟩ := hit.answer
  obtain ⟨inside, y, _, row⟩ := owned_by_row MI hlaw good k hit.lt x 0#usize n [] valid (by simpa [wireOf] using wire)
  obtain rfl := DnsEffect.Lib.ok_inj (row.record.symm.trans read)
  obtain rfl := DnsEffect.Lib.ok_inj (row.owned.symm.trans owned)
  obtain ⟨_, octets', view⟩ := octets_ok MI hlaw s
  obtain rfl := DnsEffect.Lib.ok_inj (octets'.symm.trans octets)
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at cond same
  obtain ⟨⟨isClass, isKind⟩, otherTtl⟩ := cond
  obtain ⟨isOwner, rfl⟩ := same
  obtain ⟨type, rclass, ttlRaw⟩ := rrOf_fields row.row.rr
  obtain ⟨j, _⟩ := zone_of_row MI good inside
  obtain ⟨r, stands, reads⟩ := exists_stands (clOf MI s zone.val) n kind ttl (wireOf data.val) y.rdata
  rw [isKind] at type covers
  have sameType : y.type = r.type := type.trans stands.type.symm
  refine ⟨by simpa using is, _, j, y, (mem_zoneRRs MI s _ y).mpr ⟨_, inside, rfl, row.row.rr⟩, r, stands, reads, stands.owner ▸ row.equiv.mp isOwner,
    by rw [rclass, isClass, stands.rclass, cls], sameType, ?_, ?_⟩
  · rcases reads with read | same
    · have fits := rowOk_fits row.row good.sizes.octets
      have fits' := read.fits
      rw [isKind, isClass] at fits
      rw [cls, fin16_val] at fits'
      exact (covered_iff type read.type fits fits' (view ▸ at_of_slice row.row.flat) (atY := 0#usize)
        (by rw [read.flat]; exact Dns.Wire.at_whole _)).mp (covers.trans isCover.symm)
    · rw [Dns.RR.covered, Dns.RR.covered, sameType, same]
  · rw [ttlRaw, stands.ttlRaw]
    exact fun same => otherTtl (UScalar.eq_of_val_eq (congrArg Fin.val same))

/-- `record_ok` refuses a record that no zone can hold, or for a fault. The record is one that `cut_partner` placed. -/
theorem record_ok_refused (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGoodW MI w config s) (cuts : Cuts MI s)
    (inUse : zone.val < (zoneRows MI s).length) (valid : n.Valid) (wire : wireOf x.val = n.flat) {pair : Option Usize}
    (partner : responder.store.Server.cut_partner MI s zone x kind = ok (.Ok pair)) {why : responder.Refusal}
    (run : responder.store.Server.record_ok MI s zone x kind ttl data = ok (.Err why)) :
    why = .Data ∧ ¬ Readable (clOf MI s zone.val) n kind ttl (wireOf data.val) ∨
      ∃ r, Stands (clOf MI s zone.val) n kind ttl (wireOf data.val) r ∧ StoreFault MI s zone.val r why := by
  have base := base_of MI good
  have here : (x.val.drop (0#usize).val).map (fun c : U8 => UInt8.ofBitVec c.bv) = n.flat ++ [] := by simpa [wireOf] using wire
  obtain ⟨zr, view⟩ := zone_origin MI hlaw good zone inUse
  have placed {z : responder.ZoneRow} {below : Bool} (place : DnsEffect.Responder.Store.RecordOk.Place MI s zone x z below) :
      z = zr ∧ (below = true ↔ Dns.Name.AtOrBelow n (orgOf MI s zone.val)) := by
    obtain ⟨read, octets, test⟩ := place
    obtain rfl := DnsEffect.Lib.ok_inj (view.read.symm.trans read)
    obtain ⟨_, octets', isOctets⟩ := octets_ok MI hlaw s
    obtain rfl := DnsEffect.Lib.ok_inj (octets'.symm.trans octets)
    obtain ⟨_, run, is⟩ := DnsEngineNames.zones_below_rfc x _ 0#usize _ n _ _ _ valid view.origin.1 here (drop_of_nameAt _ isOctets view.origin)
    obtain rfl := DnsEffect.Lib.ok_inj (run.symm.trans test)
    exact ⟨rfl, is⟩
  obtain ⟨r, stands, reads⟩ := exists_stands (clOf MI s zone.val) n kind ttl (wireOf data.val) (.txt [])
  cases (record_ok_effect ..).mp run with
  | data storable bad =>
    refine .inl ⟨rfl, fun is => ?_⟩
    obtain rfl := DnsEffect.Lib.ok_inj ((storable_eq kind).symm.trans storable)
    obtain ⟨zero, opt, tkey, tsig, qtype⟩ := is.type
    have notSoa := is.notSoa
    have small := is.ttl
    simp [DnsEffect.Responder.Store.storableB, DnsEffect.Responder.Store.SOA_eq, zero, opt, tkey, tsig, notSoa] at bad
    scalar_tac
  | outside _ place =>
    refine .inr ⟨r, stands, .outside (.notIn fun ⟨_, there⟩ => ?_)⟩
    have below := there.elim (·.2.1) (·.2.1.1)
    exact absurd ((placed place).2.mpr (stands.owner ▸ below)) (by simp)
  | blocked _ _ isBlocked =>
    obtain ⟨_, run, clear⟩ := is_blocked_spec MI hlaw good x 0#usize n [] valid here
    obtain rfl := DnsEffect.Lib.ok_inj (run.symm.trans isBlocked)
    have found := mt clear.mpr (by simp)
    simp only [not_forall, not_not] at found
    obtain ⟨row, mem, m, named, below⟩ := found
    exact .inr ⟨r, stands, .blocked ((mem_blockedNames MI good).mpr ⟨row, mem, named⟩) (stands.owner ▸ below)⟩
  | rules _ _ _ rules =>
    cases rules with
    | new new rules =>
      obtain ⟨rfl, y, mem, clash⟩ := rules_ok_refused hlaw good (r := r) (stands.owner ▸ valid) (stands.owner ▸ wire) stands.type rules
        (orgOf MI s zone.val)
      exact .inr ⟨r, stands, .conflict mem (not_held hlaw good inUse valid wire new stands reads mem) clash⟩
  | ttl _ place _ rules refused =>
    obtain ⟨rfl, below⟩ := placed place
    obtain ⟨rfl, j, inUse', y, mem, r, stands, reads, owner, rclass, type, covered, other⟩ := ttl_ok_refused hlaw good view.cls valid wire refused
    refine .inr ⟨r, stands, .ttl inUse' mem (sameRRSet_iff.mpr { owner, rclass, type, covered, nxt := fun isNxt => ?_ }) other⟩
    rcases reads with read | same
    swap
    · exact same.symm
    -- an NXT record is in one zone, which has no other at that name
    have isKind : kind.val = 30 := by rw [← isNxt, type, stands.type, fin16_val]
    have notNs : kind ≠ responder.store.NS := fun is => by rw [is, NS_val] at isKind; cases isKind
    have notDs : kind ≠ responder.store.DS := fun is => by rw [is, DS_val] at isKind; cases isKind
    have one : j = zone.val := by
      have out := cut_partner_ok MI hlaw good zone (zoneRows_length MI good ▸ inUse) x kind n valid wire pair partner
      cases pair with
      | some => exact (notNs out.kind_ns).elim
      | none =>
        have lowest := (out.resolve_right fun is => notDs is.1).1
        by_contra ne
        obtain ⟨sameClass, there⟩ := isIn base cuts.share.owned inUse' mem
        have sameClass := sameClass.symm.trans (rclass.trans stands.rclass)
        rw [stands.owner] at owner
        obtain ⟨-, above, low⟩ := there.resolve_right fun is => by simp [isNxt, Dns.RRType.ns] at is
        exact base.distinct _ _ inUse' inUse ne sameClass (lowest j inUse' sameClass (below_congr owner (eqv_refl _) above)
          (low _ (apexes_mem.mpr ⟨_, inUse, rfl⟩) sameClass.symm (below_congr (eqv_symm owner) (eqv_refl _) (below.mp rfl))))
    subst one
    cases rules with
    | held held =>
      obtain ⟨r', read', z, mem', copy⟩ := held_copy MI hlaw good zone x kind ttl data n valid wire
        (fun is => by rw [is, SOA_val] at isKind; cases isKind) held
      obtain rfl := read.unique read'
      have set_ := sameRRSet_iff.mp copy.1
      have unique := (good.zones _ (zoneOf_mem MI s _ inUse)).structure_sans.nxt_unique
      exact (unique y mem isNxt z mem' ⟨eqv_trans owner (eqv_symm set_.owner), rclass.trans set_.rclass.symm, type.trans set_.type.symm⟩).trans
        (set_.nxt (set_.type ▸ type ▸ isNxt))
    | new _ rules =>
      have rules := newRR_of_rules MI zone n kind (rules_ok_spec MI hlaw good zone x kind n valid wire rules) (by omega) r stands.owner stands.type
      exact (rules.nxt (type ▸ isNxt) y mem isNxt owner).elim

end DnsLoaded
