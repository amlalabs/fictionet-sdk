import DnsEngine.Top.Loaded.ClashFree
import DnsEngine.Top.Loaded.Passed
import DnsEngine.Top.Loaded.Room
import DnsEngine.Top.Loaded.ZoneAt

/-! # A load that the server accepts has no fault

What the server holds after the load keeps every rule, and the load is in it. So a fault of the load, which speaks of what the server held before
it, would break a rule. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore
open DnsResponderLookupExact (canon_length)
open DnsResponderLookupSets (sameRRSet_trans sameRR_symm sameRR_trans)
open DnsResponderStoreShare (StrictlyBelow.congr below_anti below_eqv)
open DnsEffect.Responder.Store (dataOctets add_zone_effect)

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {limits : responder.Limits} {udp : Nat} {loads : Loads}
  {s s' : responder.Server M Z R B O S X} {handle : Usize}

/-- An RR of a set is in the zones that another RR of the set is in. -/
theorem IsIn.congr {zones : List Apex} {z : Apex} {a b : Dns.RR} (same : Dns.SameRRSet a b) (there : IsIn zones z a) : IsIn zones z b := by
  obtain ⟨owner, rclass, type, -⟩ := sameRRSet_iff.mp same
  have under : Dns.Name.AtOrBelow a.name = Dns.Name.AtOrBelow b.name := by
    unfold Dns.Name.AtOrBelow; rw [show Dns.Name.canon a.name = _ from owner]
  have below : Below a.name = Below b.name := by
    unfold Below; rw [under]; unfold Dns.Name.Equiv; rw [show Dns.Name.canon a.name = _ from owner]
  simpa only [IsIn, Lowest, rclass, type, under, below] using there

/-- The row of an RR that is held: the RR has a TYPE of a zone, a TTL of 31 bits and not too much data. -/
theorem held_ok {config : responder.Config} (good : StoreGood MI config s) {r : Dns.RR} (mem : r ∈ (dataOf MI s).held) :
    ZoneType r.type.val ∧ r.ttlRaw.val < 2 ^ 31 ∧ (Dns.flatRData r.rdata).length < 2 ^ 16 := by
  obtain ⟨row, mem, reads⟩ := (held_row MI).mp mem
  obtain ⟨_, ok⟩ := good.rows row mem
  obtain rfl := Option.some.inj (ok.rr.symm.trans reads)
  obtain ⟨type, -, ttl⟩ := rrOf_fields reads
  refine ⟨type ▸ (fin16_val _).symm ▸ ok.kind, ttl ▸ ok.ttl, ?_⟩
  rw [← ok.flat]
  have := ok.rdlen
  simp only [Dns.slice, List.length_take, List.length_drop]
  omega

/-- A copy of the RR of a record is held, so the record is one that a zone holds. -/
theorem isRR_of_held {config : responder.Config} (good : StoreGood MI config s) {cls : Fin (2 ^ 16)} {record : records.Record} {x y : Dns.RR}
    (is : RecordRR cls (nameOf record.owner) (typeOf record.data) record.ttl_s (wireOf (dataOctets record.data)) x) (mem : y ∈ (dataOf MI s).held)
    (same : Dns.SameRR y x) (ttl : y.ttlRaw = x.ttlRaw) (notSoa : typeOf record.data ≠ responder.store.SOA)
    (short : ¬ DnsEffect.Responder.Store.LongText record.data) : IsRR cls record := by
  obtain ⟨type, isTtl, length⟩ := held_ok good mem
  rw [(sameRRSet_iff.mp same.1).type, is.type, fin16_val] at type
  rw [ttl, is.ttlRaw] at isTtl
  rw [← canon_length, same.2, canon_length, ← is.flat] at length
  have notSoa : (typeOf record.data).val ≠ 6 := fun is => notSoa (UScalar.eq_of_val_eq (is.trans SOA_val.symm))
  obtain ⟨zero, opt, tkey, tsig, qtype⟩ := type
  exact {
    type := ⟨by simp [zero, opt, tkey, tsig, notSoa], by omega⟩
    ttl := isTtl
    texts := fun texts isTxt text mem => not_lt.mp fun long => short ⟨texts, isTxt, text, mem, long⟩
    short := by simpa [wireOf] using length
    read := ⟨x, is⟩ }

theorem record_accepted (hlaw : DnsResponderArena.MemoryLawful MI) (given : Given (engine MI) limits udp loads s) {record : records.Record}
    (owner : NameOk record.owner) (call : responder.store.Server.add_record MI s handle record = ok (.Ok (), s')) (why : responder.Refusal) :
    ¬ RecordFault loads (dataOf MI s) handle record why := by
  have before := tables hlaw given
  obtain ⟨_, goodS, _⟩ := before.good
  obtain ⟨n, named⟩ := id owner
  obtain ⟨short, passed⟩ := add_record_passed hlaw (goodS.toW MI none) named (kind_typeOf _) call
  obtain ⟨zone, isZone⟩ := before.loaded passed.inUse
  have after := before.add_record hlaw isZone owner call
  obtain ⟨_, good, _⟩ := after.good
  obtain ⟨-, out, -⟩ := add_record_goodW MI hlaw (goodS.toW MI none) handle record named (kind_typeOf _) _ call
  obtain ⟨old, x, y, is, mem, copy⟩ := (out.added rfl).copy
  obtain ⟨x', is', took⟩ := out.took rfl
  obtain rfl := is.unique is'
  obtain ⟨y', mem', copy', ttl⟩ := took.copy
  -- both servers have the zone
  obtain ⟨inUse, org, cls⟩ := before.loaded_at isZone
  obtain ⟨inUse', org', cls'⟩ := after.loaded_at isZone
  have org := org'.symm.trans org
  have cls := cls'.symm.trans cls
  have apexes := after.zones.trans before.zones.symm
  have names : blockedNames MI s' = loads.blocked.map nameOf := (room_left hlaw (.record given isZone owner call)).names
  rw [← nameOf_eq named] at is passed
  have stands {z : Dns.Zone × Fin (2 ^ 16) × List Dns.RR} {r : Dns.RR} (at_ : Named loads (dataOf MI s) handle z)
      (is' : StandsFor z.2.1 record r) : ZoneAt MI s handle.val z ∧ r = x := by
    have at_ := before.named_iff.mp at_
    exact ⟨at_, is'.read x (at_.rclass ▸ is)⟩
  have rules := (zoneRules_iff _ _ _).mp (good.zones _ (zoneOf_mem MI s' _ inUse')) |>.2
  intro fault
  cases fault with
  | noZone none => exact none zone isZone
  | noRR wrong =>
    refine wrong (clOf MI s handle.val) (fun zone isZone => (before.loaded_at isZone).2.2) ?_
    exact isRR_of_held good is mem' copy' ttl passed.notSoa short
  | blocked isBlocked below =>
    exact not_blocked MI (good.toW MI none) (names ▸ List.mem_map_of_mem isBlocked) mem'
      (below_congr (eqv_symm (is.owner ▸ (sameRRSet_iff.mp copy'.1).owner)) (eqv_refl _) below)
  | outside at_ is' out =>
    obtain ⟨at_, rfl⟩ := stands at_ is'
    refine out (IsIn.congr copy.1 ?_)
    rw [← apexes, data_apexes, at_.origin, at_.rclass, ← org, ← cls]
    exact isIn (base_of MI (good.toW MI none)) (Cuts.of_good MI good).share.owned inUse' mem
  | noCut at_ is' isDs none =>
    obtain ⟨at_, rfl⟩ := stands at_ is'
    have set_ := sameRRSet_iff.mp copy.1
    obtain ⟨cut, isCut, atCut⟩ := rules.structure_sans.ds_at_cut y mem (rules.in_zone y mem).1 (set_.type ▸ isDs)
    refine none cut ?_ (eqv_trans (eqv_symm set_.owner) atCut)
    rw [at_.cuts, cutsAt_of MI s inUse]
    rw [← cutsAt_eq MI s' inUse', cutsAt_of MI s' inUse', org] at isCut
    cases out.added rfl with
    | held _ _ _ rows => rwa [rows] at isCut
    | added is'' _ rows =>
      rwa [rows, cutsOf_snoc_of_not_ns _ _ _ (by rw [is''.type, ← is.type, isDs]; decide)] at isCut
  | @notDelegated _ _ r _ at_ is' isNs isInner rclass origin isCut higher none =>
    obtain ⟨at_, rfl⟩ := stands at_ is'
    obtain ⟨k, inner⟩ := zone_at_of_mem isInner
    rw [at_.cuts, cutsAt_of MI s inUse] at isCut
    obtain ⟨_, source⟩ := (cutsOf_source _ _).source _ isCut
    obtain rfl := source.name_eq
    have under := below_trans higher.1 source.below
    have apart (atOrigin : Dns.Name.Equiv r.name (orgOf MI s handle.val)) : False :=
      higher.2 (below_anti higher.1 (below_congr (eqv_refl _) (eqv_symm atOrigin) source.below))
    obtain ⟨pair, partner⟩ := passed.partner
    cases pair with
    | none =>
      rcases partner with ⟨lowest, -⟩ | ⟨isDs, -⟩
      · refine apart (eqv_trans (inner.origin ▸ origin) (lowest k inner.inUse (inner.rclass.symm.trans (rclass.trans at_.rclass)) ?_ ?_))
        · exact below_eqv (is.owner ▸ inner.origin ▸ origin)
        · exact below_congr (inner.origin ▸ origin) (eqv_refl _) under
      · rw [is.type, isDs, fin16_val, DS_val] at isNs
        cases isNs
    | some other =>
      rcases partner.place with ⟨atOrigin, -⟩ | ⟨-, a, held⟩
      · exact apart (is.owner ▸ atOrigin)
      · exact none a (at_.rrs ▸ held.mem) held.ns (is.owner ▸ held.owner)
  | @conflict _ r a at_ is' isOld other clash =>
    obtain ⟨at_, rfl⟩ := stands at_ is'
    rw [at_.rrs] at isOld
    rw [at_.origin] at clash
    have noDname := passed.noDname
    have type : (typeOf record.data).val = y.type.val := by rw [(sameRRSet_iff.mp copy.1).type, is.type, fin16_val]
    have owned := (sameRRSet_iff.mp copy.1).owner
    rw [← is.owner, type] at noDname
    rw [← org, orgOf_eq MI s' inUse'] at clash noDname
    rcases clash with clash | clash
    · rcases clash_only rules (old isOld) mem (clash.congr (sameRR_refl a) (sameRR_symm copy)) with same | ⟨isNs, cut, isDname, owner⟩
      · exact other (sameRR_trans same copy)
      · have same := eqv_trans (eqv_symm owner) owned
        exact (noDname (StrictlyBelow.congr same cut) a isOld same).2 ⟨isDname, isNs⟩
    · rcases clash_only rules mem (old isOld) (clash.congr (sameRR_symm copy) (sameRR_refl a)) with same | ⟨isNs, cut, isDname, owner⟩
      · exact other (sameRR_trans (sameRR_symm same) copy)
      · exact (noDname (StrictlyBelow.congr owned cut) a isOld (eqv_trans owner owned)).1 ⟨isNs, isDname⟩
  | @ttl _ r a at_ is' isOld same other =>
    obtain ⟨at_, rfl⟩ := stands at_ is'
    exact other ((good.ttls a (took.old isOld) y' mem' (sameRRSet_trans same (sameRRSet_symm copy'.1))).trans ttl)

theorem zone_accepted (hlaw : DnsResponderArena.MemoryLawful MI) (given : Given (engine MI) limits udp loads s) {zone : responder.store.Zone}
    (origin : NameOk zone.origin) {handle : Usize} (call : responder.store.Server.add_zone MI s zone = ok (.Ok handle, s'))
    (why : responder.Refusal) : ¬ ZoneFault loads (dataOf MI s) zone why := by
  obtain ⟨_, goodS, _⟩ := (tables hlaw given).good
  have base := base_of MI (goodS.toW MI none)
  obtain ⟨on, named⟩ := id origin
  obtain ⟨outer, placed⟩ : ∃ outer, PlacedZone MI s on zone.class zone.soa_ttl_s outer := by
    cases (add_zone_effect ..).mp call with
    | added placed => exact ⟨_, placed_zone MI hlaw goodS named.1 named.2 placed⟩
  have out := add_zone_out MI hlaw goodS named call
  have good := out.good
  obtain ⟨x, y, _, isSoa, tookSoa, isNs, tookNs⟩ := (out.added _ rfl).2.held
  obtain ⟨y', mem', copy, ttl⟩ := tookNs.copy
  have set_ := sameRRSet_iff.mp copy.1
  have names : blockedNames MI s' = loads.blocked.map nameOf := (room_left hlaw (.zone given origin call)).names
  rw [← nameOf_eq named] at isSoa isNs placed
  have type : y.type.val = Dns.RRType.ns := by rw [isNs.type, fin16_val, NS_val]; rfl
  intro fault
  cases fault with
  | noZone wrong =>
    have isTtl := (held_ok good mem').2.1
    rw [ttl, isNs.ttlRaw] at isTtl
    exact wrong {
      rclass := placed.rclass
      soaTtl := placed.ttl
      serverTtl := isTtl
      soa := ⟨x, by rwa [show responder.store.SOA = 6#u16 from UScalar.eq_of_val_eq SOA_val] at isSoa⟩
      nameServer := ⟨y, by rwa [show responder.store.NS = 2#u16 from UScalar.eq_of_val_eq NS_val] at isNs⟩ }
  | blocked isBlocked below =>
    exact not_blocked MI (good.toW MI none) (names ▸ List.mem_map_of_mem isBlocked) mem'
      (below_congr (eqv_symm (isNs.owner ▸ set_.owner)) (eqv_refl _) below)
  | twice mem rclass same =>
    obtain ⟨k, at_⟩ := zone_at_of_mem mem
    exact placed.place.fresh k at_.inUse (at_.rclass.symm.trans rclass) (at_.origin ▸ eqv_symm same)
  | notDelegated mem rclass above none =>
    obtain ⟨k, at_⟩ := zone_at_of_mem mem
    obtain ⟨cut, isCut, below⟩ := placed.place.delegated k at_.inUse (at_.rclass.symm.trans rclass) (at_.origin ▸ above.1.1)
    exact none cut (at_.cuts ▸ isCut) below
  | taken mem rclass above inZone below notNs notDs =>
    obtain ⟨k, at_⟩ := zone_at_of_mem mem
    rw [at_.rrs] at inZone
    obtain ⟨kind, same⟩ | ⟨isNs, -⟩ := placed.place.outer k at_.inUse _ inZone
      ((base.inZone k at_.inUse _ inZone).1.trans (at_.rclass.symm.trans rclass)) below (at_.origin ▸ above)
    · exact notDs ⟨kind.resolve_left notNs, same⟩
    · exact notNs isNs
  | ttl mem rclass isNs' owner other =>
    have same := DnsResponderStoreShare.sameSet_ns isNs' (set_.type ▸ type) (eqv_trans owner (eqv_symm (isNs.owner ▸ set_.owner)))
      (rclass.trans (isNs.rclass.symm.trans set_.rclass.symm))
    exact other ((good.ttls _ (tookNs.old (tookSoa.old mem)) y' mem' same).trans (ttl.trans isNs.ttlRaw))

end DnsLoaded
