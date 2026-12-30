import DnsEngine.Effect.Responder.Store.DelegationOk
import DnsEngine.Effect.Responder.Store.DnameAtCut
import DnsEngine.Lemmas.Responder.Lookup.Usable
import DnsEngine.Top.Loaded.Refused

/-! # The server refuses a record that rules out another

`rules_ok` and `delegation_ok` read the zone of a new record. They refuse the record exactly when the zone has an RR that cannot be there with
it (`Clash`), or when the record is a DS record and the zone has no cut at its owner. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore
open DnsResponderStoreShare (StrictlyBelow.congr)
open DnsEffect.Responder.Store (rules_ok_effect delegation_ok_effect dname_at_cut_effect)

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {w : Option Nat}
  {s : responder.Server M Z R B O S X} {zone : Usize} {x : Slice U8} {kind : U16} {r : Dns.RR} {origin : Dns.Name}

/-- Row `j` is an RR of its zone, with its TYPE. -/
theorem row_mem {j : Nat} (inUse : j < (DnsResponderRun.recordRows MI s).length) {y : Dns.RR}
    (reads : rrOf (octetsOf MI s) (DnsResponderRun.recordRows MI s)[j] = some y)
    (inZone : (DnsResponderRun.recordRows MI s)[j].zone = zone) :
    y ∈ zoneRRs MI s zone.val ∧ y.type.val = (DnsResponderRun.recordRows MI s)[j].kind.val :=
  ⟨(mem_zoneRRs MI s _ y).mpr ⟨j, inUse, by rw [inZone], reads⟩, by rw [(rrOf_fields reads).1, fin16_val]⟩

/-- `first_at` looks for an RR of the zone with this owner and TYPE. -/
theorem first_at_rrs (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGoodW MI w config s) (valid : r.name.Valid)
    (wire : wireOf x.val = r.name.flat) (other : U16) : ∃ found, responder.store.Server.first_at MI s zone x 0#usize (some other) = ok found ∧
      (found = none ↔ ∀ y ∈ zoneRRs MI s zone.val, y.type.val = other.val → ¬ Dns.Name.Equiv y.name r.name) := by
  obtain ⟨found, run, none_iff⟩ := not_atIn_of_first MI hlaw good zone x other r.name valid wire
  refine ⟨found, run, none_iff.trans ⟨fun none y mem type owner => none ?_, ?_⟩⟩
  · obtain ⟨j, inUse, inZone, reads⟩ := (mem_zoneRRs MI s _ y).mp mem
    refine ⟨j, y, inUse, reads, UScalar.eq_of_val_eq inZone, UScalar.eq_of_val_eq ?_, owner⟩
    rw [← type, (rrOf_fields reads).1, fin16_val]
  · rintro none ⟨j, y, inUse, reads, inZone, rfl, owner⟩
    have ⟨mem, type⟩ := row_mem inUse reads inZone
    exact none y mem type owner

/-- A record that no RR of the zone rules out passes `rules_ok`. -/
theorem rules_ok_takes (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGoodW MI w config s) (valid : r.name.Valid)
    (wire : wireOf x.val = r.name.flat) (type : r.type = fin16 kind)
    (clear : ∀ y ∈ zoneRRs MI s zone.val, ¬ Clash origin y r ∧ ¬ Clash origin r y) :
    responder.store.Server.rules_ok MI s zone x kind = ok (.Ok ()) := by
  have isType {other : U16} (is : kind = other) : r.type.val = other.val := by rw [type, fin16_val, is]
  have first {other : U16} (no : ∀ y ∈ zoneRRs MI s zone.val, y.type.val = other.val → ¬ Dns.Name.Equiv y.name r.name) :
      responder.store.Server.first_at MI s zone x 0#usize (some other) = ok none := by
    obtain ⟨_, run, none_iff⟩ := first_at_rrs hlaw good valid wire other
    exact none_iff.mpr no ▸ run
  refine (rules_ok_effect ..).mpr (.pass ?_ ?_ ?_ ?_)
  · obtain ⟨_, run, none_iff⟩ := dname_above_spec MI hlaw good zone x 0#usize r.name [] valid (by simpa [wireOf] using wire)
    refine none_iff.mpr (fun j inUse y reads inZone isDname below => ?_) ▸ run
    have ⟨mem, isType⟩ := row_mem inUse reads inZone
    exact (clear y mem).1 (.belowDname (by rw [isType, isDname, DNAME_val]) below)
  · by_cases isDname : kind = responder.store.DNAME
    swap
    · exact .notDname isDname
    have isDname' := (isType isDname).trans DNAME_val
    refine .clear isDname (first fun y mem type owner => (clear y mem).2 (.dname isDname' (type.trans DNAME_val) owner)) ?_
    obtain ⟨_, run, none_iff⟩ := below_owner_spec MI hlaw good zone x r.name valid wire
    refine none_iff.mpr (fun j inUse y reads inZone below => ?_) ▸ run
    exact (clear y (row_mem inUse reads inZone).1).2 (.belowDname isDname' below)
  · by_cases isCname : kind = responder.store.CNAME
    · have isCname' := (isType isCname).trans CNAME_val
      refine .alone isCname ?_ (first fun y mem type owner => (clear y mem).2 (.cname isCname' owner (by rw [type, CNAME_val]; decide)))
      obtain ⟨_, run, none_iff⟩ := other_than_cname_spec MI hlaw good zone x r.name valid wire
      refine none_iff.mpr (fun j inUse y reads inZone beside _ owner => ?_) ▸ run
      have ⟨mem, type⟩ := row_mem inUse reads inZone
      exact (clear y mem).2 (.cname isCname' owner (type ▸ beside))
    · by_cases beside : Beside kind.val
      · exact .beside isCname (by rw [DnsResponderStore.beside_cname_eq, decide_eq_true beside])
      · refine .free isCname (by rw [DnsResponderStore.beside_cname_eq, decide_eq_false beside]) (first fun y mem type owner => ?_)
        exact (clear y mem).1 (.cname (type.trans CNAME_val) (eqv_symm owner) (by rwa [isType rfl]))
  · by_cases isNxt : kind = responder.store.NXT
    · exact .clear isNxt (first fun y mem type owner => (clear y mem).2 (.nxt ((isType isNxt).trans NXT_val) (type.trans NXT_val) owner))
    · exact .notNxt isNxt

/-- `rules_ok` refuses a record only if an RR of the zone rules it out. -/
theorem rules_ok_refused (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGoodW MI w config s) (valid : r.name.Valid)
    (wire : wireOf x.val = r.name.flat) (type : r.type = fin16 kind) {why : responder.Refusal}
    (run : responder.store.Server.rules_ok MI s zone x kind = ok (.Err why)) (origin : Dns.Name) :
    why = .Conflict ∧ ∃ y ∈ zoneRRs MI s zone.val, Clash origin y r ∨ Clash origin r y := by
  constructor
  · cases (rules_ok_effect ..).mp run <;> rfl
  · by_contra none
    simp only [not_exists, not_and, not_or] at none
    cases DnsEffect.Lib.ok_inj (run.symm.trans (rules_ok_takes hlaw good valid wire type none))

/-- What `delegation_ok` answers for the record `r` of a zone with the RRs `rrs` and the cuts `cuts`. -/
inductive Delegation (origin : Dns.Name) (cuts : List Dns.Name) (rrs : List Dns.RR) (r : Dns.RR) : core.result.Result Unit responder.Refusal → Prop
  | clash {y : Dns.RR} (mem : y ∈ rrs) (clash : Clash origin y r ∨ Clash origin r y) (other : y.type ≠ r.type) :
      Delegation origin cuts rrs r (.Err .Conflict)
  | noCut (isDs : r.type.val = 43) (none : ∀ cut ∈ cuts, ¬ Dns.Name.Equiv r.name cut) : Delegation origin cuts rrs r (.Err .Outside)
  | taken (noDname : Below r.name origin → ∀ y ∈ rrs, Dns.Name.Equiv y.name r.name →
        ¬ (r.type.val = Dns.RRType.ns ∧ y.type.val = 39) ∧ ¬ (r.type.val = 39 ∧ y.type.val = Dns.RRType.ns)) :
      Delegation origin cuts rrs r (.Ok ())

theorem delegation_ok_answer (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGoodW MI w config s)
    (inUse : zone.val < (zoneRows MI s).length) (valid : r.name.Valid) (wire : wireOf x.val = r.name.flat) (type : r.type = fin16 kind)
    {result : core.result.Result Unit responder.Refusal} (run : responder.store.Server.delegation_ok MI s zone x kind = ok result) :
    Delegation (orgOf MI s zone.val) (cutsAt MI s zone.val) (zoneRRs MI s zone.val) r result := by
  have isType : r.type.val = kind.val := by rw [type, fin16_val]
  have here : (x.val.drop (0#usize).val).map (fun c : U8 => UInt8.ofBitVec c.bv) = r.name.flat ++ [] := by simpa [wireOf] using wire
  obtain ⟨zr, view⟩ := zone_origin MI hlaw good zone inUse
  obtain ⟨oc, octets, isOctets⟩ := octets_ok MI hlaw s
  obtain ⟨strict, strictRun, isBelow⟩ := DnsResponderNames.strictly_below_rfc x oc 0#usize zr.origin r.name _ _ _ valid view.origin.1 here
    (drop_of_nameAt oc isOctets view.origin)
  -- a DNAME record and a cut at one owner
  have dname {b : Bool} (run : responder.store.Server.dname_at_cut MI s zone x kind = ok b) : b = true ↔ Below r.name (orgOf MI s zone.val) ∧
      ∃ y ∈ zoneRRs MI s zone.val, Dns.Name.Equiv y.name r.name ∧
        (r.type.val = Dns.RRType.ns ∧ y.type.val = 39 ∨ r.type.val = 39 ∧ y.type.val = Dns.RRType.ns) := by
    cases (dname_at_cut_effect ..).mp run with
    | free notNs notDname =>
      refine ⟨nofun, fun ⟨_, _, _, _, pair⟩ => ?_⟩
      rcases pair with ⟨is, -⟩ | ⟨is, -⟩
      · exact (notNs (UScalar.eq_of_val_eq (isType.symm.trans (is.trans NS_val.symm)))).elim
      · exact (notDname (UScalar.eq_of_val_eq (isType.symm.trans (is.trans DNAME_val.symm)))).elim
    | @asked other _ _ _ _ pair read octets' below first =>
      obtain rfl := ok.injEq .. |>.mp (view.read.symm.trans read)
      obtain rfl := ok.injEq .. |>.mp (octets.symm.trans octets')
      obtain rfl := ok.injEq .. |>.mp (strictRun.symm.trans below)
      obtain ⟨_, first', none_iff⟩ := first_at_rrs hlaw good valid wire other
      obtain rfl := ok.injEq .. |>.mp (first'.symm.trans first)
      rw [Bool.and_eq_true, isBelow, Option.isSome_iff_ne_none, ne_eq, none_iff]
      refine and_congr_right fun _ => ?_
      simp only [not_forall, not_not]
      have types {y : Dns.RR} : y.type.val = other.val ↔
          (r.type.val = Dns.RRType.ns ∧ y.type.val = 39 ∨ r.type.val = 39 ∧ y.type.val = Dns.RRType.ns) := by
        rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [isType, NS_val, DNAME_val, Dns.RRType.ns]
      simp only [types, exists_prop]
      exact exists_congr fun _ => and_congr_right fun _ => and_comm
  have isCut {b : Bool} (run : responder.store.Server.is_cut MI s zone x 0#usize = ok b) :
      b = true ↔ ∃ cut ∈ cutsAt MI s zone.val, Dns.Name.Equiv r.name cut := by
    rw [cutsAt_eq MI s inUse]; exact DnsResponderLookupSets.is_cut_rfc MI hlaw good zone inUse x 0#usize r.name [] valid here run
  have clear (alone : responder.store.Server.dname_at_cut MI s zone x kind = ok false) :
      Delegation (orgOf MI s zone.val) (cutsAt MI s zone.val) (zoneRRs MI s zone.val) r (.Ok ()) :=
    .taken fun below y mem owner => not_or.mp fun pair => Bool.false_ne_true ((dname alone).mpr ⟨below, y, mem, owner, pair⟩)
  cases (delegation_ok_effect ..).mp run with
  | dnameConflict both =>
    obtain ⟨below, y, mem, owner, ⟨isNs, isDname⟩ | ⟨isDname, isNs⟩⟩ := (dname both).mp rfl
    · exact .clash mem (.inr (.dnameAtCut isNs below isDname owner)) fun same => by rw [same, isNs] at isDname; cases isDname
    · exact .clash mem (.inl (.dnameAtCut isNs (StrictlyBelow.congr (eqv_symm owner) below)
        isDname (eqv_symm owner))) fun same => by rw [same, isDname] at isNs; cases isNs
  | dsOutside alone cut refused =>
    obtain ⟨isDs, notCut⟩ : kind = responder.store.DS ∧ _ := by simpa using refused
    exact .noCut (by rw [isType, isDs, DS_val]) fun c mem same => absurd ((isCut cut).mpr ⟨c, mem, same⟩) (by simp [notCut])
  | @nsConflict _ strict' ds alone cut dsOk isNs ns conflict =>
    obtain ⟨rfl, rfl⟩ : strict' = true ∧ ds = true := by simpa using conflict
    cases ns with
    | mk read octets' below dsBelow =>
    obtain rfl := ok.injEq .. |>.mp (view.read.symm.trans read)
    obtain rfl := ok.injEq .. |>.mp (octets.symm.trans octets')
    obtain rfl := ok.injEq .. |>.mp (strictRun.symm.trans below)
    obtain ⟨_, run, none_iff⟩ := ds_below_spec MI hlaw good zone x r.name valid wire
    obtain rfl := ok.injEq .. |>.mp (run.symm.trans dsBelow)
    have found := mt none_iff.mpr (by simp)
    simp only [not_forall, not_not] at found
    obtain ⟨j, inUse', y, reads, inZone, isDs, lower⟩ := found
    have ⟨mem, type⟩ := row_mem inUse' reads inZone
    have isDs' : y.type.val = 43 := by rw [type, isDs, DS_val]
    have isNs' : r.type.val = Dns.RRType.ns := by rw [isType, isNs, NS_val]; rfl
    exact .clash mem (.inr (.dsBelowCut isNs' (isBelow.mp rfl) isDs' lower)) fun same => by rw [same, isNs'] at isDs'; cases isDs'
  | nsOk alone => exact clear alone
  | other alone => exact clear alone

end DnsLoaded
