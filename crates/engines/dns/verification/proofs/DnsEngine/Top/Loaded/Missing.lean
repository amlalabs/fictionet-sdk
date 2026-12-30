import DnsEngine.Top.Loaded.Holds
import DnsEngine.Lemmas.Responder.Writes.Missing

/-! # A name that is reported missing was not loaded -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {most : Nat} {zone : responder.store.Zone} {handle : Usize}
  {loads : List records.Record} {s s' : responder.Server M Z R B O S X}

/-- The server serves the zone that was loaded, and no other. -/
theorem Holds.only_zone (held : Holds MI most zone handle loads s) {served : Dns.Zone × Fin (2 ^ 16) × List Dns.RR}
    (mem : served ∈ (dataOf MI s).zones) :
    served.1.origin = nameOf zone.origin ∧ served.2.1 = fin16 zone.class ∧ served.2.2 = zoneRRs MI s 0 := by
  obtain ⟨⟨row, i⟩, isRow, rfl⟩ := List.mem_map.mp mem
  have isRow := List.mem_zipIdx_iff_getElem?.mp isRow
  obtain ⟨here, _⟩ := List.getElem?_eq_some_iff.mp isRow
  obtain rfl : i = 0 := by have := held.one; omega
  exact ⟨by rw [← held.origin, orgOf, isRow], by rw [← held.cls, clOf, isRow]; rfl, rfl⟩

/-- Every RR that the server holds is one of the zone. -/
theorem Holds.held_in_zone (held : Holds MI most zone handle loads s) {r : Dns.RR} (mem : r ∈ (dataOf MI s).held) : r ∈ zoneRRs MI s 0 := by
  obtain ⟨_, good⟩ := held.good
  obtain ⟨row, isRow, read⟩ := List.mem_filterMap.mp mem
  obtain ⟨_, rowOk⟩ := good.rows row isRow
  obtain ⟨_, isZone, _⟩ := Option.map_eq_some_iff.mp rowOk.zone
  obtain ⟨here, _⟩ := List.getElem?_eq_some_iff.mp isZone
  rw [held.one] at here
  exact List.mem_filterMap.mpr ⟨row, List.mem_filter.mpr ⟨isRow, decide_eq_true (by omega)⟩, read⟩

/-- A CNAME of an answer, made from the RRs that the server holds, points to a target that was loaded, or below it. -/
theorem Holds.alias_loaded (held : Holds MI most zone handle loads s) {x : Dns.RR} {target : Dns.Name}
    (fromZones : DnsResponderLookupBuilt.FromZones (dataOf MI s).held x) (type : x.type.val = Dns.RRType.cname) (rdata : x.rdata = .cname target) :
    ∃ record ∈ loads, ∃ loaded, aliasTarget record.data = some loaded ∧ Dns.Name.AtOrBelow target loaded := by
  have load {r : Dns.RR} {loaded : Dns.Name} (mem : r ∈ (dataOf MI s).held) (isAlias : AliasTo r loaded)
      (below : Dns.Name.AtOrBelow target loaded) :
      ∃ record ∈ loads, ∃ loaded, aliasTarget record.data = some loaded ∧ Dns.Name.AtOrBelow target loaded := by
    obtain ⟨record, isGiven, same⟩ := held.aliases r (held.held_in_zone mem) loaded isAlias
    exact ⟨record, isGiven, loaded, same, below⟩
  rcases fromZones with ⟨r, mem, same⟩ | ⟨r, _, soa, _, same⟩ | ⟨r, mem, dname, _, _, _, n, loaded, isTarget, _, isLoaded, below⟩
  · rw [same] at type rdata
    exact load mem (.cname type rdata) (below_refl _)
  · rw [same] at type
    rw [soa] at type
    cases type
  · rw [rdata, Dns.RData.cname.injEq] at isTarget
    exact load mem (.dname dname isLoaded) (isTarget ▸ below)

/-- A name that is reported missing was not loaded, and the query asked for it, by its own name or through an alias. -/
theorem missing_lacks (hlaw : DnsResponderArena.MemoryLawful MI) (held : Holds MI most zone handle loads s)
    {query out out' : Slice U8} {ask : responder.Ask} {missing : names.Name} (short : query.length + 65600 ≤ Usize.max)
    (run : responder.resolve.Server.answer MI s .Tcp query out ask = ok (.Missing missing, s', out')) :
    ask = .Missing ∧ Lacks zone loads (wireOf query.val) (nameOf missing) := by
  obtain ⟨_, good⟩ := held.good
  obtain ⟨message, question, answer, n, decoded, one, named, missed⟩ := DnsResponderWrites.answer_missed hlaw good short run
  obtain ⟨served, isZone, contains, absent⟩ := missed.absent
  obtain ⟨origin, cls, rrs⟩ := held.only_zone isZone
  have notHeld {r : Dns.RR} (mem : r ∈ zoneRRs MI s 0) (below : Dns.Name.AtOrBelow r.name n) : False :=
    absent ⟨r, rrs ▸ mem, cls ▸ (held.in_zone mem).1, origin ▸ (held.in_zone mem).2, below⟩
  rw [nameOf_eq named]
  refine ⟨missed.asks, origin ▸ contains.1, fun atOrigin => ?_, fun record isGiven below => ?_, message, decoded, question, by simp [one], ?_⟩
  · obtain ⟨r, mem, apex, _⟩ := ((zoneStructure_iff _ _ _).mp (good.zones _ isZone).zone_structure).1
    exact notHeld (rrs ▸ mem) (below_of_eqv (eqv_trans apex (origin ▸ eqv_symm atOrigin)))
  · obtain ⟨r, mem, same⟩ := held.owners record isGiven
    exact notHeld mem (below_congr (eqv_symm same) (eqv_refl _) below)
  · cases missed.reached with
    | question same => exact .inl same
    | cname _ _ x via =>
      obtain ⟨target, isTarget, same⟩ := via.target
      obtain ⟨record, isGiven, loaded, isLoaded, below⟩ := held.alias_loaded (missed.rows x via.mem) via.kind isTarget
      exact .inr ⟨record, isGiven, loaded, isLoaded, below_congr same (eqv_refl _) below⟩

end DnsLoaded
