import DnsEngine.Lemmas.Responder.Writes.Missing
import DnsEngine.Top.Loaded.Alias
import DnsEngine.Top.Loaded.ZoneAt

/-! # A name that is reported missing was not loaded

The server looks in one zone. If another zone of the class has something at the name or below it, then so has this one (`held_here`): the NS
records of a cut, or its own SOA record. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderStoreShare
open DnsEffect.Responder.Store (dataOctets)

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {udp : Nat} {loads : Loads} {s s' : responder.Server M Z R B O S X}

/-- The name `n` is in the zone `i`, above its cuts. If a zone of the class holds an RR at `n` or below it, then the zone `i` holds one too. -/
theorem held_here {config : responder.Config} (good : StoreGood MI config s) {i j : Nat} (inUse : i < (zoneRows MI s).length)
    (inUse' : j < (zoneRows MI s).length) (cls : clOf MI s j = clOf MI s i) {n : Dns.Name} (inside : Dns.Name.AtOrBelow n (orgOf MI s i))
    (uncut : ∀ c ∈ cutsAt MI s i, ¬ Dns.Name.AtOrBelow n c) {y : Dns.RR} (mem : y ∈ zoneRRs MI s j) (below : Dns.Name.AtOrBelow y.name n) :
    ∃ r ∈ zoneRRs MI s i, Dns.Name.AtOrBelow r.name n := by
  have base := base_of MI (good.toW MI none)
  have rules := Cuts.of_good MI good
  by_cases one : i = j
  · exact ⟨y, one ▸ mem, below⟩
  have under := (base.inZone j inUse' y mem).2
  rcases below_total under (below_trans below inside) with inner | outer
  · -- the zone `i` is cut at or above the origin of the zone `j`
    obtain ⟨c, isCut, above⟩ := rules.nested i j inUse inUse' one cls.symm inner
    have low := (below_total below (below_trans under above)).resolve_left (uncut c isCut)
    rw [cutsAt_eq MI s inUse] at isCut
    obtain ⟨a, isNs⟩ := ((good.zones _ (zoneOf_mem MI s i inUse)).cuts_ok c isCut).ns
    exact ⟨a, isNs.mem, below_trans (below_of_eqv isNs.owner) low⟩
  · -- the zone `j` holds nothing below the origin of the zone `i`
    have atOrigin := (rules.share.owned j i inUse' inUse (Ne.symm one) cls outer y mem (below_trans below inside)).1
    obtain ⟨a, held, owner, -⟩ := base.soa i inUse
    exact ⟨a, held, below_trans (below_of_eqv (eqv_trans owner (eqv_symm atOrigin))) below⟩

/-- An alias that the server holds is one that was loaded. -/
theorem Tables.alias (tables : Tables MI udp loads s) {r : Dns.RR} (mem : r ∈ (dataOf MI s).held) {target : Dns.Name} (isAlias : AliasTo r target) :
    ∃ record ∈ loads.records, fin16 record.1.class = r.rclass ∧ aliasTarget record.2.data = some target := by
  have type : r.type.val = Dns.RRType.cname ∨ r.type.val = 39 := by cases isAlias <;> simp [*]
  rcases tables.given r mem with ⟨_, is⟩ | ⟨_, is⟩ | ⟨isRecord, is⟩
  · exact absurd (is.type ▸ type) (by decide)
  · exact absurd (is.type ▸ type) (by decide)
  · exact ⟨_, isRecord, is.rclass.symm, aliasTarget_eq (kind_typeOf _) is isAlias⟩

/-- A CNAME of an answer, made from the RRs that the server holds, points to a target that was loaded, or below it. -/
theorem Tables.alias_loaded (tables : Tables MI udp loads s) {x : Dns.RR} {target : Dns.Name}
    (fromZones : DnsResponderLookupBuilt.FromZones (dataOf MI s).held x) (type : x.type.val = Dns.RRType.cname) (rdata : x.rdata = .cname target) :
    ∃ record ∈ loads.records, fin16 record.1.class = x.rclass ∧
      ∃ loaded, aliasTarget record.2.data = some loaded ∧ Dns.Name.AtOrBelow target loaded := by
  rcases fromZones with ⟨r, mem, same⟩ | ⟨r, _, soa, _, same⟩ | ⟨r, mem, dname, _, rclass, _, n, loaded, isTarget, _, isLoaded, below⟩
  · rw [same] at type rdata ⊢
    obtain ⟨record, isRecord, cls, isTarget⟩ := tables.alias mem (.cname type rdata)
    exact ⟨record, isRecord, cls, target, isTarget, below_refl _⟩
  · rw [same] at type
    rw [soa] at type
    cases type
  · rw [rdata, Dns.RData.cname.injEq] at isTarget
    obtain ⟨record, isRecord, cls, isAlias⟩ := tables.alias mem (.dname dname isLoaded)
    exact ⟨record, isRecord, cls.trans rclass.symm, loaded, isAlias, isTarget ▸ below⟩

/-- A name that is reported missing was not loaded, and the query asked for it, by its own name or through an alias. -/
theorem Tables.lacks (hlaw : DnsResponderArena.MemoryLawful MI) (tables : Tables MI udp loads s) {query out out' : Slice U8} {ask : responder.Ask}
    {missing : names.Name} (short : query.length + 65600 ≤ Usize.max)
    (run : responder.resolve.Server.answer MI s .Tcp query out ask = ok (.Missing missing, s', out')) :
    ask = .Missing ∧ Lacks loads (wireOf query.val) (nameOf missing) := by
  obtain ⟨_, good, -⟩ := tables.good
  have base := base_of MI (good.toW MI none)
  obtain ⟨message, question, answer, n, decoded, one, named, missed⟩ := DnsResponderWrites.answer_missed hlaw good short run
  obtain ⟨z, isZone, rclass, contains, absent⟩ := missed.absent
  obtain ⟨i, at_⟩ := zone_at_of_mem isZone
  have notHeld {y : Dns.RR} (mem : y ∈ (dataOf MI s).held) (cls : y.rclass = question.qclass) : ¬ Dns.Name.AtOrBelow y.name n := fun below => by
    obtain ⟨j, inUse, mem⟩ := (held_zone good).mp mem
    obtain ⟨r, mem, below⟩ := held_here good at_.inUse inUse ((base.inZone j inUse y mem).1.symm.trans (cls.trans (rclass.symm.trans at_.rclass)))
      (at_.origin ▸ contains.1) (at_.cuts ▸ contains.2) mem below
    obtain ⟨cls, inside⟩ := base.inZone i at_.inUse r mem
    exact absent ⟨r, at_.rrs ▸ mem, cls.trans at_.rclass.symm, at_.origin ▸ inside, below⟩
  rw [nameOf_eq named]
  refine ⟨missed.asks, message, decoded, question, by simp [one], ?_, fun zone isZone cls low => ?_, fun record isRecord cls low => ?_, ?_⟩
  · obtain ⟨zone, isLoaded, same⟩ := List.mem_map.mp
      (tables.zones ▸ List.mem_map_of_mem (f := fun z : Dns.Zone × Fin (2 ^ 16) × List Dns.RR => (z.1.origin, z.2.1)) isZone)
    obtain ⟨origin, cls⟩ := Prod.mk.inj same
    exact ⟨zone, isLoaded, cls.trans rclass, origin ▸ contains.1⟩
  · obtain ⟨inUse, origin, cls'⟩ := tables.loaded_at isZone
    obtain ⟨a, mem, owner, -⟩ := base.soa _ inUse
    exact notHeld (mem_held MI mem) ((base.inZone _ inUse a mem).1.trans (cls'.symm.trans cls)) (below_trans (below_of_eqv owner) (origin ▸ low))
  · obtain ⟨r, is⟩ := tables.read record isRecord
    obtain ⟨y, mem, same, -⟩ := tables.kept r (.record isRecord is)
    have set_ := sameRRSet_iff.mp same.1
    exact notHeld mem (set_.rclass.trans (is.rclass.trans cls)) (below_trans (below_of_eqv set_.owner) (is.owner ▸ low))
  · cases missed.reached with
    | question same => exact .inl same
    | cname _ _ x via =>
      obtain ⟨target, isTarget, same⟩ := via.target
      obtain ⟨record, isRecord, cls, loaded, isLoaded, below⟩ := tables.alias_loaded (missed.rows x via.mem) via.kind isTarget
      exact .inr ⟨record, isRecord, cls.trans via.rclass, loaded, isLoaded, below_congr same (eqv_refl _) below⟩

end DnsLoaded
