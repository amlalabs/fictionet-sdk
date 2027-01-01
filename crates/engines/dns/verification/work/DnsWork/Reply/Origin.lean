import DnsEngine.Lemmas.Responder.Lookup.Full.Walk

/-! # The origin of a zone leads to no other name

The zone that answers has NS records at that name, so it has no CNAME there (RFC 1034, section 3.6.2). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupChain DnsResponderFull
open DnsResponderLookupBuilt (Secs)
open DnsResponderLookupNegative (contains_congr)

set_option autoImplicit false

namespace DnsWork

variable {zones : List HeldZone} {q : Dns.Message} {qn : Dns.Question} {z : HeldZone} {n target : Dns.Name} {x y : Dns.RR}

/-- A name with NS records has no alias. -/
theorem no_alias_beside_ns (rules : ZoneRules z.1 z.2.1 z.2.2) (mem : y ∈ z.2.2) (owner : Dns.Name.Equiv y.name n)
    (isNs : y.type.val = Dns.RRType.ns) : ¬ DnsResponderFull.Followed qn z n x := fun is => by
  cases is.said with
  | own mem' owner' =>
    have := rules.cname_exclusive x mem' is.isCname y mem (owner.trans owner'.symm) ((rules.in_zone y mem).1.trans (rules.in_zone x mem').1.symm)
    simp [isNs, Dns.RRType.ns, Dns.RRType.cname] at this
  | wildcard _ covers => exact covers.2.1 (exists_of_owner rules mem owner)
  | dname _ isDname => exact absurd (is.isCname.symm.trans isDname) (by decide)
  | synthesized mem' made owner' => exact (made_absent rules mem' made owner').1 (exists_of_owner rules mem owner)

theorem no_way_from_origin (kept : WellKept zones) {child : HeldZone} (isZone : child ∈ zones) (rclass : child.2.1 = qn.qclass)
    (atOrigin : Dns.Name.Equiv child.1.origin n) : ¬ LeadsTo zones q qn n target := fun ⟨z, x, speaks, is, _⟩ => by
  have rules := kept.rules z speaks.isZone
  rcases speaks.here with ⟨here, -⟩ | ⟨-, cut, isCut, atCut⟩
  · obtain rfl := kept.apart z speaks.isZone child isZone (speaks.rclass.trans rclass.symm) _ (contains_congr atOrigin.symm here)
      (contains_origin (kept.rules child isZone))
    obtain ⟨y, ns⟩ := (zoneStructure_fields.mp rules.zone_structure).apex_ns
    exact no_alias_beside_ns rules ns.mem (ns.owner.trans atOrigin) ns.type is
  · obtain ⟨y, ns⟩ := ((zoneStructure_fields.mp rules.zone_structure).cuts_ok cut isCut).ns
    exact no_alias_beside_ns rules ns.mem (ns.owner.trans atCut.symm) ns.type is

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {most : Nat} {held : List Dns.RR}
  {use : Dns.RR → Prop} {any : responder.write.AnyAnswer} {visited : List Dns.Name} {first : Bool} {L : Secs}
  {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} {at_ len : Usize} {ask : responder.Ask}

theorem leads_on (law : DnsResponderArena.MemoryLawful MI) (one : q.question = [qn])
    (walking : Walking MI config most held zones q qn use any visited L n first s rp at_ len) {a l : Usize}
    (run : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok (.Next a l), s', rp')) : ∃ target, LeadsTo zones q qn n target := by
  have kept := walking.inv.zones ▸ wellKept_of walking.saying.good
  obtain ⟨L', m, next⟩ := walking.next law one run
  obtain ⟨notCname, notAny⟩ := next.inv.later_qtype rfl
  obtain ⟨_, leads, -⟩ := leads_to_next kept.rules next.inv.chain next.saying.due.answer notCname notAny
  exact ⟨_, leads⟩

/-- A lookup that goes on from a name is not at the origin of a zone. -/
theorem goes_on_elsewhere (law : DnsResponderArena.MemoryLawful MI) (one : q.question = [qn])
    (walking : Walking MI config most held zones q qn use any visited L n first s rp at_ len) {a l : Usize}
    (run : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok (.Next a l), s', rp')) {stage : Slice U8}
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage) {best : Usize}
    (isBest : responder.store.Server.best_zone MI s stage at_ rp.qclass = ok (some best)) {child : responder.ZoneRow} {o : Slice U8}
    (zone : responder.store.Server.zone MI s best = ok child) (octets : responder.store.Server.octets MI s = ok o) :
    fictionet_engine_dns.zones.same_name o child.origin stage at_ ≠ ok true := fun same => by
  have good := walking.saying.good
  have kept := walking.inv.zones ▸ wellKept_of good
  obtain ⟨_, leads⟩ := leads_on law one walking run
  obtain ⟨inUse, rclass⟩ := best_zone_some MI law (good.toW MI none) stage at_ rp.qclass _ isBest best rfl
  obtain ⟨_, here⟩ := DnsResponderLookupBuilt.drop_of_at (walking.inv.named.2.2 stage view)
  obtain ⟨_, zone'⟩ := zone_view MI law (good.toW MI none) best (by rwa [← zoneRows_length MI (good.toW MI none)])
  obtain rfl := DnsEffect.Lib.ok_inj (zone.symm.trans zone')
  obtain ⟨_, octets', isOctets⟩ := octets_ok MI law s
  obtain rfl := DnsEffect.Lib.ok_inj (octets.symm.trans octets')
  have origin := origin_at MI (good.toW MI none) best.val inUse
  obtain ⟨_, same', atOrigin⟩ := DnsEngineNames.zones_same_name_rfc o stage _ at_ _ n _ _ origin.1 walking.inv.named.1
    (drop_of_nameAt o isOctets origin) here
  refine no_way_from_origin kept (walking.inv.zones ▸ zoneOf_mem MI s best.val inUse) (Fin.ext ?_)
    (atOrigin.mp (DnsEffect.Lib.ok_inj (same'.symm.trans same))) leads
  simpa only [zoneOf, fin16_val, rclass] using walking.inv.qclass

end DnsWork
