import DnsEngine.Lemmas.Responder.Lookup.Full.Walk

/-! # A lookup fails only for a name inside a zone

A name outside the zones asks for no record, and a lookup of it leads nowhere. So there is always room for its reply. -/

open fictionet_engine_dns
open DnsResponderRun DnsResponderLookupChain DnsResponderLookupBuilt

set_option autoImplicit false

namespace DnsResponderFull

theorem Stops.inside {most : Nat} {zones : List HeldZone} {q : Dns.Message} {qn : Dns.Question} {use : Dns.RR → Prop}
    {any : responder.write.AnyAnswer} {said : List Dns.RR} {n : Dns.Name} (stops : Stops most zones q qn use any said n) (kept : WellKept zones) :
    ∃ z ∈ zones, z.2.1 = qn.qclass ∧ Dns.Name.AtOrBelow qn.qname z.1.origin := by
  by_contra outside
  have silent {z} : ¬ SpeaksFor zones q qn z qn.qname := fun speaks =>
    outside ⟨z, speaks.isZone, speaks.rclass, SpeaksFor.origin (kept.rules z speaks.isZone) speaks⟩
  have here {m} (reaches : Reaches zones q qn m) : Dns.Name.Equiv qn.qname m := by
    obtain ⟨_, way, same⟩ := reaches
    rcases way.cases_head with rfl | ⟨_, ⟨_, _, speaks, _⟩, _⟩
    · exact same
    · exact (silent speaks).elim
  have unspoken {z m} (reaches : Reaches zones q qn m) : ¬ SpeaksFor zones q qn z m := fun speaks =>
    silent (SpeaksFor.congr speaks (here reaches).symm)
  obtain ⟨L, due, many⟩ := stops.many ⟨[], fun _ => False, fun _ => False, fun _ _ => False, True⟩ trivial nofun
    (fun x mem => let ⟨_, _, reaches, speaks, _⟩ := stops.asked x mem; unspoken reaches speaks) {
      answer := fun _ speaks => (unspoken stops.reaches speaks).elim
      soa := fun _ speaks => (unspoken stops.reaches speaks).elim
      referral := fun z cut left => (outside ⟨z, left.isZone, left.rclass, DnsResponderStore.below_congr (here stops.reaches).symm
        (DnsResponderStore.eqv_refl _) (DnsResponderStore.below_trans left.below
          ((DnsResponderStore.zoneStructure_fields.mp (kept.rules z left.isZone).zone_structure).cuts_ok cut left.isCut).below)⟩).elim
      addresses := fun _ asked x mem => ((asked x mem).elim id id).elim
      tried := fun _ _ _ _ _ speaks => (unspoken stops.reaches speaks).elim }
  have an := List.eq_nil_iff_forall_not_mem.mpr due.answer
  have ns := List.eq_nil_iff_forall_not_mem.mpr due.authority
  have rest := List.eq_nil_iff_forall_not_mem.mpr due.additional
  simp_all [Secs.all]

end DnsResponderFull
