import DnsEngine.Lemmas.Responder.Lookup.All.Node

/-! # The authority section, and the names at a cut

The reply has the SOA of each zone on the way with the TTL that it is to have (`SaysAll.soa`). At a cut the zone above answers a query for DS records
(`SaysAll.ds_at_cut`), and refers every other query on (`SaysAll.referral`). -/

open DnsResponderRun DnsResponderStore DnsResponderLookupChain

set_option autoImplicit false

namespace DnsResponderFull

variable {p : Dns.Run.Responder} {q full : Dns.Message} {qn : Dns.Question} {n : Dns.Name} {z : HeldZone}

/-- "The TTL of this record is set from the minimum of the MINIMUM field of the SOA record and the TTL of the SOA itself" (RFC 2308, section 3). -/
theorem SaysAll.soa (all : SaysAll p q full qn) (formed : Formed p.zones) (reaches : Reaches p.zones q qn n) (speaks : SpeaksFor p.zones q qn z n)
    {soa : Dns.RR} (mem : soa ∈ z.2.2) (type : soa.type.val = Dns.RRType.soa) :
    ∃ primary mailbox serial refresh retry expire minimum, soa.rdata = .soa primary mailbox serial refresh retry expire minimum ∧
      ∃ sent ∈ full.authority, Dns.SameRR soa sent ∧ sent.ttlRaw.val = min soa.ttl (Dns.ttlClamp minimum.val) := by
  obtain ⟨_, _, _, _, _, _, minimum, rdata⟩ := formed.soa z speaks.isZone soa mem type
  have fits : min soa.ttl (Dns.ttlClamp minimum.val) < 2 ^ 32 := by
    refine (Nat.min_le_right _ _).trans_lt ?_
    unfold Dns.ttlClamp
    split_ifs <;> omega
  exact ⟨_, _, _, _, _, _, _, rdata, { soa with ttlRaw := ⟨_, fits⟩ }, (all.authority _).mpr ⟨n, reaches, .negative speaks mem type rdata rfl rfl⟩,
    ⟨⟨eqv_refl _, rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩, rfl⟩

theorem SaysAll.ds_at_cut (all : SaysAll p q full qn) (kept : WellKept p.zones) (formed : Formed p.zones) (one : q.question = [qn])
    (isZone : z ∈ p.zones) : Dns.Run.DsAtCutRules z.1 z.2.1 z.2.2 q full := by
  intro qn' isQuestion ds rclass n led cut isCut atCut
  obtain rfl := List.mem_singleton.mp (one ▸ isQuestion)
  have reaches := (all.led kept).mp (rclass ▸ led)
  have speaks : SpeaksFor p.zones q qn' z n := ⟨isZone, rclass.symm, .inr ⟨ds, cut, isCut, atCut⟩⟩
  have rules := kept.rules z isZone
  have outside : ¬ z.1.Contains n := fun contains => contains.2 cut isCut (DnsResponderStore.below_of_eqv atCut)
  have exists_ : z.1.NameExists z.2.1 z.2.2 n := by
    by_contra absent
    exact outside (SpeaksFor.inside rules speaks absent).1
  have src := Source.own (qn := qn') rules exists_
  have terminal := src.terminal rules fun y is => outside (SpeaksFor.contains rules speaks is.said is.isCname).1
  refine ⟨all.answered kept isQuestion reaches speaks (.inl exists_) src terminal, fun _ => all.authoritative reaches speaks,
    fun a mem _ type owner => ⟨a, all.copied kept reaches speaks src mem (owner.trans atCut.symm) (.inl (.inl (ds.trans type.symm)))
      fun isCname => ?_, DnsResponderStore.sameRR_refl a⟩, fun _ soa mem type _ _ => all.soa formed reaches speaks mem type⟩
  rw [type] at isCname
  cases isCname

theorem SaysAll.referral (all : SaysAll p q full qn) (kept : WellKept p.zones) (one : q.question = [qn]) (isZone : z ∈ p.zones) :
    Dns.Run.ReferralRules p.zones q full z := fun _ qn' isQuestion rclass n led cut isCut below _ _ ns mem _ type owner => by
  obtain rfl := List.mem_singleton.mp (one ▸ isQuestion)
  exact ⟨ns, (all.authority ns).mpr ⟨n, (all.led kept).mp (rclass ▸ led), .referral isZone rclass.symm mem type isCut owner below⟩,
    DnsResponderStore.sameRR_refl ns⟩

theorem SaysAll.negative_soa (all : SaysAll p q full qn) (kept : WellKept p.zones) (formed : Formed p.zones) (one : q.question = [qn])
    (notAny : qn.qclass.val ≠ Dns.RRClass.any) (isZone : z ∈ p.zones) :
    Dns.NegativeSoaTtl z.1 z.2.2 q full (Dns.Run.ParentDsAt p.zones q z) := fun soa mem type _ _ ⟨qn', isQuestion, asks, n, led, inZone, _⟩ => by
  obtain rfl := List.mem_singleton.mp (one ▸ isQuestion)
  have rclass := asks.resolve_right notAny
  have cls := ((kept.rules z isZone).in_zone soa mem).1
  exact all.soa formed ((all.led kept).mp (rclass ▸ led)) ⟨isZone, (rclass.trans cls).symm, .inl inZone⟩ mem type

end DnsResponderFull
