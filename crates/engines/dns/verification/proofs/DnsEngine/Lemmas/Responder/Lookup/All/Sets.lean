import DnsEngine.Lemmas.Responder.Lookup.All.Names
import DnsEngine.Lemmas.Responder.Lookup.All.Stocked

/-! # The reply has whole RRsets, and speaks for its zones

RFC 2181, section 5.1 (`SaysAll.whole_sets`), RFC 3596, section 3 (`SaysAll.addresses`), and RFC 1035, section 4.1.1, on the AA bit
(`SaysAll.aa_served`). -/

open DnsResponderRun DnsResponderStore DnsResponderLookupChain
open DnsResponderLookupSets (sameRRSet_trans)

set_option autoImplicit false

namespace DnsResponderFull

variable {p : Dns.Run.Responder} {q full : Dns.Message} {qn : Dns.Question} {n : Dns.Name} {z : HeldZone} {a b : Dns.RR}

/-- A record of the reply has a name that its zone contains, or it is a DS record at a cut. -/
theorem asked_where (rules : ZoneRules z.1 z.2.1 z.2.2) (speaks : SpeaksFor p.zones q qn z n) (asked : Asked .All qn z n a) :
    z.1.Contains a.name ∨ ∃ cut ∈ z.1.cuts, Dns.Name.Equiv a.name cut ∧ a.type.val = 43 := by
  have at_ (owner : Dns.Name.Equiv a.name n) : z.1.Contains n → z.1.Contains a.name := DnsResponderLookupNegative.contains_congr owner.symm
  cases asked with
  | «alias» is => exact .inl (at_ (followed_owner is) (SpeaksFor.contains rules speaks is.said is.isCname).1)
  | row _ owner _ selects =>
    refine speaks.here.imp (fun here => at_ owner here.1) fun ⟨ds, cut, isCut, atCut⟩ => ⟨cut, isCut, owner.trans atCut, ?_⟩
    simp only [Dns.QuestionSelectsType, ds, Dns.RRType.any, Dns.RRType.mailb, Dns.RRType.maila] at selects
    omega
  | dname mem _ below other => exact .inl (SpeaksFor.contains_above rules speaks below other (rules.in_zone a mem).2)
  | synthesized mem made owner => exact .inl (at_ owner (SpeaksFor.inside rules speaks (made_absent rules mem made owner).1).1)

/-- Beside a record of the reply that the zone has itself, the zone's other records of the same name and TYPE are in the reply. -/
theorem asked_beside (rules : ZoneRules z.1 z.2.1 z.2.2) (asked : Asked .All qn z n a) (mem : a ∈ z.2.2) (mem' : b ∈ z.2.2)
    (owner : Dns.Name.Equiv b.name a.name) (type : b.type = a.type) : Asked .All qn z n b := by
  cases asked with
  | «alias» is =>
    refine .alias { is with said := .own mem' (owner.trans (followed_owner is)) (.inr (type ▸ is.isCname)), isCname := type ▸ is.isCname }
  | row _ atName ends selects =>
    rw [← type] at selects
    exact .row (.own mem' (owner.trans atName) (.inl selects)) (owner.trans atName) ends selects nofun
  | dname _ isDname below other =>
    obtain rfl := (rules.dname_rules a mem isDname).2 b mem' (type ▸ isDname) owner
    exact .dname mem isDname below other
  | synthesized held made atName => exact absurd (exists_of_owner rules mem atName) (made_absent rules held made atName).1

theorem SaysAll.whole_sets (all : SaysAll p q full qn) (stocked : Stocked p.zones p.held) (one : q.question = [qn]) :
    Dns.AnswerRRSetsComplete p.held q full := by
  -- a record that is not of the zone itself has a name that no zone has records of
  have here {a b : Dns.RR} (mem : a ∈ full.answer) (held : b ∈ p.held) (owner : Dns.Name.Equiv a.name b.name) (rclass : a.rclass = b.rclass) :
      ∃ n z, Reaches p.zones q qn n ∧ SpeaksFor p.zones q qn z n ∧ Asked .All qn z n a ∧ a ∈ z.2.2 := by
    obtain ⟨n, z, reaches, speaks, asked⟩ := (all.answer a).mp mem
    have rules := stocked.kept.rules z speaks.isZone
    have ofZone := inAnswer_rclass (fun y mem => (rules.in_zone y mem).1) asked.said
    have nowhere (absent : ¬ z.1.NameExists z.2.1 z.2.2 n) (atName : Dns.Name.Equiv a.name n) : False :=
      stocked.nowhere speaks.isZone (SpeaksFor.inside rules speaks absent).1 absent held (rclass.symm.trans ofZone) (owner.symm.trans atName)
    refine ⟨n, z, reaches, speaks, asked, ?_⟩
    cases asked.said with
    | own mem | dname mem => exact mem
    | wildcard _ covers _ atName => exact (nowhere covers.2.1 atName).elim
    | synthesized mem made atName => exact (nowhere (made_absent rules mem made atName).1 atName).elim
  refine ⟨fun a mem b held same => ?_, fun qn' isQuestion asks a mem type b held same => ?_⟩
  · obtain ⟨n, z, reaches, speaks, asked, inZone⟩ := here mem held same.1 same.2.1
    obtain ⟨c, mem', copy⟩ := stocked.shared z speaks.isZone a inZone b held same
    have set_ := sameRRSet_trans copy.1 (sameRRSet_symm same)
    exact ⟨c, all.asked reaches speaks (asked_beside (stocked.kept.rules z speaks.isZone) asked inZone mem' set_.1 set_.2.2.1), copy⟩
  · obtain rfl := List.mem_singleton.mp (one ▸ isQuestion)
    obtain ⟨n, z, reaches, speaks, asked, inZone⟩ := here mem held same.1 same.2.1
    have rules := stocked.kept.rules z speaks.isZone
    have contains := (asked_where rules speaks asked).resolve_right fun ⟨_, _, _, ds⟩ => by omega
    have rclass := same.2.1.symm.trans (rules.in_zone a inZone).1
    have inZone' := (stocked.elsewhere z speaks.isZone a.name contains b held rclass same.1.symm).resolve_right
      fun ⟨_, other⟩ => by rw [← same.2.2, type] at other; revert other; decide
    exact ⟨b, all.asked reaches speaks (asked_beside rules asked inZone inZone' same.1.symm same.2.2.symm), DnsResponderStore.sameRR_refl b⟩

theorem SaysAll.addresses (all : SaysAll p q full qn) : Dns.AdditionalAddresses (Dns.UsableData p.zones p.held) full ∧
    Dns.AdditionalLocal (Dns.UsableData p.zones p.held) full :=
  ⟨fun r mem host six target a usable owner rclass type => ⟨a, List.mem_append_right _ ((all.additional a).mpr
      ⟨usable, usable.1, r, mem, host, six, target, owner, rclass, type⟩), DnsResponderStore.sameRR_refl a⟩,
    fun r mem _ => ⟨r, ((all.additional r).mp mem).1, DnsResponderStore.sameRR_refl r⟩⟩

theorem SaysAll.aa_served (all : SaysAll p q full qn) (kept : WellKept p.zones) (one : q.question = [qn]) :
    Dns.AaOnlyForServedZones (p.zones.map fun z => (z.1, z.2.1)) full := fun aa => by
  refine ⟨fun qn' mem => ?_, fun a mem covers => ?_⟩
  · obtain rfl := List.mem_singleton.mp (one ▸ all.question ▸ mem)
    obtain ⟨z, speaks⟩ := all.aa.mp aa
    exact ⟨_, List.mem_map_of_mem speaks.isZone, speaks.here.imp (·.1) fun ⟨ds, cut, isCut, atCut⟩ => ⟨cut, isCut, atCut, .inl ds⟩,
      speaks.rclass.symm⟩
  · obtain ⟨n, z, -, speaks, asked⟩ := (all.answer a).mp mem
    have rules := kept.rules z speaks.isZone
    exact ⟨_, List.mem_map_of_mem speaks.isZone, (asked_where rules speaks asked).imp id fun ⟨cut, isCut, atCut, ds⟩ => ⟨cut, isCut, atCut, .inl ds⟩,
      inAnswer_rclass (fun y mem => (rules.in_zone y mem).1) asked.said⟩

end DnsResponderFull
