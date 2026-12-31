import DnsEngine.Lemmas.Responder.Lookup.All.Cuts
import DnsEngine.Lemmas.Responder.Lookup.All.Rules
import DnsEngine.Lemmas.Responder.Lookup.All.Sets

/-! # The reply with all that a query leads to is one that the RFCs allow -/

open DnsResponderRun DnsResponderStore DnsResponderLookupChain

set_option autoImplicit false

namespace DnsResponderFull

variable {p : Dns.Run.Responder} {q full : Dns.Message} {qn : Dns.Question}

theorem SaysAll.zone_rules (all : SaysAll p q full qn) (stocked : Stocked p.zones p.held) (one : q.question = [qn]) (start : Short qn.qname)
    (notAny : qn.qclass.val ≠ Dns.RRClass.any) (minimalAny : Bool) {z : HeldZone} (isZone : z ∈ p.zones) :
    Dns.Run.ServedZoneRules p.zones q full z minimalAny := by
  have ⟨kept, formed, _, _⟩ := stocked
  have isQuestion : qn ∈ q.question := by simp [one]
  obtain ⟨names, isName⟩ : ∃ names : List Dns.Name, ∀ n, n ∈ names ↔ Reaches p.zones q qn n :=
    have finite : {n | Reaches p.zones q qn n}.Finite := short_finite.subset fun _ reaches => reaches.short formed start
    ⟨finite.toFinset.toList, by simp⟩
  obtain ⟨complete, parts⟩ := rules_of_visits p.zones q full qn one notAny names minimalAny ⟨_, (isName _).mpr .start, eqv_refl _⟩
    (fun notCname notAny x mem _ type t rdata =>
      have ⟨reaches, z, speaks, is⟩ := all.followed kept mem type notCname notAny
      ⟨t, (isName t).mpr (reaches.next ⟨z, x, speaks, is, rdata⟩), eqv_refl _⟩)
    (fun n mem z ⟨isZone, rclass, here⟩ => (all.name_rules kept isQuestion ((isName n).mp mem) ⟨isZone, rclass, .inl here⟩).of_full minimalAny)
    (fun x mem => all.from_zone kept one mem) z isZone (kept.rules z isZone).zone_structure fun _ ⟨qn', mem, contains, rclass⟩ => by
      obtain rfl := List.mem_singleton.mp (one ▸ mem)
      exact all.aa_inside one isZone contains rclass.symm
  refine ⟨complete, zoneWildcardRules_of_parts' _ _ _ _ _ _ _ (fun qn' mem rclass n led here => (parts qn' mem rclass n led here).1)
    (fun qn' mem rclass n led here => ?_) fun qn' mem rclass n led here => (parts qn' mem rclass n led here).2,
    all.negative_soa kept formed one notAny isZone, all.ds_at_cut kept formed one isZone, all.referral kept one isZone⟩
  obtain rfl := List.mem_singleton.mp (one ▸ mem)
  exact all.absent_part kept isQuestion ((all.led kept).mp (rclass ▸ led)) ⟨isZone, rclass.symm, .inl here⟩ minimalAny

theorem SaysAll.last_name (all : SaysAll p q full qn) (kept : WellKept p.zones) (isQuestion : qn ∈ q.question) :
    Dns.Run.RcodeOfLastName p.zones p.blocked q full := by
  refine ⟨fun denied => ?_, fun denied => ?_⟩
  · obtain ⟨n, reaches, gone⟩ := all.gone.mp denied
    have ⟨z, speaks, absent, _⟩ := gone
    exact ⟨qn, isQuestion, n, all.last kept reaches (gone.no_alias kept isQuestion), .inl ⟨z, speaks.isZone, speaks.rclass,
      (SpeaksFor.inside (kept.rules z speaks.isZone) speaks absent).1, absent⟩⟩
  · obtain ⟨n, reaches, long⟩ := all.tooLong.mp denied
    have ⟨z, speaks, isLong⟩ := long
    exact ⟨qn, isQuestion, n, all.last kept reaches (long.no_alias kept isQuestion), z, speaks.isZone, speaks.rclass, isLong⟩

theorem SaysAll.full_ok (all : SaysAll p q full qn) (stocked : Stocked p.zones p.held) (one : q.question = [qn]) (start : Short qn.qname)
    (notAny : qn.qclass.val ≠ Dns.RRClass.any) (notTransfer : qn.qtype.val ≠ Dns.RRType.axfr) (noLoop : ¬ Loops p.zones q qn)
    (noRecursion : p.recursionAvailable = false) (supported : p.supportedOpcode q.header.opcode = true) (on : Dns.Transport) :
    Dns.Run.ResponderFullOk p q full on := by
  have isQn {qn'} (mem : qn' ∈ q.question) : qn' = qn := List.mem_singleton.mp (one ▸ mem)
  exact DnsResponderSpec.responderFullOk_iff.mpr
    { cd := all.cd
      recursion := ⟨false, all.ra.trans noRecursion.symm, fun _ _ is => by rw [noRecursion] at is; cases is⟩
      aa := all.aa_served stocked.kept one
      answers := ⟨all.whole_sets stocked one, Dns.Run.axfrAnswerOk_of_not fun _ mem => isQn mem ▸ notTransfer⟩
      addresses := all.addresses
      notimp := fun is => by rw [supported] at is; cases is
      zones := fun _ _ _ _ _ _ isZone => all.zone_rules stocked one start notAny _ isZone
      cname_loop := fun _ mem notCname notAny loop _ => by
        cases isQn mem
        exact all.no_loop stocked.kept noLoop notCname notAny loop
      last_name := all.last_name stocked.kept (by simp [one]) }

theorem SaysAll.tells (all : SaysAll p q full qn) (kept : WellKept p.zones) (isQuestion : qn ∈ q.question) : OnlyTells p q full where
  answer x mem := by
    obtain ⟨n, z, reaches, speaks, asked⟩ := (all.answer x).mp mem
    exact ⟨qn, isQuestion, (inAnswer_rclass (fun y mem => ((kept.rules z speaks.isZone).in_zone y mem).1) asked.said).trans speaks.rclass, n,
      (all.led kept).mpr reaches, z, speaks, asked.said⟩
  authority x mem := by
    obtain ⟨n, reaches, said⟩ := (all.authority x).mp mem
    refine ⟨qn, isQuestion, ?_, n, (all.led kept).mpr reaches, said⟩
    cases said with
    | negative speaks mem _ _ _ copy => exact (congrArg Dns.RR.rclass copy).trans (((kept.rules _ speaks.isZone).in_zone _ mem).1.trans speaks.rclass)
    | referral isZone rclass mem => exact ((kept.rules _ isZone).in_zone x mem).1.trans rclass
  additional x mem := ((all.additional x).mp mem).2
  options opt mem := absurd mem (all.noOpt opt)
  one := by
    have : Dns.optCount full.additional = 0 := by
      simp only [Dns.optCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro r mem
      cases r with
      | rr => simp
      | opt opt => exact absurd mem (all.noOpt opt)
    omega

end DnsResponderFull
