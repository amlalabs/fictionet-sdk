import DnsEngine.Lemmas.Responder.Lookup.Sets.AWalk2
import DnsEngine.Step.Responder.Lookup.AuthWalk

/-! # A complete answer says nothing but what the zones hold for the query (`OnlyTells`) -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupDone

namespace DnsResponderLookupTells
variable {M Z R B O S X : Type}

/-- `DoneGroups.tells`: the walk over the names says where the answer comes from (`walk`), its last name where the authority section comes from
(`done_walk`), and the passes over these two sections where the addresses come from (`done_additional`). -/
theorem done_tells (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI) :
    ∀ {config s any query ask m q Q asked t len1 s1 self1 rp1 L},
      DoneGiven MI config s any query ask m q Q asked t len1 s1 self1 rp1 L → ∀ addresses,
        OnlyTells ((respOf config addresses).withData (dataOf MI s)) m (fullOf config.udp_payload Q rp1 q L) := by
  intro config s any query ask m q Q asked t len1 s1 self1 rp1 L hc addresses
  have isQuestion : q ∈ m.question := by rw [hc.question_eq]; exact List.mem_singleton_self q
  have ofZone : ∀ z ∈ (dataOf MI s).zones, ∀ y ∈ z.2.2, y.rclass = z.2.1 := fun z held y mem => ((hc.good.zones z held).in_zone y mem).1
  have additional : (fullOf config.udp_payload Q rp1 q L).additionalRRs = L.gl ++ L.ex := DnsResponderTrunc.reply_additionalRRs ..
  refine { answer := ?_, authority := ?_, additional := ?_, options := ?_, one := (DnsResponderLookupMisc.done_fits MI hlaw hc).2.2.2.2.1 }
  · intro x mem
    obtain ⟨inv, rcode, named, follows⟩ := DnsResponderLookupMisc.done_start MI hc
    obtain ⟨_, _, built, out, -⟩ := DnsResponderLookupChain.walk MI hlaw hc.question_eq ask follows [] [] q.qname
      (.start inv rcode named hc.kind_eq hc.class_eq)
    obtain rfl := DnsResponderLookupNegative.built_unique built hc.built
    obtain ⟨-, told, -⟩ := out _ (show (fullOf config.udp_payload Q rp1 q _).answer = _ from rfl)
      (full_rcode config.udp_payload Q rp1 q _ (by scalar_tac) (DnsResponderLookupMisc.done_rcode MI hlaw hc)) (full_aa ..)
    obtain ⟨n, led, z, speaks, answers⟩ := (told x mem).tells
    exact ⟨q, isQuestion, (DnsResponderLookupChain.inAnswer_rclass (ofZone z speaks.isZone) answers).trans speaks.rclass, n, led, z, speaks, answers⟩
  · intro x mem
    obtain ⟨last⟩ := DnsResponderLookupAuthWalk.done_walk MI hlaw hc (List.ne_nil_of_mem mem)
    have source := last.auth_end.1 x mem
    exact ⟨q, isQuestion, DnsResponderLookupChain.inAuthority_rclass ofZone source, last.cur_name,
      (last.an_eq.symm ▸ last.walk_inv.here MI : Dns.AnswerName q L.an _ _), source⟩
  · rw [additional]
    exact fun x mem => ((DnsResponderLookupSets.done_additional MI hlaw hc).added x mem).2
  · intro opt mem
    simp only [fullOf, DnsResponderTrunc.reply, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, or_false] at mem
    unfold DnsResponderFinish.optFor at mem
    split at mem
    · simp only [DnsResponderError.addsOf, List.mem_singleton, Dns.AdditionalRecord.opt.injEq] at mem
      subst mem
      unfold DnsResponderFinish.optOf
      split
      · exact List.Sublist.refl _
      · exact List.nil_sublist _
    · cases mem

end DnsResponderLookupTells
