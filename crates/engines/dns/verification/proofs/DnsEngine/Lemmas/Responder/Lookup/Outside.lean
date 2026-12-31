import DnsEngine.Effect.Responder.Resolve.Follow
import DnsEngine.Effect.Responder.Resolve.OneName
import DnsEngine.Lemmas.Responder.Lookup.Built.Steps
import DnsEngine.Lemmas.Responder.Lookup.Start
import DnsEngine.Lemmas.Responder.Lookup.Referral.Outside
import DnsEngine.Lemmas.Responder.Store.IsBlocked

/-! # The lookup of a name outside the zones

It ends at that name. The RCODE is NXDOMAIN when the name is blocked, and REFUSED when it is not (`outside_follow`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupDone DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsResponderLookup

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s s' : responder.Server M Z R B O S X}
  {query st : Slice U8} {q : Dns.Message} {qn : Dns.Question} {Q : responder.read.Query} {asked : responder.read.Asked} {len : Usize} {opt : Bool}
  {any : responder.write.AnyAnswer} {ask : responder.Ask} {step : responder.resolve.Step} {rp' : responder.write.Reply}

theorem outside_follow (hlaw : DnsResponderArena.MemoryLawful MI) (taken : QuestionTaken MI config s query q qn Q asked s.arenas.stage len st)
    (outside : ∀ z ∈ (dataOf MI s).zones, z.2.1 = qn.qclass → ¬ Dns.Name.AtOrBelow qn.qname z.1.origin)
    (run : responder.resolve.Server.follow MI s (DnsResponderEchoed.echoReply opt responder.write.NOERROR len asked any) ask =
      ok (.Ok step, s', rp')) :
    ((∃ blocked ∈ blockedNames MI s, Dns.Name.AtOrBelow qn.qname blocked) → rp'.rcode = responder.write.NXDOMAIN) ∧
      (¬ (∃ blocked ∈ blockedNames MI s, Dns.Name.AtOrBelow qn.qname blocked) → rp'.rcode = responder.write.REFUSED) := by
  have good := taken.good.toW MI none
  obtain ⟨_, here⟩ : ∃ rest, (st.val.drop (0#usize).val).map (fun c => UInt8.ofBitVec c.bv) = qn.qname.flat ++ rest :=
    DnsResponderLookupBuilt.drop_of_at taken.qname_at
  have noZone {z cut st'} : ¬ OneName.Zoned MI s (DnsResponderEchoed.echoReply opt responder.write.NOERROR len asked any) 0#usize true st' z cut := by
    rintro ⟨⟨_, _, view, best⟩, -, -⟩
    obtain rfl := DnsEffect.Lib.ok_inj (taken.stage_ref.symm.trans view)
    have closest := (best_zone_max MI hlaw good _ _ _ _ taken.name_valid here _ _ best).1 _ rfl
    refine outside _ (zoneOf_mem MI s _ closest.lt) ?_ (orgOf_eq MI s closest.lt ▸ closest.below)
    exact (clOf_eq MI s closest.lt).symm.trans (closest.cls_eq.trans (Fin.ext ((fin16_val _).trans taken.class_eq)))
  have ends {r s1 rp1} (run : responder.resolve.Server.one_name MI s
      (DnsResponderEchoed.echoReply opt responder.write.NOERROR len asked any) 0#usize len true ask = ok (r, s1, rp1)) :
      r = .Ok .Done ∧ responder.resolve.Server.outside MI s
        (DnsResponderEchoed.echoReply opt responder.write.NOERROR len asked any) 0#usize = ok (s1, rp1) := by
    cases (one_name_effect ..).mp run with
    | loop _ isLoop => cases isLoop
    | outsideFirst _ _ outside => exact ⟨rfl, outside⟩
    | outsideLater _ notFirst => cases notFirst
    | node zoned | nodata zoned | absent zoned | dname zoned | dsAtCut zoned | referral zoned | triedCut zoned => exact (noZone zoned).elim
  cases (follow_effect ..).mp run with | mk _ turns walk =>
  cases walk with
  | next _ run | missing _ run => cases (ends run).1
  | done _ run =>
    obtain ⟨-, run⟩ := (outside_effect ..).mp (ends run).2
    cases run with
    | blocked view isBlocked =>
      obtain rfl := DnsEffect.Lib.ok_inj (taken.stage_ref.symm.trans view)
      exact ⟨fun _ => rfl, (absurd ((is_blocked_iff MI hlaw good taken.name_valid here isBlocked).mp rfl) ·)⟩
    | refused view notBlocked =>
      obtain rfl := DnsEffect.Lib.ok_inj (taken.stage_ref.symm.trans view)
      exact ⟨(nomatch (is_blocked_iff MI hlaw good taken.name_valid here notBlocked).mpr ·), fun _ => rfl⟩

end DnsResponderLookup
