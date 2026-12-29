import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Route.Same
import DnsEngine.Effect.Reply.Offered
import DnsEngine.Effect.Reply.AnswersTest
import DnsEngine.Lemmas.Resolver.Endpoint
import DnsEngine.Record.Notation

/-! # Which transmission a reply answers, against `rfc/dns`

* `offered_payload_rfc`: `reply::offered` is `Dns.Opt.payloadSize` when OPT
  is present (sizes below 512 read as 512, RFC 6891 6.2.3), and 512 without.
* `answers_udp_rfc`: `reply::Answers::test` over UDP takes a transmission
  exactly when the ID and both endpoints match and the reply fits the size
  offered (RFC 5452 9.1, RFC 6891 6.2.3). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses
open DnsEngineNotation

namespace DnsEngineReply

/-- RFC 6891 6.2.3: `reply::offered` treats advertised UDP payload sizes below
512 as 512, matching `Dns.Opt.payloadSize`, and defaults to 512 without OPT. -/
theorem offered_payload_rfc (opt : Option Std.U16) :
    ∃ n, reply.offered opt = ok n ∧
      match opt with
      | some s => ∀ o : Dns.Opt, o.udpPayloadSize.val = s.val → n.val = Dns.Opt.payloadSize o
      | none => n.val = 512 := by
  refine ⟨DnsEffect.Reply.offeredSize opt, DnsEffect.Reply.offered_eq opt, ?_⟩
  cases opt with
  | none => rw [DnsEffect.Reply.offeredSize_none]; rfl
  | some s =>
    intro o ho
    rw [DnsEffect.Reply.offeredSize_some_val]
    simp only [Dns.Opt.payloadSize, ho]

/-- RFC 5452 9.1, RFC 6891 6.2.3: on a UDP route, `reply::Answers::test`
accepts an attempt iff the query ID matches, the reply endpoints match the
query endpoints (`rSrc = qDst`, `rDst = qSrc`), and the reply size fits the
offered payload size (`Dns.Opt.payloadSize` or 512). -/
theorem answers_udp_rfc (qLocal qRemote rLocal rRemote : Endpoint)
    (qid rid : Std.U16) (opt : Option Std.U16) (sent : Std.U64)
    (caseBits : Array Std.U8 32#usize) (size : Std.Usize) :
    ∃ b, reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test
      { route := .Udp rLocal rRemote, id := rid, size }
      { route := .Udp qLocal qRemote, id := qid, opt, sent, case := caseBits } = ok b ∧
      (b = true ↔ qid = rid ∧ epOf(qLocal) = epOf(rLocal) ∧ epOf(qRemote) = epOf(rRemote) ∧
        match opt with
        | some s => ∀ o : Dns.Opt, o.udpPayloadSize.val = s.val → size.val ≤ Dns.Opt.payloadSize o
        | none => size.val ≤ 512) := by
  by_cases hid : qid = rid
  · obtain ⟨off, hoff, hoff_spec⟩ := offered_payload_rfc opt
    have hoffEq : off = DnsEffect.Reply.offeredSize opt :=
      DnsEffect.Lib.ok_inj (hoff.symm.trans (DnsEffect.Reply.offered_eq opt))
    subst hoffEq
    have same := DnsEffect.Lib.route_same_eq (.Udp qLocal qRemote) (.Udp rLocal rRemote)
    rw [DnsEffect.Lib.routeSame_udp] at same
    rw [DnsEngineConfig.endpoint_inj, DnsEngineConfig.endpoint_inj]
    by_cases ends : qLocal = rLocal ∧ qRemote = rRemote
    · obtain ⟨rfl, rfl⟩ := ends
      simp only [decide_true, Bool.and_self] at same
      refine ⟨_, (DnsEffect.Reply.answers_test_effect _ _ _).mpr (.matched hid same), ?_⟩
      show decide (size ≤ DnsEffect.Reply.offeredSize opt) = true ↔ _
      constructor
      · intro hdec
        have hle : size.val ≤ (DnsEffect.Reply.offeredSize opt).val := by
          have := of_decide_eq_true hdec; scalar_tac
        refine ⟨hid, rfl, rfl, ?_⟩
        cases opt with
        | none => rw [DnsEffect.Reply.offeredSize_none] at hle; exact hle
        | some s =>
          intro o ho
          rw [← hoff_spec o ho]; exact hle
      · rintro ⟨-, -, -, hsz⟩
        apply decide_eq_true
        have hle : size.val ≤ (DnsEffect.Reply.offeredSize opt).val := by
          cases opt with
          | none => rw [DnsEffect.Reply.offeredSize_none]; exact hsz
          | some s =>
            rw [DnsEffect.Reply.offeredSize_some_val]
            have h := hsz (Dns.Opt.mk ⟨s.bv.toNat, s.bv.isLt⟩ 0 0 false 0 []) rfl
            exact h
        scalar_tac
    · rw [show (decide (qLocal = rLocal) && decide (qRemote = rRemote)) = false by simpa using ends]
        at same
      refine ⟨false, (DnsEffect.Reply.answers_test_effect _ _ _).mpr (.other_route hid same), ?_⟩
      exact iff_of_false (by simp) (fun h => ends ⟨h.2.1, h.2.2.1⟩)
  · refine ⟨false, (DnsEffect.Reply.answers_test_effect _ _ _).mpr (.other_id hid), ?_⟩
    constructor
    · intro hf; cases hf
    · rintro ⟨h, -⟩; exact absurd h hid

end DnsEngineReply
