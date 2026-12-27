import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Endpoint.Same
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
  have hep_eq : ∀ x y : Endpoint, ∃ r, Endpoint.same x y = ok r ∧ (r = true ↔ epOf(x) = epOf(y)) := by
    intro x y
    obtain ⟨ra, hra, hiff, -⟩ := DnsEngineConfig.endpoint_same_addr_rfc x y
    have hra' : ra = DnsEffect.Lib.endpointSameAddr x y :=
      DnsEffect.Lib.ok_inj (hra.symm.trans (DnsEffect.Lib.endpoint_same_addr_eq x y))
    refine ⟨DnsEffect.Lib.endpointSame x y, DnsEffect.Lib.endpoint_same_eq x y, ?_⟩
    by_cases hp : x.port = y.port
    · have hs : DnsEffect.Lib.endpointSame x y = DnsEffect.Lib.endpointSameAddr x y := by
        unfold DnsEffect.Lib.endpointSame; simp [hp]
      rw [hs, ← hra', hiff]
      constructor
      · intro ha
        have hfin : (Fin.mk x.port.bv.toNat x.port.bv.isLt : Fin (2 ^ 16)) =
            Fin.mk y.port.bv.toNat y.port.bv.isLt := by
          apply Fin.ext; exact congrArg UScalar.val hp
        exact congrArg₂ Dns.Endpoint.mk ha hfin
      · intro heq; exact congrArg Dns.Endpoint.addr heq
    · have hs : DnsEffect.Lib.endpointSame x y = false := by
        unfold DnsEffect.Lib.endpointSame; simp [hp]
      rw [hs]
      constructor
      · intro hf; cases hf
      · intro heq
        have hport := congrArg (fun e : Dns.Endpoint => e.port.val) heq
        exact absurd (UScalar.eq_of_val_eq hport) hp
  by_cases hid : qid = rid
  · obtain ⟨bl, hbl, hbl_iff⟩ := hep_eq qLocal rLocal
    obtain ⟨br, hbr, hbr_iff⟩ := hep_eq qRemote rRemote
    obtain ⟨off, hoff, hoff_spec⟩ := offered_payload_rfc opt
    have hoffEq : off = DnsEffect.Reply.offeredSize opt :=
      DnsEffect.Lib.ok_inj (hoff.symm.trans (DnsEffect.Reply.offered_eq opt))
    subst hoffEq
    have hsame : Route.same (.Udp qLocal qRemote) (.Udp rLocal rRemote) = ok (bl && br) := by
      rw [DnsEffect.Lib.route_same_eq, DnsEffect.Lib.routeSame_udp,
        ← DnsEffect.Lib.ok_inj (hbl.symm.trans (DnsEffect.Lib.endpoint_same_eq _ _)),
        ← DnsEffect.Lib.ok_inj (hbr.symm.trans (DnsEffect.Lib.endpoint_same_eq _ _))]
    cases hbl_val : bl with
    | false =>
      rw [hbl_val] at hsame
      refine ⟨false, (DnsEffect.Reply.answers_test_effect _ _ _).mpr (.other_route hid hsame), ?_⟩
      constructor
      · intro hf; cases hf
      · rintro ⟨-, hl, -, -⟩; rw [← hbl_iff] at hl; rw [hbl_val] at hl; cases hl
    | true =>
      cases hbr_val : br with
      | false =>
        rw [hbl_val, hbr_val] at hsame
        refine ⟨false, (DnsEffect.Reply.answers_test_effect _ _ _).mpr (.other_route hid hsame), ?_⟩
        constructor
        · intro hf; cases hf
        · rintro ⟨-, -, hr, -⟩; rw [← hbr_iff] at hr; rw [hbr_val] at hr; cases hr
      | true =>
        rw [hbl_val, hbr_val] at hsame
        refine ⟨_, (DnsEffect.Reply.answers_test_effect _ _ _).mpr (.matched hid hsame), ?_⟩
        show decide (size ≤ DnsEffect.Reply.offeredSize opt) = true ↔ _
        have hl := hbl_iff.mp hbl_val
        have hr := hbr_iff.mp hbr_val
        constructor
        · intro hdec
          have hle : size.val ≤ (DnsEffect.Reply.offeredSize opt).val := by
            have := of_decide_eq_true hdec; scalar_tac
          refine ⟨hid, hl, hr, ?_⟩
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
  · refine ⟨false, (DnsEffect.Reply.answers_test_effect _ _ _).mpr (.other_id hid), ?_⟩
    constructor
    · intro hf; cases hf
    · rintro ⟨h, -⟩; exact absurd h hid

end DnsEngineReply
