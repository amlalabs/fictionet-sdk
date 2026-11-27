import DnsResponderLift

/-! # `Server::answer` against `AnswerServes`, branch by branch

* `answer_short_or_response`: octets shorter than a header, or with QR set
  (a response, RFC 1035 4.1.1), are dropped, and a served query with no
  reply meets `Dns.Run.ServedOk` for them on any transport: the RFCs ask
  for a reply only to a query of a header's octets with QR clear (RFC 8906
  1, RFC 6891 6.1.1 and 7 through `MustReplyFormErr`), and octets that
  decode with QR set are never a query to answer. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift

namespace DnsResponderAnswer

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The spec's octet 2 of translated octets. -/
theorem octet_two (query : Slice U8) :
    Dns.octet (wireOf query.val) 2 =
      if h : 2 < query.val.length then (query.val[2]'h).val else 0 := by
  unfold Dns.octet wireOf
  split
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
    rfl
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by omega)]
    rfl

/-- What `names::octet` reads at 2. -/
theorem names_octet_two (query : Slice U8) :
    responder.names.octet query 2#usize =
      ok (if h : 2 < query.val.length then query.val[2]'h else 0#u8) := by
  unfold responder.names.octet
  split
  · rename_i h
    have h' : 2 < query.val.length := by scalar_tac
    simp [Slice.index_usize, List.getElem?_eq_getElem h', h']
  · rename_i h
    have h' : ¬ 2 < query.val.length := by scalar_tac
    simp [h']

/-- RFC 1035 4.1.1, RFC 8906 1: octets shorter than a header, or a message
with QR set, are dropped by `Server::answer`, which leaves the server and
`out` as they were; with no reply the served octets meet `ServedOk` for any
responder that reads as `Dns.decode` does, on any transport and between any
endpoints. -/
theorem answer_short_or_response {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)
    (self : responder.Server M Z R B O S X) (on : responder.Transport) (query out : Slice U8)
    (ask : responder.Ask)
    (h : query.val.length < 12 ∨ 128 ≤ Dns.octet (wireOf query.val) 2) :
    responder.resolve.Server.answer MI self on query out ask = ok (.Dropped, self, out) ∧
      ∀ (p : Dns.Run.Responder), p.opq = false → ∀ t src dst,
        Dns.Run.ServedOk p ⟨t, src, dst, wireOf query.val, none, false⟩ := by
  have hlenw : (wireOf query.val).length = query.val.length := by simp [wireOf]
  constructor
  · unfold responder.resolve.Server.answer
    rw [names_octet_two]
    have hc : (decide (Slice.len query < 12#usize) || decide ((if h : 2 < query.val.length then
        query.val[2]'h else 0#u8) ≥ 128#u8)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rw [octet_two] at h
      rcases h with h | h
      · left; scalar_tac
      · right
        by_cases h2 : 2 < query.val.length
        · simp only [h2, ↓reduceDIte] at h ⊢
          simp only [ge_iff_le, UScalar.le_equiv]
          exact h
        · simp only [h2, ↓reduceDIte] at h; omega
    simp only [bind_tc_ok, bind_ok, hc, ↓reduceIte]
  · intro p hp t src dst
    have hno : ∀ q, Dns.decodeWith p.opq (wireOf query.val) = .ok q → q.header.qr = false → False := by
      intro q hq hqr
      rw [hp] at hq
      obtain ⟨h12, hh, -⟩ := DnsResponderOverflow.decode_header _ q hq
      rw [hh] at hqr
      simp only [Dns.decodeHeader] at hqr
      rcases h with h | h
      · omega
      · have : Dns.octet (wireOf query.val) 2 < 256 := by
          unfold Dns.octet; exact UInt8.toNat_lt _
        have h1 : Dns.octet (wireOf query.val) 2 / 128 % 2 = 1 := by omega
        simp [h1] at hqr
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ hreq
      dsimp only at hreq
      exfalso
      rcases hreq with ⟨h12, h0, -⟩ | ⟨h12, h0⟩ <;> rcases h with h | h <;> omega
    · intro _ q hq hqr _
      exact absurd (hno q hq hqr) id
    · intro _ q hq hqr _
      exact absurd (hno q hq hqr) id
    · intro rs rd rb hr
      cases hr

end DnsResponderAnswer
