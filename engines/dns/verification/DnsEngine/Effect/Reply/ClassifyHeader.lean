import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Reply.Truncation

/-! # `reply::classify_header`, the one place proofs read it

`classify_header` is what the header of a reply decides for lookup `p`
before its answer section is read: a truncated reply goes by the channel it
came on (`truncation`, RFC 2181 section 9); BADVERS to a query with OPT, or
an extension refused (`edns_refused`, RFC 6891 sections 6.1.3 and 6.2.2), is
an extension failure; another RCODE than NOERROR and NXDOMAIN is a server
fault; NOERROR and NXDOMAIN go on to the answer section.
`classify_header_effect` states a run as `ClassifyHeaderRun`, one
constructor per outcome; it is the only proof that unfolds
`reply.classify_header`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Reply

variable {B : Type} {R S A : Usize}

/-- What a run of `classify_header` decided, and the reads that decided it. -/
inductive ClassifyHeaderRun (octInst : message.Octets B) (p : Pending S A) (route : Route)
    (msg : message.Message B R) : reply.HeaderAction → Prop
  | truncated (tc : message.Message.truncated octInst msg = ok true) :
      ClassifyHeaderRun octInst p route msg (truncationOf route)
  | badvers {rcode : U16}
      (tc : message.Message.truncated octInst msg = ok false)
      (rc : message.Message.full_rcode octInst msg = ok rcode)
      (bad : rcode = 16#u16) (on : p.edns = true) :
      ClassifyHeaderRun octInst p route msg .EdnsFailure
  | refused {rcode : U16}
      (tc : message.Message.truncated octInst msg = ok false)
      (rc : message.Message.full_rcode octInst msg = ok rcode)
      (notBad : ¬ (rcode = 16#u16 ∧ p.edns = true))
      (refused : reply.edns_refused octInst p msg rcode = ok true) :
      ClassifyHeaderRun octInst p route msg .EdnsFailure
  | fault {rcode : U16}
      (tc : message.Message.truncated octInst msg = ok false)
      (rc : message.Message.full_rcode octInst msg = ok rcode)
      (notBad : ¬ (rcode = 16#u16 ∧ p.edns = true))
      (kept : reply.edns_refused octInst p msg rcode = ok false)
      (error : rcode ≠ 0#u16 ∧ rcode ≠ 3#u16) :
      ClassifyHeaderRun octInst p route msg .ServerFault
  | answer {rcode : U16}
      (tc : message.Message.truncated octInst msg = ok false)
      (rc : message.Message.full_rcode octInst msg = ok rcode)
      (notBad : ¬ (rcode = 16#u16 ∧ p.edns = true))
      (kept : reply.edns_refused octInst p msg rcode = ok false)
      (fine : rcode = 0#u16 ∨ rcode = 3#u16) :
      ClassifyHeaderRun octInst p route msg .Answer

private theorem classify_header_not_bad {rcode : U16} {p : Pending S A}
    (notBad : ¬ (rcode = 16#u16 ∧ p.edns = true)) :
    (decide (rcode = 16#u16) && p.edns) = false := by
  cases on : p.edns
  · simp
  · have : ¬ rcode = 16#u16 := fun h => notBad ⟨h, on⟩
    simp [this]

private theorem classify_header_of_run {octInst : message.Octets B} {p : Pending S A}
    {route : Route} {msg : message.Message B R} {act : reply.HeaderAction}
    (run : ClassifyHeaderRun octInst p route msg act) :
    reply.classify_header octInst p route msg = ok act := by
  cases run with
  | truncated tc =>
    unfold reply.classify_header
    simp only [tc, bind_ok, bind_tc_ok, ↓reduceIte, truncation_eq]
  | badvers tc rc bad on =>
    unfold reply.classify_header
    simp only [tc, rc, bad, on, bind_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte,
      decide_true, Bool.and_self]
  | refused tc rc notBad refused =>
    unfold reply.classify_header
    simp only [tc, rc, classify_header_not_bad notBad, refused, bind_ok, bind_tc_ok,
      Bool.false_eq_true, ↓reduceIte]
  | fault tc rc notBad kept error =>
    unfold reply.classify_header
    simp only [tc, rc, classify_header_not_bad notBad, kept, bind_ok, bind_tc_ok,
      Bool.false_eq_true, ↓reduceIte]
    simp [error.1, error.2]
  | answer tc rc notBad kept fine =>
    unfold reply.classify_header
    simp only [tc, rc, classify_header_not_bad notBad, kept, bind_ok, bind_tc_ok,
      Bool.false_eq_true, ↓reduceIte]
    rcases fine with h | h <;> simp [h]

private theorem run_of_classify_header {octInst : message.Octets B} {p : Pending S A}
    {route : Route} {msg : message.Message B R} {act : reply.HeaderAction}
    (h : reply.classify_header octInst p route msg = ok act) :
    ClassifyHeaderRun octInst p route msg act := by
  unfold reply.classify_header at h
  obtain ⟨tc, htc, h⟩ := bind_ok_inv h
  cases tc with
  | true =>
    simp only [↓reduceIte, truncation_eq] at h
    rw [← ok_inj h]
    exact .truncated htc
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rcode, rc, h⟩ := bind_ok_inv h
    by_cases bad : rcode = 16#u16 ∧ p.edns = true
    · simp only [bad.1, bad.2, decide_true, Bool.and_self, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .badvers htc rc bad.1 bad.2
    · simp only [classify_header_not_bad bad, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨ref, href, h⟩ := bind_ok_inv h
      cases ref with
      | true =>
        simp only [↓reduceIte] at h
        rw [← ok_inj h]
        exact .refused htc rc bad href
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases error : rcode ≠ 0#u16 ∧ rcode ≠ 3#u16
        · have he : ((rcode != 0#u16) && (rcode != 3#u16)) = true := by
            simp [bne_iff_ne, error.1, error.2]
          simp only [he, ↓reduceIte] at h
          rw [← ok_inj h]
          exact .fault htc rc bad href error
        · have fine : rcode = 0#u16 ∨ rcode = 3#u16 := by
            by_cases h0 : rcode = 0#u16
            · exact Or.inl h0
            · refine Or.inr ?_
              by_contra h3
              exact error ⟨h0, h3⟩
          have he : ((rcode != 0#u16) && (rcode != 3#u16)) = false := by
            rcases fine with f | f <;> simp [f]
          simp only [he, Bool.false_eq_true, ↓reduceIte] at h
          rw [← ok_inj h]
          exact .answer htc rc bad href fine

/-- The effect lemma of `reply::classify_header`. -/
theorem classify_header_effect (octInst : message.Octets B) (p : Pending S A) (route : Route)
    (msg : message.Message B R) (act : reply.HeaderAction) :
    reply.classify_header octInst p route msg = ok act ↔
      ClassifyHeaderRun octInst p route msg act :=
  ⟨run_of_classify_header, classify_header_of_run⟩

end DnsEffect.Reply
