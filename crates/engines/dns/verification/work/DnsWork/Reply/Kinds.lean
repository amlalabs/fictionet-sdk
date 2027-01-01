import DnsEngine.Lemmas.Responder.Lookup.Exact.Dname
import DnsWork.Reply.Filling

/-! # The TYPEs of the records that an answer names hosts with

A query of TYPE `*` over UDP is answered with the records of one TYPE. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore
open DnsResponderLookupExact (AnsweredSpec)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s : responder.Server M Z R B O S X}

/-- The most TYPEs of records with hosts that one try of a query can add. -/
def mostKinds (qtype : U16) (any : responder.write.AnyAnswer) : Nat :=
  if qtype = responder.resolve.ANY then
    match any with
    | .All => 6
    | .One none => 1
    | .One (some kind) => if kind.val ∈ hostTypes then 1 else 0
  else 6

theorem mostKinds_le (qtype : U16) (any : responder.write.AnyAnswer) : mostKinds qtype any ≤ 6 := by
  unfold mostKinds
  repeat' split
  all_goals decide

theorem selects_held (good : StoreGood MI config s) {z : Nat} {y : Dns.RR} (mem : y ∈ zoneRRs MI s z) {wanted : U16} (type : y.type.val = wanted.val)
    {kind : Nat} (selects : Dns.QuestionSelectsType wanted.val kind) : kind = wanted.val := by
  obtain ⟨j, inRows, -, rr⟩ := (mem_zoneRRs MI s z y).mp mem
  obtain ⟨y', rowOk⟩ := good.rows _ (List.getElem_mem inRows)
  have isType := rowOk.kind
  rw [← fin16_val, ← (rrOf_fields rr).1, type] at isType
  have := isType.not_qtype
  unfold Dns.QuestionSelectsType Dns.RRType.any Dns.RRType.mailb Dns.RRType.maila at selects
  omega

theorem answered_kinds (good : StoreGood MI config s) {z : Usize} {qtype : U16} {any : responder.write.AnyAnswer} {n : Dns.Name} {wanted : U16}
    (answered : AnsweredSpec (zoneRRs MI s z.val) qtype any n wanted) :
    ∃ kinds, kinds.card ≤ mostKinds qtype any ∧ HostKinds MI s z n (Dns.QuestionSelectsType wanted.val) kinds := by
  cases answered with
  | keep keep =>
    refine ⟨hostTypes, ?_, fun _ _ _ => id⟩
    rcases keep with other | rfl
    · simp [mostKinds, other, hostTypes]
    · unfold mostKinds; split <;> decide
  | empty one none_ => exact ⟨∅, by simp, fun y mem taken => absurd taken.1 (none_ y mem)⟩
  | @held kind y _ isAny one mem owner type kindIs =>
    refine ⟨hostTypes.filter (· = wanted.val), ?_, fun y' _ taken host => Finset.mem_filter.mpr ⟨host, selects_held good mem type taken.2⟩⟩
    rw [Finset.filter_eq', one, isAny]
    cases kind with
    | none => split <;> simp [mostKinds]
    | some => obtain rfl := kindIs _ rfl; split <;> simp [mostKinds, *]

end DnsWork
