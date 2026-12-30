import DnsEngine.Lemmas.Resolver.AtNameRuns
import DnsEngine.Lemmas.Resolver.WithoutData

/-! # The run of `Message::follow` -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

/-- Where the aliases of the answers led, and what the reply holds there. -/
def Walked (q : Dns.Question) (m : Dns.Message) : message.Found → Prop
  | .Data nm => ∃ k e, Way q m.answer k q.qname e ∧ IsName nm e ∧ ShowsAt q m.answer e .Data
  | .NameError => False
  | .NoData => ∃ k e, Way q m.answer k q.qname e ∧ ShowsAt q m.answer e .Nothing ∧
      (Has q.qclass Dns.RRType.soa m.authority ∨ k = 0 ∧ ¬ Has q.qclass Dns.RRType.ns m.authority)
  | .Loop => ∃ e, Way q m.answer (m.answer.length + 1) q.qname e
  | .LeadsTo nm => ∃ k e, Way q m.answer (k + 1) q.qname e ∧ IsName nm e ∧
      ShowsAt q m.answer e .Nothing ∧ ¬ Has q.qclass Dns.RRType.soa m.authority
  | .Bizarre => (∃ k e, Way q m.answer k q.qname e ∧ Odd q m.answer e) ∨
      ShowsAt q m.answer q.qname .Nothing ∧ ¬ Has q.qclass Dns.RRType.soa m.authority ∧
        Has q.qclass Dns.RRType.ns m.authority

theorem follow_walked {msg : message.Message} {q : Question} {n : Dns.Name} {m : Dns.Message}
    (short : msg.octets.length ≤ 65535) (named : IsName q.name n)
    (answers : msg.answers.val = m.answer.length)
    (answerRows : ∀ (k : Nat) a, m.answer[k]? = some a →
      ∃ row, msg.records.val[k]? = some row ∧ IsRecord msg.octets row a)
    (authorities : msg.authorities.val = m.authority.length)
    (authorityRows : ∀ (k : Nat) a, m.authority[k]? = some a → ∃ row,
      msg.records.val[msg.answers.val + k]? = some row ∧ IsRecord msg.octets row a)
    (fits : msg.answers.val + msg.authorities.val ≤ Usize.max) :
    ∃ found, message.Message.follow msg q = ok found ∧ Walked (askedAt q n) m found := by
  suffices ∀ rest k (left : Usize) nm e, Way (askedAt q n) m.answer k n e → IsName nm e →
      left.val = rest → k + rest = m.answer.length →
      ∃ found, message.Message.follow_loop msg.octets msg.records msg.question_at msg.question_end
        msg.answers msg.authorities msg.additionals q.name q.qtype q.qclass nm left
        (decide (0 < k)) = ok found ∧ Walked (askedAt q n) m found from
    this _ 0 msg.answers q.name n (.here n) named rfl (by omega)
  intro rest
  induction rest using Nat.strongRecOn with
  | _ rest ih =>
  intro k left nm e way named isLeft all
  obtain ⟨here, run, shows_⟩ := at_name_shows (q := q) (n := n) short named answers answerRows
  rw [message.Message.follow_loop.eq_def, run, bind_ok]
  cases here with
  | Data => exact ⟨.Data nm, rfl, k, e, way, named, shows_⟩
  | Bizarre => exact ⟨.Bizarre, rfl, .inl ⟨k, e, way, shows_⟩⟩
  | Alias target =>
    obtain ⟨t, isTarget, alias_⟩ := shows_
    by_cases none_ : left = 0#usize
    · refine ⟨.Loop, ite_eq_left none_, t, ?_⟩
      rw [none_] at isLeft
      rw [← all, ← isLeft]
      exact way.snoc alias_
    · have more : 0 < left.val := Nat.pos_of_ne_zero fun zero => none_ (UScalar.eq_of_val_eq zero)
      obtain ⟨less, step, isLess⟩ := usize_pred left more
      obtain ⟨found, run, walked⟩ := ih less.val (by omega) (k + 1) less target t
        (way.snoc alias_) isTarget rfl (by omega)
      exact ⟨found, by simpa [none_, step] using run, walked⟩
  | Nothing =>
    refine ⟨_, without_data_eq (msg := msg) authorities authorityRows fits, ?_⟩
    split
    · rename_i soa
      exact ⟨k, e, way, shows_, .inl soa⟩
    rename_i noSoa
    cases way with
    | here =>
      simp only [lt_self_iff_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i servers
        exact .inr ⟨shows_, noSoa, servers⟩
      · rename_i none_
        exact ⟨0, _, .here _, shows_, .inr ⟨rfl, none_⟩⟩
    | on alias_ rest =>
      simp only [Nat.zero_lt_succ, decide_true, ↓reduceIte]
      exact ⟨_, e, .on alias_ rest, named, shows_, noSoa⟩

end DnsResolver
