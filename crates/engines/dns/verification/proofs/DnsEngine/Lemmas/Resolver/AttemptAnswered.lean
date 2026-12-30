import DnsEngine.Effect.Route.Same
import DnsEngine.Lemmas.Names.WithCase
import DnsEngine.Lemmas.Resolver.Answers
import DnsEngine.Lemmas.Resolver.Asks

/-! # Whether a reply answers one query of a lookup -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

/-- `reply` answers the query `a` for `question` on the way it was sent. -/
def AnswersAttempt (question : Question) (a : lookup.Attempt) (route : fictionet_engine_dns.Route)
    (m : Dns.Message) (octets : Nat) : Prop :=
  wayOf a.route = wayOf route ∧ ∃ s, SentBy question a s ∧ Answers s (wayOf route) m octets

private theorem same_way (a b : fictionet_engine_dns.Route) :
    routeSame a b = true ↔ wayOf a = wayOf b := by
  cases a with
  | Udp host server =>
    cases b with
    | Udp => simp only [routeSame, wayOf, Bool.and_eq_true, decide_eq_true_eq, Route.udp.injEq,
        DnsEngineConfig.endpoint_inj]
    | Tcp => simp [routeSame, wayOf]
  | Tcp key =>
    cases b with
    | Udp => simp [routeSame, routeIsTcp, wayOf]
    | Tcp other =>
      simp only [routeSame, routeIsTcp, wayOf, decide_eq_true_eq, Route.tcp.injEq]
      exact eq_comm.trans (UScalar.eq_equiv ..)

private theorem takes_eq (a : lookup.Attempt) (octets : Usize) {s : Sent} (opt : s.payload = a.opt) :
    lookup.Attempt.takes a octets = ok (decide (octets.val ≤ offered s (wayOf a.route))) := by
  cases route : a.route with
  | Tcp key =>
    simp [lookup.Attempt.takes, offered, wayOf, route]
    rfl
  | Udp host server =>
    cases size : a.opt with
    | none => simp [lookup.Attempt.takes, offered, wayOf, opt, route, size]
    | some bytes =>
      simp only [lookup.Attempt.takes, offered, wayOf, opt, route, size]
      split <;> simp <;> scalar_tac

variable {octets : Slice U8} {msg : message.Message} {m : Dns.Message}

/-- The ID and the number of questions of a read message. -/
private theorem counts_ok (read : ReadFrom octets msg m) :
    (∃ id, message.Message.id msg = ok id ∧ m.header.id = DnsQueryWire.u16Fin id) ∧
      ∃ count, message.Message.question_count msg = ok count ∧ count.val = m.question.length := by
  have least : 12 ≤ msg.octets.val.length := read.holds.same ▸ read.holds.least
  obtain ⟨id, readId, isId⟩ := be16_reads (octets := msg.octets) (at_ := 0#usize) (by simp; omega)
  obtain ⟨count, readCount, isCount⟩ :=
    be16_reads (octets := msg.octets) (at_ := 4#usize) (by simp; omega)
  refine ⟨⟨id, readId, Fin.ext ?_⟩, count, readCount, isCount.trans read.header.2.symm⟩
  have := id.hBounds
  simp only [UScalarTy.numBits] at this
  rw [read.header.1]
  simp only [Dns.decodeHeader, Dns.bits, DnsQueryWire.u16Fin]
  exact (congrArg (· % 2 ^ 16) isId.symm).trans (Nat.mod_eq_of_lt this)

/-- `Attempt::answered` for a standard response. -/
theorem attempt_answered_ok (read : ReadFrom octets msg m) (response : m.header.qr = true)
    (standard : m.header.opcode = 0) {question : Question}
    (named : ∃ n, Dns.Name.Valid n ∧ DnsQueryWire.nameOf question = Dns.Name.flat n)
    (a : lookup.Attempt) (route : fictionet_engine_dns.Route) :
    ∃ b, lookup.Attempt.answered a route msg question = ok b ∧
      (b = true ↔ AnswersAttempt question a route m octets.val.length) := by
  obtain ⟨cased, casing⟩ : ∃ cased, names.Name.with_case question.name a.draw.case = ok cased :=
    ⟨_, DnsEffect.Names.with_case_eq _ _⟩
  obtain ⟨n, -, flat⟩ :=
    DnsEngineNames.with_case_preserves_valid _ cased _ casing named
  let s : Sent := ⟨a.draw.id, DnsQueryWire.nameOf { question with «name» := cased }, question.qtype,
    question.qclass, a.opt⟩
  have single : AnswersAttempt question a route m octets.val.length ↔
      wayOf a.route = wayOf route ∧ Answers s (wayOf route) m octets.val.length := by
    refine and_congr_right fun _ => ⟨?_, fun answers => ⟨s, ⟨cased, casing, rfl⟩, answers⟩⟩
    rintro ⟨_, ⟨cased', casing', rfl⟩, answers⟩
    obtain rfl := ok_inj (casing.symm.trans casing')
    exact answers
  rw [single, answers_iff (n := n) flat]
  obtain ⟨⟨id, readId, isId⟩, count, readCount, isCount⟩ := counts_ok read
  have takes : lookup.Attempt.takes a (Slice.len msg.octets) =
      ok (decide (octets.val.length ≤ offered s (wayOf a.route))) := by
    rw [takes_eq a _ (s := s) rfl, Slice.len_val, Slice.length, read.holds.same]
  have sameId : m.header.id = DnsQueryWire.u16Fin s.id ↔ a.draw.id = id := by
    rw [isId]
    simp [DnsQueryWire.u16Fin, UScalar.eq_equiv, s, eq_comm]
  simp only [lookup.Attempt.answered, route_same_eq, readId, message.Message.size, takes, bind_ok]
  rw [sameId]
  simp only [response, standard, true_and]
  split
  · rename_i differ
    refine ⟨false, rfl, iff_of_false nofun fun ⟨way, sameId, size, _⟩ => ?_⟩
    simp [(same_way _ _).2 way, sameId, way, size] at differ
  rename_i same
  simp only [Bool.or_eq_true, not_or, bne_iff_ne, decide_eq_true_eq, not_not, ne_eq] at same
  obtain ⟨⟨way, sameId⟩, size⟩ := same
  have way := (same_way _ _).1 way
  rw [readCount, bind_ok]
  rw [way] at size
  simp only [way, sameId, size, true_and]
  split
  · have none_ : m.question = [] := List.length_eq_zero_iff.1 isCount.symm
    cases route <;> simp [Route.is_udp, none_, wayOf]
  · obtain ⟨q, one⟩ := List.length_eq_one_iff.1 isCount.symm
    rw [casing, bind_ok]
    obtain ⟨b, asks, iff⟩ := asks_ok read one { question with «name» := cased }
    exact ⟨b, asks, iff.trans (by simp [one, s])⟩
  · rename_i no yes
    refine ⟨false, rfl, iff_of_false nofun ?_⟩
    rintro (⟨none_, -⟩ | ⟨q, one, -⟩)
    · exact no (UScalar.eq_of_val_eq (by rw [isCount, none_]; rfl))
    · exact yes (UScalar.eq_of_val_eq (by rw [isCount, one]; rfl))

/-- `lookup::answered` gives the place of a query that the reply answers. -/
theorem lookup_answered_ok (read : ReadFrom octets msg m) (response : m.header.qr = true)
    (standard : m.header.opcode = 0) {question : Question}
    (named : ∃ n, Dns.Name.Valid n ∧ DnsQueryWire.nameOf question = Dns.Name.flat n)
    {attempts : Slice lookup.Attempt} {route : fictionet_engine_dns.Route} {found : Option Usize}
    (run : lookup.answered attempts route msg question = ok found) :
    (∃ place a, found = some place ∧ attempts.val[place.val]? = some a ∧
      AnswersAttempt question a route m octets.val.length) ∨
    found = none ∧ ∀ a ∈ attempts.val, ¬ AnswersAttempt question a route m octets.val.length := by
  refine first_row (fun i below r run => ?_) (fun i r past run => ?_) run
  · rw [lookup.answered_loop.eq_def] at run
    simp only [show i < Slice.len attempts by simpa using below, ↓reduceIte, bind_ok,
      index_eq attempts i below] at run
    obtain ⟨b, one, run⟩ := bind_ok_inv run
    obtain ⟨_, one', answers⟩ := attempt_answered_ok read response standard named
      attempts.val[i.val] route
    obtain rfl := ok_inj (one'.symm.trans one)
    rw [← answers]
    split at run
    · exact .inl ⟨‹_›, (ok_inj run).symm⟩
    · exact .inr ⟨‹_›, bind_ok_inv run⟩
  · rw [lookup.answered_loop.eq_def] at run
    simpa [past, eq_comm] using run

end DnsResolver
