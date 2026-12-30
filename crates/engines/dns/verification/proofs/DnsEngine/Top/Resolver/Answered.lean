import DnsEngine.Effect.Resolver.Slots
import DnsEngine.Lemmas.Resolver.AttemptAnswered

/-! # Which query a reply answers -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} (mem : resolver.Memory M L S T C R D P)

/-- The loop over the lookups gives, from `first` on, a query that the reply answers. -/
private def Gives (t : Tables) (set : resolver.Settings) (route : fictionet_engine_dns.Route)
    (m : Dns.Message) (octets first : Nat) (found : Option (Usize × Usize)) : Prop :=
  (∃ slot place row a, found = some (slot, place) ∧ t.Going slot row ∧
    (t.attemptsOf set slot row)[place.val]? = some a ∧
    AnswersAttempt row.question a route m octets) ∨
  found = none ∧ ∀ (slot : Usize) row a, first ≤ slot.val → t.Going slot row →
    a ∈ t.attemptsOf set slot row → ¬ AnswersAttempt row.question a route m octets

variable {mem} in
private theorem answered_loop_gives {r : resolver.Resolver M L S T C R D P} {t : Tables}
    (tables : TablesOf mem r t) {route : fictionet_engine_dns.Route} {octets : Slice U8}
    {msg : message.Message} {m : Dns.Message} (read : ReadFrom octets msg m)
    (response : m.header.qr = true) (standard : m.header.opcode = 0)
    (named : ∀ slot row, t.Going slot row → ∃ n, Dns.Name.Valid n ∧
      DnsQueryWire.nameOf row.question = Dns.Name.flat n)
    {found : Option (Usize × Usize)} (slot : Usize)
    (run : resolver.Resolver.answered_loop mem r.opened r.now r.draw r.oldest r.settings r.lookups
      r.servers r.attempts r.connections r.round_trips r.addresses r.ports route msg.octets
      msg.records msg.question_at msg.question_end msg.answers msg.authorities msg.additionals
      t.lookups slot = ok found) :
    Gives t r.settings route m octets.val.length slot.val found := by
  rw [resolver.Resolver.answered_loop.eq_def] at run
  by_cases below : slot < Slice.len t.lookups
  swap
  · rw [ite_eq_right below] at run
    refine .inr ⟨(ok_inj run).symm, fun k row _ from_ going => ?_⟩
    have := (List.getElem?_eq_some_iff.1 going.1).1
    scalar_tac
  have inside : slot.val < t.lookups.val.length := by simpa using below
  have here := List.getElem?_eq_getElem inside
  obtain ⟨next, step, isNext⟩ := Loop.loopIndex_next slot (Slice.len t.lookups) below
  -- When no query of the lookup at `slot` fits, the rest of the loop answers.
  have pass : (∀ row a, t.Going slot row → a ∈ t.attemptsOf r.settings slot row →
      ¬ AnswersAttempt row.question a route m octets.val.length) →
      Gives t r.settings route m octets.val.length next.val found →
      Gives t r.settings route m octets.val.length slot.val found := fun none_ later =>
    later.imp_right fun ⟨is_, later⟩ => ⟨is_, fun k row a from_ going => by
      rcases Nat.eq_or_lt_of_le from_ with same | after
      · obtain rfl := UScalar.eq_of_val_eq same
        exact none_ row a going
      · exact later k row a (by omega) going⟩
  simp only [below, ↓reduceIte, index_eq t.lookups slot inside, bind_ok, step] at run
  generalize t.lookups.val[slot.val] = row at here run
  cases state : row.state with
  | Live =>
    simp only [state, bind_ok, ↓reduceIte] at run
    obtain ⟨attempts, isAttempts, run⟩ := bind_ok_inv run
    have isAttempts := attempts_of_val tables here isAttempts
    obtain ⟨one, isOne, run⟩ := bind_ok_inv run
    rcases lookup_answered_ok read response standard (named _ _ ⟨here, state⟩) isOne with
      ⟨place, a, rfl, at_, fits⟩ | ⟨rfl, none_⟩
    · exact .inl ⟨slot, place, row, a, (ok_inj run).symm, ⟨here, state⟩, isAttempts ▸ at_, fits⟩
    · refine pass (fun other a going mem => ?_)
        (answered_loop_gives tables read response standard named next run)
      obtain rfl := Option.some.inj (here.symm.trans going.1)
      exact none_ a (isAttempts ▸ mem)
  | _ =>
    simp only [state, bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    refine pass (fun other a going => ?_)
      (answered_loop_gives tables read response standard named next run)
    obtain rfl := Option.some.inj (here.symm.trans going.1)
    exact absurd (state.symm.trans going.2) nofun
termination_by t.lookups.val.length - slot.val

/-- RFC 5452 9.1 and RFC 7766 7: a reply is given to a lookup that goes on, for a query
of it that the reply answers on the way it was sent (`Answers`), and is turned down only
when there is no such query. -/
def FindsQuery (mem : resolver.Memory M L S T C R D P)
    (answered : resolver.Resolver M L S T C R D P → fictionet_engine_dns.Route →
      message.Message → Result (Option (Usize × Usize))) : Prop :=
  ∀ (r : resolver.Resolver M L S T C R D P) (t : Tables), TablesOf mem r t →
    ∀ (route : fictionet_engine_dns.Route) (octets : Slice U8) (msg : message.Message)
      (m : Dns.Message), ReadFrom octets msg m →
    (∀ slot row, t.Going slot row → ∃ n, Dns.Name.Valid n ∧
      DnsQueryWire.nameOf row.question = Dns.Name.flat n) →
    ∀ found : Option (Usize × Usize), answered r route msg = ok found →
    let answers := fun slot row a => t.Going slot row ∧ a ∈ t.attemptsOf r.settings slot row ∧
      wayOf a.route = wayOf route ∧
      ∃ s, SentBy row.question a s ∧ Answers s (wayOf route) m octets.val.length
    match found with
    | some (slot, place) => ∃ row a, answers slot row a ∧
        (t.attemptsOf r.settings slot row)[place.val]? = some a
    | none => ∀ slot row a, ¬ answers slot row a

theorem answered_rfc : FindsQuery mem (resolver.Resolver.answered mem) := by
  intro r t tables route octets msg m read named found run answers
  obtain ⟨code, isOpcode, opcodeVal⟩ := opcode_ok read
  simp only [resolver.Resolver.answered, response_ok read, isOpcode, tables.lookups, bind_ok] at run
  split at run
  · rename_i other
    obtain rfl := ok_inj run
    rintro slot row a ⟨-, -, -, s, -, ⟨n, -, fits⟩, standard, -⟩
    have response : m.header.qr = true := by
      cases route with
      | Udp => exact fits.2.1
      | Tcp => exact fits.1
    have : code = 0#u8 := UScalar.eq_of_val_eq (by simp [opcodeVal, standard])
    simp [response, this] at other
  · rename_i standard
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, bne_eq_false_iff_eq] at standard
    rcases answered_loop_gives tables read (by simpa using standard.1)
      (Fin.ext (by rw [← opcodeVal, standard.2]; rfl)) named 0#usize run with
      ⟨slot, place, row, a, rfl, going, at_, fits⟩ | ⟨rfl, none_⟩
    · exact ⟨row, a, ⟨going, List.mem_of_getElem? at_, fits⟩, at_⟩
    · exact fun slot row a ⟨going, mem, fits⟩ => none_ slot row a (Nat.zero_le _) going mem fits

end DnsResolver
