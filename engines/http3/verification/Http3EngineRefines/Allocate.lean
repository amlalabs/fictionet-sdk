import Http3EngineRefines.Allocation

/-! # Application stream allocation

An application asks for a stream (`CoreStep.allocate`, RFC 9000 sections
2.1 and 4.6, RFC 9114 section 6.2). -/

open Aeneas Aeneas.Std Result
open TableProofs (Distinct)
open fictionet_engine_http3 (Http3)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

theorem slot_none (o : Option U64) (x : Option Nat) (h : x = o.map (·.val)) (hn : o.isSome = false) :
    x = none := by
  subst h; cases o <;> simp_all

theorem slot_some (o : Option U64) (x : Option Nat) (h : x = o.map (·.val)) (hs : o.isSome = true) :
    x ≠ none := by
  subst h; cases o <;> simp_all

theorem req_none (o : Option fictionet_engine_http3.OpenRequest) (x : Option Http3Stream.OpenRequest)
    (h : x = o.map request) (hn : o.isSome = false) : x = none := by
  subst h; cases o <;> simp_all

/-- The engine with its ticket counter replaced. -/
def ticketed (t : Engine ROWS LOWER UPPER) (i : U64) (b : Bool) : Engine ROWS LOWER UPPER :=
  { t with next_ticket := i, tickets_spent := b }

/-- One ticket spent: the counter plus one, kept in the engine as the next
ticket or, past the last one, as every ticket spent. -/
theorem spend_ticket_spec (t : Engine ROWS LOWER UPPER) (hspent : t.tickets_spent = false) :
    ∃ i b, Http3.spend_ticket t = ok (ticketed t i b) ∧
      (if b then Http3Stream.counterBound else i.val) = t.next_ticket.val + 1 := by
  unfold Http3.spend_ticket
  by_cases hmax : t.next_ticket = core.num.U64.MAX
  · refine ⟨t.next_ticket, true, by simp only [eq_true hmax, ↓reduceIte, ticketed], ?_⟩
    have := congrArg (·.val) hmax
    simp only [max_val] at this
    simp [this, Http3Stream.counterBound]
  · have hlt : t.next_ticket.val + 1 < 2 ^ 64 := by
      have := t.next_ticket.hmax
      have hne : t.next_ticket.val ≠ 2 ^ 64 - 1 := by
        intro e; apply hmax; apply UScalar.eq_of_val_eq; rw [e, max_val]
      scalar_tac
    obtain ⟨n1, hn1, hn1v⟩ := u64_add t.next_ticket 1#u64 (by simpa using hlt)
    refine ⟨n1, t.tickets_spent, by simp only [eq_false hmax, ↓reduceIte, hn1, bind_ok, ticketed], ?_⟩
    simp [hspent, hn1v]

/-- `CoreStep.allocate`: the request for an application stream. -/
theorem allocate_took (h : Rel c s a) (room : a.lower.length < LOWER.val)
    (d : fictionet_engine_http3.Direction) :
    ∃ b s', Http3.allocate s d = ok (b, s') ∧ Took c s a (.allocate (direction d)) b s' := by
  unfold Http3.allocate
  cases d with
  | Bidi =>
    simp only [holds_some_spec, Http3.pending, Http3.available, holds_any_request_spec,
      client_spec, bind_ok]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩ := hc
      have hv : Http3Engine.CanAllocate c a .bidi := by
        refine ⟨slot_some _ _ h.localControl h1, ?_, req_none _ _ h.applicationBidi h3,
          slot_none _ _ h.availableBidi h4, (fun e => by cases e), fun _ => ⟨?_, h.peerGoaway, ?_⟩⟩
        · rw [h.ticket, h2]; simp [Http3Stream.counterBound]; have := s.next_ticket.hmax; scalar_tac
        · rw [h.config.role]; exact h5
        · rw [h.originUsable]; exact h6
      have htick : a.nextOpenTicket = s.next_ticket.val := by rw [h.ticket, h2]; rfl
      obtain ⟨i, b, hst, hibv⟩ := spend_ticket_spec
        { s with application_bidi := some ⟨s.epoch, s.next_ticket, .Bidi⟩ } h2
      have h0 : Rel c (ticketed { s with application_bidi := some ⟨s.epoch, s.next_ticket, .Bidi⟩ } i b)
          { { a with applicationBidi := some (Http3Engine.applicationRequest a .bidi) } with
            nextOpenTicket := a.nextOpenTicket + 1 } :=
        { h with
          applicationBidi := by
            simp [ticketed, Http3Engine.applicationRequest, request, direction, h.epoch, htick]
          ticket := by
            show a.nextOpenTicket + 1 = (if b then Http3Stream.counterBound else i.val)
            rw [hibv, htick] }
      obtain ⟨dq, hdq, hr⟩ := command_rel h0 room (.RequestOpen ⟨s.epoch, s.next_ticket, .Bidi⟩) rfl
      refine ⟨true, { ticketed { s with application_bidi := some ⟨s.epoch, s.next_ticket, .Bidi⟩ } i b with lower := dq }, ?_, took_step (.allocate a .bidi hv) ?_⟩
      · simp only [Http3.set_pending, hst, bind_ok]
        rw [hdq]; simp only [bind_ok]
      · convert hr using 2
        simp [Http3Engine.allocate, Http3Engine.applicationRequest, lower, request, direction,
          h.epoch, htick]
    · exact ⟨false, s, rfl, took_refused⟩
  | Uni =>
    simp only [holds_some_spec, Http3.pending, Http3.available, holds_any_request_spec, bind_ok]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true, Bool.or_eq_true] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩ := hc
      have hv : Http3Engine.CanAllocate c a .uni := by
        refine ⟨slot_some _ _ h.localControl h1, ?_, req_none _ _ h.applicationUni h3,
          slot_none _ _ h.availableUni h4, fun _ => ⟨req_none _ _ h.opening h5, ?_⟩, (fun e => by cases e)⟩
        · rw [h.ticket, h2]; simp [Http3Stream.counterBound]; have := s.next_ticket.hmax; scalar_tac
        · intro hdr
          have hd : s.config.decoder_required = true := by rw [h.config.decoder]; simpa using hdr
          rcases h6 with h6 | h6
          · rw [hd] at h6; cases h6
          · exact slot_some _ _ h.localDecoder h6
      have htick : a.nextOpenTicket = s.next_ticket.val := by rw [h.ticket, h2]; rfl
      obtain ⟨i, b, hst, hibv⟩ := spend_ticket_spec
        { s with application_uni := some ⟨s.epoch, s.next_ticket, .Uni⟩ } h2
      have h0 : Rel c (ticketed { s with application_uni := some ⟨s.epoch, s.next_ticket, .Uni⟩ } i b)
          { { a with applicationUni := some (Http3Engine.applicationRequest a .uni) } with
            nextOpenTicket := a.nextOpenTicket + 1 } :=
        { h with
          applicationUni := by
            simp [ticketed, Http3Engine.applicationRequest, request, direction, h.epoch, htick]
          ticket := by
            show a.nextOpenTicket + 1 = (if b then Http3Stream.counterBound else i.val)
            rw [hibv, htick] }
      obtain ⟨dq, hdq, hr⟩ := command_rel h0 room (.RequestOpen ⟨s.epoch, s.next_ticket, .Uni⟩) rfl
      refine ⟨true, { ticketed { s with application_uni := some ⟨s.epoch, s.next_ticket, .Uni⟩ } i b with lower := dq }, ?_, took_step (.allocate a .uni hv) ?_⟩
      · simp only [Http3.set_pending, hst, bind_ok]
        rw [hdq]; simp only [bind_ok]
      · convert hr using 2
        simp [Http3Engine.allocate, Http3Engine.applicationRequest, lower, request, direction,
          h.epoch, htick]
    · exact ⟨false, s, rfl, took_refused⟩

end Http3EngineRefines
