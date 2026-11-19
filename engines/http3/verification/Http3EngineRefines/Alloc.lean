import Http3EngineRefines.Startup

/-! # Local allocation

Both sides of `prepare_live` for `allocate` and `abandonAllocation` (RFC
9000 sections 2.1 and 4.6; RFC 9114 section 6.2). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- The engine with its ticket counter replaced. -/
def ticketed (t : Engine ROWS LOWER UPPER) (i : U64) (b : Bool) : Engine ROWS LOWER UPPER :=
  { t with next_ticket := i, tickets_spent := b }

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

theorem tickets_iff (h : Core c s a) :
    s.tickets_spent = false ↔ a.nextOpenTicket < Http3Stream.counterBound := by
  rw [h.ticket]
  cases s.tickets_spent
  · simp [Http3Stream.counterBound]; have := s.next_ticket.hmax; scalar_tac
  · simp

theorem req_isNone (o : Option fictionet_engine_http3.OpenRequest) (x : Option Http3Stream.OpenRequest)
    (h : x = o.map request) : o.isSome = false ↔ x = none := by
  subst h; cases o <;> simp

theorem slot_isNone (o : Option U64) (x : Option Nat) (h : x = o.map (·.val)) :
    o.isSome = false ↔ x = none := by
  subst h; cases o <;> simp

theorem allocate_lower_flag (h : Core c s a) (htick : a.nextOpenTicket = s.next_ticket.val)
    (d : fictionet_engine_http3.Direction) :
    Output.Mandatory (lower c (.RequestOpen ⟨s.epoch, s.next_ticket, d⟩)) = false := by
  simp only [lower, Output.Mandatory, request, decide_eq_false_iff_not, not_lt]
  rw [← htick]; exact h.ticketFloor

theorem live_allocate_bidi (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a (.allocate .bidi)) :
    ∃ o, Http3.prepare_live s (.Allocate .Bidi) = ok o ∧ Prepared c s a (.allocate .bidi) o := by
  simp only [Http3.prepare_live, Http3.prepare_allocate, holds_some_spec, Http3.pending, Http3.available,
    holds_any_request_spec, client_spec, bind_ok]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true] at hc
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨h5, hg⟩, h6⟩ := hc
    have valid : Http3Engine.CanAllocate c a .bidi :=
      ⟨slot_some _ _ h.localControl h1, (tickets_iff h.toCore).mp h2,
        (req_isNone _ _ h.applicationBidi).mp h3, (slot_isNone _ _ h.availableBidi).mp h4,
        (fun e => by cases e), fun _ => ⟨by rw [h.config.role]; exact h5,
          by rw [h.peerGoaway]; cases hp : s.peer_goaway <;> simp_all,
          by rw [h.originUsable]; exact h6⟩⟩
    have htick : a.nextOpenTicket = s.next_ticket.val := by rw [h.ticket, h2]; rfl
    obtain ⟨ch, hch, hA, hM, hU⟩ := plus_application_spec h 1#u64 (by simp)
    let r : fictionet_engine_http3.OpenRequest := ⟨s.epoch, s.next_ticket, .Bidi⟩
    have hr : request r = Http3Engine.applicationRequest a .bidi := by
      simp [r, request, Http3Engine.applicationRequest, h.epoch, htick, direction]
    have hman := allocate_lower_flag h.toCore htick .Bidi
    have hman1 : Output.Mandatory (lower c (.RequestOpen r)) = false := hman
    have hman2 : Output.Mandatory (Http3Engine.Lower.requestOpen (request r)) = false := hman
    let mid : Http3Engine.Connection :=
      { { a with applicationBidi := some (request r) } with nextOpenTicket := a.nextOpenTicket + 1 }
    have hall : Http3Engine.allocate a .bidi = Http3Engine.emit mid [lower c (.RequestOpen r)] [] := by
      simp [Http3Engine.allocate, mid, hr, lower]
    have core := Http3Engine.CoreStep.allocate (c := c) a .bidi valid
    rw [hall] at core
    rw [hch, bind_ok]
    refine ⟨some (.Allocate r, ch), rfl,
      some_of h closed ready core (Or.inl closed) ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl, ?_, ?_⟩ fun bnd => ?_⟩
    · simp only [mid, Http3Engine.emit, app_snoc, hman1, hA, h.application]; simp [Output.lower, lower]
    · simp only [mid, Http3Engine.emit, man_snoc, hman1, hM, h.mandatory]; simp [Output.deferred]
    · simp only [mid, Http3Engine.emit, List.append_nil, hU]; exact h.upperCharge
    · simp only [mid, Http3Engine.emit, items_snoc, hman1, hA, h.applicationItems]; try simp
    · simp only [mid, Http3Engine.emit, List.append_nil, hU]; exact h.upperItems
    · obtain ⟨i, bb, hst, hibv⟩ := spend_ticket_spec { s with application_bidi := some r } h2
      have h0 : Core c (ticketed { s with application_bidi := some r } i bb) mid :=
        { h.toCore with
          applicationBidi := rfl
          ticket := by
            show a.nextOpenTicket + 1 = (if bb then Http3Stream.counterBound else i.val)
            rw [hibv, htick]
          ticketFloor := by show 3 ≤ a.nextOpenTicket + 1; have := h.ticketFloor; omega
          unfilled := by unfilled_of h.unfilled
          pendingTicket := by
            intro r' hr'
            rcases hr' with hr' | hr'
            · simp only [mid, Option.some.injEq] at hr'
              subst hr'
              simp only [request, r]; rw [← htick]; exact h.ticketFloor
            · exact h.pendingTicket r' (Or.inr hr') }
      obtain ⟨s', hs', hc, hr'⟩ := command_core h0 (.RequestOpen r) ⟨bnd.1,
        bnd.2.1, bnd.2.2.2.2.1⟩ (fun _ => rfl)
      refine ⟨s', ?_, hc, hr'⟩
      simp only [Http3.commit, Http3.set_pending, r, bind_ok]
      rw [hst, bind_ok]
      exact hs'
  · rename_i hc
    refine ⟨none, rfl, none_of (fun a' hcs => ?_) (by simp) (by simp)⟩
    cases hcs with
    | allocate _ valid =>
      apply hc
      obtain ⟨v1, v2, v3, v4, _, v6⟩ := valid
      obtain ⟨v5, vg, v7⟩ := v6 rfl
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true]
      exact ⟨⟨⟨⟨(slot_iff _ _ h.localControl).mpr v1, (tickets_iff h.toCore).mpr v2⟩,
        (req_isNone _ _ h.applicationBidi).mpr v3⟩, (slot_isNone _ _ h.availableBidi).mpr v4⟩,
        ⟨by rw [← h.config.role]; exact v5,
          by rw [h.peerGoaway] at vg; cases hp : s.peer_goaway <;> simp_all⟩, by rw [← h.originUsable]; exact v7⟩

theorem live_allocate_uni (h : Rel c s a) (closed : a.closed = false)
    (ready : Http3Engine.InputReady c a (.allocate .uni)) :
    ∃ o, Http3.prepare_live s (.Allocate .Uni) = ok o ∧ Prepared c s a (.allocate .uni) o := by
  simp only [Http3.prepare_live, Http3.prepare_allocate, holds_some_spec, Http3.pending, Http3.available,
    holds_any_request_spec, bind_ok]
  have hd : s.config.decoder_required = true ↔ Http3Engine.DecoderRequired c := by
    rw [h.config.decoder]; simp
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true, Bool.or_eq_true] at hc
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩ := hc
    have valid : Http3Engine.CanAllocate c a .uni :=
      ⟨slot_some _ _ h.localControl h1, (tickets_iff h.toCore).mp h2,
        (req_isNone _ _ h.applicationUni).mp h3, (slot_isNone _ _ h.availableUni).mp h4,
        fun _ => ⟨(req_isNone _ _ h.opening).mp h5, fun hdr => by
          rcases h6 with h6 | h6
          · rw [hd.mpr hdr] at h6; cases h6
          · exact slot_some _ _ h.localDecoder h6⟩, (fun e => by cases e)⟩
    have htick : a.nextOpenTicket = s.next_ticket.val := by rw [h.ticket, h2]; rfl
    obtain ⟨ch, hch, hA, hM, hU⟩ := plus_application_spec h 1#u64 (by simp)
    let r : fictionet_engine_http3.OpenRequest := ⟨s.epoch, s.next_ticket, .Uni⟩
    have hr : request r = Http3Engine.applicationRequest a .uni := by
      simp [r, request, Http3Engine.applicationRequest, h.epoch, htick, direction]
    have hman := allocate_lower_flag h.toCore htick .Uni
    have hman1 : Output.Mandatory (lower c (.RequestOpen r)) = false := hman
    have hman2 : Output.Mandatory (Http3Engine.Lower.requestOpen (request r)) = false := hman
    let mid : Http3Engine.Connection :=
      { { a with applicationUni := some (request r) } with nextOpenTicket := a.nextOpenTicket + 1 }
    have hall : Http3Engine.allocate a .uni = Http3Engine.emit mid [lower c (.RequestOpen r)] [] := by
      simp [Http3Engine.allocate, mid, hr, lower]
    have core := Http3Engine.CoreStep.allocate (c := c) a .uni valid
    rw [hall] at core
    rw [hch, bind_ok]
    refine ⟨some (.Allocate r, ch), rfl,
      some_of h closed ready core (Or.inl closed) ⟨?_, ?_, ?_, quiet_of h.toCore rfl rfl, ?_, ?_⟩ fun bnd => ?_⟩
    · simp only [mid, Http3Engine.emit, app_snoc, hman1, hA, h.application]; simp [Output.lower, lower]
    · simp only [mid, Http3Engine.emit, man_snoc, hman1, hM, h.mandatory]; simp [Output.deferred]
    · simp only [mid, Http3Engine.emit, List.append_nil, hU]; exact h.upperCharge
    · simp only [mid, Http3Engine.emit, items_snoc, hman1, hA, h.applicationItems]; try simp
    · simp only [mid, Http3Engine.emit, List.append_nil, hU]; exact h.upperItems
    · obtain ⟨i, bb, hst, hibv⟩ := spend_ticket_spec { s with application_uni := some r } h2
      have h0 : Core c (ticketed { s with application_uni := some r } i bb) mid :=
        { h.toCore with
          applicationUni := rfl
          ticket := by
            show a.nextOpenTicket + 1 = (if bb then Http3Stream.counterBound else i.val)
            rw [hibv, htick]
          ticketFloor := by show 3 ≤ a.nextOpenTicket + 1; have := h.ticketFloor; omega
          unfilled := by unfilled_of h.unfilled
          pendingTicket := by
            intro r' hr'
            rcases hr' with hr' | hr'
            · exact h.pendingTicket r' (Or.inl hr')
            · simp only [mid, Option.some.injEq] at hr'
              subst hr'
              simp only [request, r]; rw [← htick]; exact h.ticketFloor }
      obtain ⟨s', hs', hc, hr'⟩ := command_core h0 (.RequestOpen r) ⟨bnd.1,
        bnd.2.1, bnd.2.2.2.2.1⟩ (fun _ => rfl)
      refine ⟨s', ?_, hc, hr'⟩
      simp only [Http3.commit, Http3.set_pending, r, bind_ok]
      rw [hst, bind_ok]
      exact hs'
  · rename_i hc
    refine ⟨none, rfl, none_of (fun a' hcs => ?_) (by simp) (by simp)⟩
    cases hcs with
    | allocate _ valid =>
      apply hc
      obtain ⟨v1, v2, v3, v4, v5, _⟩ := valid
      obtain ⟨v6, v7⟩ := v5 rfl
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true, Bool.or_eq_true]
      refine ⟨⟨⟨⟨(slot_iff _ _ h.localControl).mpr v1, (tickets_iff h.toCore).mpr v2⟩,
        (req_isNone _ _ h.applicationUni).mpr v3⟩, (slot_isNone _ _ h.availableUni).mpr v4⟩,
        (req_isNone _ _ h.opening).mpr v6, ?_⟩
      cases hdr : s.config.decoder_required
      · exact Or.inl rfl
      · exact Or.inr ((slot_iff _ _ h.localDecoder).mpr (v7 (hd.mp hdr)))

theorem live_allocate (h : Rel c s a) (closed : a.closed = false) (d : fictionet_engine_http3.Direction)
    (ready : Http3Engine.InputReady c a (.allocate (direction d))) :
    ∃ o, Http3.prepare_live s (.Allocate d) = ok o ∧ Prepared c s a (.allocate (direction d)) o := by
  cases d
  · exact live_allocate_bidi h closed ready
  · exact live_allocate_uni h closed ready

/-- `abandonAllocation` for one direction, given how the engine reads its
result slot. -/
theorem live_abandon_dir (h : Rel c s a) (closed : a.closed = false) (d : fictionet_engine_http3.Direction)
    (w : U64) (ready : Http3Engine.InputReady c a (.abandonAllocation (direction d) w.val))
    (slot : Option U64) (hget : Http3.available s d = ok slot)
    (hav : Http3Engine.availableStream a (direction d) = slot.map (·.val))
    (mid : Http3Engine.Connection) (s0 : Engine ROWS LOWER UPPER)
    (hclear : Http3.clear_available s d = ok s0)
    (hab : Http3Engine.abandonAllocation a (direction d) w.val =
      Http3Engine.emit mid [lower c (.Reset w .NoError)] [])
    (hmid : mid.lower = a.lower ∧ mid.upper = a.upper ∧ mid.closed = a.closed ∧
      Output.deferred mid = Output.deferred a)
    (h0 : Core c s0 mid) (hs0 : s0.config = s.config) :
    ∃ o, Http3.prepare_live s (.AbandonAllocation d w) = ok o ∧
      Prepared c s a (.abandonAllocation (direction d) w.val) o := by
  simp only [Http3.prepare_live, Http3.prepare_abandon, absent_spec h.toCore, bind_ok]
  rw [hget, bind_ok, holds_stream_spec, bind_ok]
  by_cases go : Http3Engine.Allocated a (direction d) w.val
  · have hgo : (decide (slot.map (·.val) = some w.val) && decide (a.streams w.val = none)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by rw [← hav]; exact go.1, go.2⟩
    obtain ⟨ch, hch, hA, hM, hU⟩ := plus_mandatory_spec h 1#u64 (by simp)
    rw [hgo]
    simp only [↓reduceIte, hch, bind_ok]
    refine ⟨some (.Abandon d w, ch), rfl, ?_⟩
    have core := Http3Engine.CoreStep.abandonAllocation (c := c) a (direction d) w.val go
    rw [hab] at core
    refine some_of h closed ready core (Or.inl (by simp [Http3Engine.emit, hmid.2.2.1, closed]))
      ⟨?_, ?_, ?_, quiet_of h0 rfl rfl, ?_, ?_⟩ fun bnd => ?_
    · simp only [Http3Engine.emit, hmid.1, app_snoc, hA, h.application]; simp [Output.Mandatory, lower]
    · have hdm := hmid.2.2.2
      simp only [Http3Engine.emit, hmid.1, man_snoc, hM, h.mandatory]
      simp [Output.Mandatory, Output.lower, lower, Output.deferred] at hdm ⊢; omega
    · simp only [Http3Engine.emit, hmid.2.1, List.append_nil, hU]; exact h.upperCharge
    · simp only [Http3Engine.emit, hmid.1, items_snoc, hA, h.applicationItems]; simp [Output.Mandatory, lower]
    · simp only [Http3Engine.emit, hmid.2.1, List.append_nil, hU]; exact h.upperItems
    · rw [← hs0] at bnd
      obtain ⟨s', hs', hc, hr'⟩ := command_core h0 (.Reset w .NoError) ⟨bnd.1,
        bnd.2.1, bnd.2.2.2.2.1⟩ (fun _ => rfl)
      exact ⟨s', by simp only [Http3.commit]; rw [hclear, bind_ok]; exact hs', by rw [hc, hs0], hr'⟩
  · have hgo : (decide (slot.map (·.val) = some w.val) && decide (a.streams w.val = none)) = false := by
      rw [Bool.eq_false_iff]
      intro hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact go ⟨by rw [hav]; exact hc.1, hc.2⟩
    rw [hgo]
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp)⟩
    cases hc with
    | abandonAllocation _ _ valid => exact go valid

theorem live_abandon (h : Rel c s a) (closed : a.closed = false) (d : fictionet_engine_http3.Direction)
    (w : U64) (ready : Http3Engine.InputReady c a (.abandonAllocation (direction d) w.val)) :
    ∃ o, Http3.prepare_live s (.AbandonAllocation d w) = ok o ∧
      Prepared c s a (.abandonAllocation (direction d) w.val) o := by
  cases d with
  | Bidi =>
    exact live_abandon_dir h closed .Bidi w ready s.available_bidi rfl h.availableBidi
      { a with availableBidi := none } { s with available_bidi := none } rfl
      (by simp [Http3Engine.abandonAllocation, direction, lower, error]) ⟨rfl, rfl, rfl, rfl⟩
      { h.toCore with availableBidi := rfl, unfilled := by unfilled_of h.unfilled } rfl
  | Uni =>
    exact live_abandon_dir h closed .Uni w ready s.available_uni rfl h.availableUni
      { a with availableUni := none } { s with available_uni := none } rfl
      (by simp [Http3Engine.abandonAllocation, direction, lower, error]) ⟨rfl, rfl, rfl, rfl⟩
      { h.toCore with availableUni := rfl, unfilled := by unfilled_of h.unfilled } rfl

end Http3EngineRefines
