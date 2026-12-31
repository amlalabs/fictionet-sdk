import SshEngine.Effect.Service

/-! # Moving from queued input to the service dispatcher -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.StrictRun

variable {B W A N M : Type}
variable {read : B → Slice U8} {peer own msg : types.KexInit B}
  {chosen first : Option (types.KexInit B)} {sent outs xs : List (types.Msg B N)}
  {s next : engine.Server B W A N M} {buf : world.Bytes B} {w : world.World W B N M}
  {a : world.Accounts A B}


open ReceiveBufferProofs (bind_ok_inv)

/-- Taking a received packet out changes only the fields that hold them. -/
def Taken (s next : engine.Server B W A N M) : Prop :=
  next = {s with
    inbox := next.inbox, arrivals := next.arrivals,
    kept_before := next.kept_before, inbox_payload := next.inbox_payload}

theorem Taken.closed (taken : Taken s next) : next.closed = s.closed := by
  rw [taken]

theorem Taken.queue (taken : Taken s next) : next.transport_ready = s.transport_ready := by
  rw [taken]

theorem Taken.sending (taken : Taken s next) :
    engine.Server.strict_sending buf w a next = engine.Server.strict_sending buf w a s := by
  rw [taken]
  simp only [engine.Server.strict_sending]

theorem Taken.precedes (taken : Taken s next) (n : U8) :
    auth.Server.precedes_service buf w a next n = auth.Server.precedes_service buf w a s n := by
  rw [taken]
  simp only [auth.Server.precedes_service, engine.Server.active_is_none]

theorem Seen.taken (h : Seen read peer chosen first s outs) (known : chosen ≠ none)
    (taken : Taken s next) : Seen read peer chosen first next outs := by
  obtain ⟨_, out, stage⟩ := h
  refine ⟨_, out.frame (by rw [taken]) (by rw [taken]), ?_⟩
  rw [congrArg view taken]
  cases stage with
  | cold => contradiction
  | lists live id plain fresh idle offer holds order =>
    exact .lists live id plain fresh idle offer holds order
  | talking holds talk =>
    exact .talking holds {
      live := talk.live, identified := talk.identified, plain := talk.plain,
      current := talk.current, same := talk.same, client := talk.client, pending := talk.pending,
      strict := talk.strict, keys := talk.keys, flight := talk.flight }
  | free safe => exact .free safe
  | stopped closed safe => exact .stopped closed safe

theorem taken_arrival {item} (take : engine.Server.take_arrival buf w a s = ok (item, next)) :
    Taken s next := by
  rw [engine.Server.take_arrival] at take
  local_frame take
  all_goals rfl

theorem taken_kept {inbox}
    (take : engine.Server.kept_taken buf w a {s with inbox := inbox} = ok next) : Taken s next := by
  rw [engine.Server.kept_taken] at take
  local_frame take
  all_goals rfl

theorem next_work {what} (ready : step.Server.next_process buf w a s = ok (some what)) :
    (what = .Packet ∧ step.Server.answer_waits buf w a s = ok false) ∨
      (what = .ExcessData ∧ connection.Server.excess_head buf w a s = ok true) := by
  rw [step.Server.next_process] at ready
  local_frame ready
  all_goals simp_all

/-- One packet goes to its service, or gets the UNIMPLEMENTED that strict
exchange allows now. -/
inductive Processed (buf : world.Bytes B) (w : world.World W B N M) (a : world.Accounts A B)
    (s next : engine.Server B W A N M) : Prop where
  | served {mid} (taken : Taken s mid) (act : Service mid next)
  | answered {mid seq} (taken : Taken s mid)
      (allowed : engine.Server.strict_sending buf w a mid = ok false)
      (run : auth.Server.unimplemented buf w a mid seq = ok next)

theorem processed (ready : step.Server.next_process buf w a s = ok (some .Packet))
    (run : auth.Server.process buf w a s = ok next) : Processed buf w a s next := by
  have waits := (next_work ready).resolve_right (by simp) |>.2
  rw [auth.Server.process] at run
  obtain ⟨kept, oldest, act⟩ := bind_ok_inv run
  cases kept with
  | false =>
    obtain ⟨_, mid, take, call⟩ := pair_ok act
    refine .served (taken_arrival take) ?_
    local_frame call
    all_goals first | exact Frame.service ⟨rfl, rfl, rfl⟩ | exact service_auth call
  | true =>
    obtain ⟨item, inbox, pop, call⟩ := pair_ok act
    cases item with
    | none =>
      cases Result.ok.injEq.mp call
      exact .served (mid := {s with inbox := inbox}) rfl (Frame.service ⟨rfl, rfl, rfl⟩)
    | some p =>
      obtain ⟨mid, take, dispatch⟩ := bind_ok_inv call
      have taken := taken_kept take
      obtain ⟨n, number, dispatch⟩ := bind_ok_inv dispatch
      obtain ⟨early, precedes, dispatch⟩ := bind_ok_inv dispatch
      cases early with
      | true => exact .served taken (.close dispatch)
      | false =>
        have answer (owed : step.is_unsupported p.message = ok true) :
            engine.Server.strict_sending buf w a mid = ok false := by
          rw [taken.precedes] at precedes
          rw [step.Server.answer_waits] at waits
          obtain ⟨strict, sending, rest⟩ := bind_ok_inv waits
          cases strict with
          | false => exact taken.sending.trans sending
          | true => simp [engine.Server.oldest_kept, oldest, Holds.front_of_pop pop, owed, number,
              precedes] at rest
        rw [ite_eq_right Bool.false_ne_true] at dispatch
        have dispatched (call : auth.Server.process_message buf w a mid p n = ok next) :
            Processed buf w a s next := by
          rcases served call with act | ⟨owed, _, run⟩
          · exact .served taken act
          · exact .answered taken (answer owed) run
        local_frame dispatch
        all_goals first
          | exact .served taken (Frame.service ⟨rfl, rfl, rfl⟩)
          | exact dispatched dispatch

theorem Seen.active (h : Seen read peer chosen first s outs) {what}
    (ready : step.Server.next_process buf w a s = ok (some what)) :
    s.closed = false ∧ chosen ≠ none := by
  rw [step.Server.next_process] at ready
  split at ready
  · simp at ready
  rename_i live
  have open_ := Bool.eq_false_iff.mpr live
  refine ⟨open_, ?_⟩
  intro empty
  subst chosen
  obtain ⟨_, _, stage⟩ := h
  cases stage with
  | stopped closed => exact live closed
  | cold _ id vacant =>
    obtain ⟨noInbox, noArrivals⟩ := vacant id
    have inbox : s.inbox.len = 0#usize := UScalar.eq_of_val_eq noInbox
    have arrivals : s.arrivals.len = 0#usize := UScalar.eq_of_val_eq noArrivals
    have size : engine.Server.inbox_len buf w a s = ok 0#usize := by
      simp only [engine.Server.inbox_len, ring.Ring.impl.len, inbox, arrivals, bind_ok]
      have sum := UScalar.add_spec (x := 0#usize) (y := 0#usize) (by scalar_tac)
      cases eq : (0#usize + 0#usize) <;> simp [eq] at sum ⊢
      exact UScalar.eq_of_val_eq sum
    simp [size] at ready

variable (hr : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))

include hr in
theorem Seen.process_one (h : Seen read peer chosen first s outs) {did}
    (run : step.Server.process_one buf w a s = ok (did, next)) :
    Seen read peer chosen first next outs := by
  rw [step.Server.process_one] at run
  obtain ⟨what, ready, act⟩ := bind_ok_inv run
  cases what with
  | none => cases (Prod.mk.inj (Result.ok.injEq.mp act)).2; exact h
  | some work =>
    obtain ⟨live, known⟩ := h.active ready
    cases work with
    | Packet =>
      obtain ⟨_, call, done⟩ := bind_ok_inv act
      cases (Prod.mk.inj (Result.ok.injEq.mp done)).2
      cases processed ready call with
      | served taken act => exact act.keep (taken.closed.trans live) (h.taken known taken)
      | answered taken allowed answer =>
        exact (h.taken known taken).unimplemented hr known allowed answer
    | ExcessData =>
      obtain ⟨_, _, -, act⟩ := pair_ok act
      obtain ⟨_, take, act⟩ := bind_ok_inv act
      obtain ⟨_, close, done⟩ := bind_ok_inv act
      cases (Prod.mk.inj (Result.ok.injEq.mp done)).2
      have taken := taken_kept take
      exact (h.taken known taken).disconnect (taken.closed.trans live) close

/-- While strict exchange restricts the server, processing a packet gives the
transport queue nothing. -/
theorem process_quiet (strict : engine.Server.strict_sending buf w a s = ok true) {did}
    (run : step.Server.process_one buf w a s = ok (did, next)) :
    next.transport_ready = s.transport_ready ∨ next.closed = true := by
  rw [step.Server.process_one] at run
  obtain ⟨what, ready, act⟩ := bind_ok_inv run
  cases what with
  | none => cases (Prod.mk.inj (Result.ok.injEq.mp act)).2; exact .inl rfl
  | some work =>
    cases work with
    | Packet =>
      obtain ⟨_, call, done⟩ := bind_ok_inv act
      cases (Prod.mk.inj (Result.ok.injEq.mp done)).2
      cases processed ready call with
      | served taken act => rw [← taken.queue]; exact act.queue
      | answered taken allowed =>
        rw [taken.sending, strict] at allowed
        cases Result.ok.injEq.mp allowed
    | ExcessData =>
      obtain ⟨_, _, -, act⟩ := pair_ok act
      obtain ⟨_, -, act⟩ := bind_ok_inv act
      obtain ⟨_, close, done⟩ := bind_ok_inv act
      cases (Prod.mk.inj (Result.ok.injEq.mp done)).2
      exact .inr (disconnect_closed close)

/-- An unknown transport message stays at the head of the inbox meanwhile. -/
theorem process_waits (strict : engine.Server.strict_sending buf w a s = ok true) {p n body}
    (oldest : engine.Server.oldest_kept buf w a s = ok (some p))
    (kind : p.message = .Unrecognized n body) (transport : n.val < 80) {did}
    (run : step.Server.process_one buf w a s = ok (did, next)) : did = false ∧ next = s := by
  have waits : step.Server.answer_waits buf w a s = ok true := by
    simp [step.Server.answer_waits, oldest, kind, step.is_unsupported, types.Msg.number,
      auth.Server.precedes_service, strict, Nat.not_le.mpr transport]
  rw [step.Server.process_one] at run
  obtain ⟨what, ready, act⟩ := bind_ok_inv run
  cases what with
  | none => simpa [eq_comm] using act
  | some work =>
    exfalso
    rcases next_work ready with ⟨-, answer⟩ | ⟨-, excess⟩
    · simp [waits] at answer
    · rw [connection.Server.excess_head, oldest, bind_ok] at excess
      local_frame excess
      all_goals simp_all

end SshEngine.StrictRun
