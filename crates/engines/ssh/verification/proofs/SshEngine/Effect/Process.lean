import SshEngine.Effect.Service

/-! # Moving from queued input to the service dispatcher -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.StrictRun

variable {B W A N M : Type}
variable {read : B → Slice U8} {peer own msg : types.KexInit B}
  {chosen first : Option (types.KexInit B)} {sent outs xs : List (types.Msg B N)}
  {s next : engine.Ssh B W A N M} {buf : world.Bytes B} {w : world.World W B N M}
  {a : world.Accounts A B}


open ReceiveBufferProofs (bind_ok_inv)

theorem Seen.queues (h : Seen read peer chosen first s outs) (known : chosen ≠ none)
    (same : view next = {view s with emptyBefore := (view next).emptyBefore})
    (q : next.output = s.output) (limit : next.settings.output_limit = s.settings.output_limit) :
    Seen read peer chosen first next outs := by
  obtain ⟨_, out, stage⟩ := h
  refine ⟨_, out.frame q limit, ?_⟩
  rw [same]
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

theorem Seen.arrival (h : Seen read peer chosen first s outs) (known : chosen ≠ none)
    {item} (take : engine.Ssh.take_arrival buf w a s = ok (item, next)) :
    Seen read peer chosen first next outs ∧ next.closed = s.closed := by
  rw [engine.Ssh.take_arrival] at take
  local_frame take
  all_goals exact ⟨h.queues known rfl rfl rfl, rfl⟩

theorem Seen.taken (h : Seen read peer chosen first s outs) (known : chosen ≠ none)
    {inbox} (take : engine.Ssh.kept_taken buf w a {s with inbox := inbox} = ok next) :
    Seen read peer chosen first next outs ∧ next.closed = s.closed := by
  rw [engine.Ssh.kept_taken] at take
  local_frame take
  all_goals exact ⟨h.queues known rfl rfl rfl, rfl⟩

variable (hr : ∀ b, buf.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok (read b))

include hr in
theorem Seen.process (h : Seen read peer chosen first s outs) (live : s.closed = false)
    (known : chosen ≠ none) (run : auth.Ssh.process buf w a s = ok next) :
    Seen read peer chosen first next outs := by
  rw [auth.Ssh.process] at run
  obtain ⟨kept, -, act⟩ := bind_ok_inv run
  cases kept with
  | false =>
    obtain ⟨_, mid, take, call⟩ := pair_ok act
    obtain ⟨after, same⟩ := h.arrival known take
    local_frame call
    all_goals first | exact after | exact service_auth call (same.trans live) after
  | true =>
    obtain ⟨item, inbox, -, call⟩ := pair_ok act
    cases item with
    | none =>
      cases Result.ok.injEq.mp call
      exact h.queues known rfl rfl rfl
    | some p =>
      obtain ⟨mid, take, dispatch⟩ := bind_ok_inv call
      obtain ⟨after, same⟩ := h.taken known take
      local_frame dispatch
      all_goals first
        | exact after
        | exact after.disconnect (same.trans live) dispatch
        | exact after.process_message hr (same.trans live) known dispatch

theorem Seen.active (h : Seen read peer chosen first s outs) {what}
    (ready : step.Ssh.next_process buf w a s = ok (some what)) :
    s.closed = false ∧ chosen ≠ none := by
  rw [step.Ssh.next_process] at ready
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
    have size : engine.Ssh.inbox_len buf w a s = ok 0#usize := by
      simp only [engine.Ssh.inbox_len, ring.Ring.impl.len, inbox, arrivals, bind_ok]
      have sum := UScalar.add_spec (x := 0#usize) (y := 0#usize) (by scalar_tac)
      cases eq : (0#usize + 0#usize) <;> simp [eq] at sum ⊢
      exact UScalar.eq_of_val_eq sum
    simp [size] at ready

include hr in
theorem Seen.process_one (h : Seen read peer chosen first s outs) {did}
    (run : step.Ssh.process_one buf w a s = ok (did, next)) :
    Seen read peer chosen first next outs := by
  rw [step.Ssh.process_one] at run
  obtain ⟨what, ready, act⟩ := bind_ok_inv run
  cases what with
  | none => cases (Prod.mk.inj (Result.ok.injEq.mp act)).2; exact h
  | some work =>
    obtain ⟨live, known⟩ := h.active ready
    cases work with
    | Packet =>
      obtain ⟨_, call, done⟩ := bind_ok_inv act
      cases (Prod.mk.inj (Result.ok.injEq.mp done)).2
      exact h.process hr live known call
    | ExcessData =>
      obtain ⟨_, _, -, act⟩ := pair_ok act
      obtain ⟨_, take, act⟩ := bind_ok_inv act
      obtain ⟨_, close, done⟩ := bind_ok_inv act
      cases (Prod.mk.inj (Result.ok.injEq.mp done)).2
      obtain ⟨after, same⟩ := h.taken known take
      exact after.disconnect (same.trans live) close

end SshEngine.StrictRun
