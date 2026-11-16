import FictionetEngines
import Shape
import Spec

open Aeneas Aeneas.Std Result
open fictionet_engines

namespace Http2Proofs

def state : http2.State → Http2Spec.State
  | .Idle => .idle
  | .ReservedLocal => .reservedLocal
  | .ReservedRemote => .reservedRemote
  | .Open => .opened
  | .HalfClosedLocal => .halfClosedLocal
  | .HalfClosedRemote => .halfClosedRemote
  | .Closed | .Refused => .closed

def direction : http2.Direction → Http2Spec.Direction
  | .Send => .send
  | .Receive => .receive

def message (signal : http2.Signal) (bytes padding promised more : Nat)
    (error : Http2Spec.ErrorCode) : Http2Spec.Message :=
  match signal with
  | .Headers flag => .headers flag
  | .Data flag => .data bytes padding flag
  | .Promise => .pushPromise promised
  | .Reset => .reset error
  | .Priority => .priority
  | .Window => .windowUpdate more

theorem active_exact (s : http2.State) :
    http2.active s = ok (decide (Http2Spec.Active (state s))) := by
  cases s <;> rfl

theorem end_exact (s : http2.State) (d : http2.Direction) (flag : Bool) :
    ∃ next, http2.end s d flag = ok next ∧
      state next = Http2Spec.Finish (state s) (direction d) flag := by
  cases flag <;> cases s <;> cases d <;> exact ⟨_, rfl, rfl⟩

theorem transition_refines (s : http2.State) (d : http2.Direction)
    (m : http2.Signal) (next : http2.State) (bytes padding promised more : Nat)
    (error : Http2Spec.ErrorCode)
    (h : http2.transition s d m = ok (.Ok next)) :
    Http2Spec.Transition (state s) (direction d) (message m bytes padding promised more error) =
      .accept (state next) := by
  cases m with
  | Headers flag =>
    cases flag <;> cases s <;> cases d <;>
      simp_all [http2.transition, http2.end, state, direction, message,
        Http2Spec.Transition, Http2Spec.RfcState, Http2Spec.Forbidden, Http2Spec.Finish]
  | Data flag =>
    cases flag <;> cases s <;> cases d <;>
      simp_all [http2.transition, http2.end, state, direction, message,
        Http2Spec.Transition, Http2Spec.RfcState, Http2Spec.Forbidden, Http2Spec.Finish]
  | Promise =>
    cases s <;> cases d <;>
      simp_all [http2.transition, http2.end, state, direction, message,
        Http2Spec.Transition, Http2Spec.RfcState, Http2Spec.Forbidden, Http2Spec.Finish]
  | Reset =>
    cases s <;> cases d <;>
      simp_all [http2.transition, http2.end, state, direction, message,
        Http2Spec.Transition, Http2Spec.RfcState, Http2Spec.Forbidden, Http2Spec.Finish]
  | Priority =>
    cases s <;> cases d <;>
      simp_all [http2.transition, http2.end, state, direction, message,
        Http2Spec.Transition, Http2Spec.RfcState, Http2Spec.Forbidden, Http2Spec.Finish]
  | Window =>
    cases s <;> cases d <;>
      simp_all [http2.transition, http2.end, state, direction, message,
        Http2Spec.Transition, Http2Spec.RfcState, Http2Spec.Forbidden, Http2Spec.Finish]

theorem reset_closes (s : http2.State) (d : http2.Direction) (next : http2.State)
    (h : http2.transition s d .Reset = ok (.Ok next)) : next = .Closed := by
  cases s <;> cases d <;> simp_all [http2.transition]

theorem local_refusal_preserves_every_field {N : Usize}
    (s : http2.Http2 N) (flag : Bool) (parent : U32) (vacant : Option Usize) (free : Usize)
    (observed : http2.Http2.vacancy s = ok (vacant, free)) (full : free.val ≤ 1) :
    http2.Http2.open s flag parent = ok (false, s) := by
  have bound : ¬ 1 < free.val := by omega
  simp [http2.Http2.open, observed, bound]

theorem peer_limit_refuses_an_idle_local_stream {N : Usize}
    (s : http2.Http2 N) (flag : Bool) (count : U32)
    (vacant : Option Usize) (free : Usize)
    (observed : http2.Http2.vacancy s = ok (vacant, free))
    (counted : http2.Http2.active_streams s true = ok count)
    (full : count.val ≥ s.peer_limit.val) :
    http2.Http2.open s flag 0#u32 = ok (false, s) := by
  have bound : ¬ count.val < s.peer_limit.val := by omega
  simp [http2.Http2.open, observed, counted, bound]

theorem source_drains_only_the_connection_error {N : Usize}
    (s : http2.Http2 N) (error : fictionet_protocols.http2.ErrorCode)
    (closed : s.error = some error) (ready : s.wire_error = true) :
    http2.Http2.Insts.Fictionet_coreSourceWire.next s =
      ok (some (.Goaway error), { s with wire_error := false }) := by
  simp [http2.Http2.Insts.Fictionet_coreSourceWire.next, closed, ready]

theorem local_error_is_independent_of_peer_output {N : Usize}
    (s : http2.Http2 N) (error : fictionet_protocols.http2.ErrorCode)
    (closed : s.error = some error) (ready : s.event_error = true) :
    http2.Http2.Insts.Fictionet_coreSourceEvent.next s =
      ok (some (.Error error), { s with event_error := false }) := by
  simp [http2.Http2.Insts.Fictionet_coreSourceEvent.next, closed, ready]

private theorem cast_val (ty : UScalarTy) (x : UScalar src)
    (bound : x.val ≤ UScalar.max ty) : (UScalar.cast ty x).val = x.val := by
  simpa [lift, WP.spec_ok] using (UScalar.cast_inBounds_spec ty x bound)

private theorem sub_val (a b : U32) :
    (core.num.U32.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.U32.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, Nat.zero_max]
  apply Nat.mod_eq_of_lt
  have bound := a.bv.isLt
  omega

theorem writes_within_credit_succeed (credit : U32) (bytes : Usize)
    (fits : bytes.val ≤ credit.val) :
    ∃ remaining, http2.written credit bytes = ok (some remaining) ∧
      remaining.val + bytes.val = credit.val := by
  have c := cast_val .Usize credit (by scalar_tac)
  have b := cast_val .U32 bytes (by scalar_tac)
  simp only [http2.written, lift, bind_ok]
  rw [ite_eq_right (show ¬ bytes > UScalar.cast .Usize credit by scalar_tac)]
  exact ⟨_, rfl, by rw [sub_val, b]; omega⟩

theorem writes_over_credit_fail (credit : U32) (bytes : Usize)
    (over : credit.val < bytes.val) : http2.written credit bytes = ok none := by
  have c := cast_val .Usize credit (by scalar_tac)
  simp only [http2.written, lift, bind_ok]
  rw [ite_eq_left (show bytes > UScalar.cast .Usize credit by scalar_tac)]

theorem window_updates_follow_the_rfc (before after : I64) (more : U32)
    (accepted : http2.window_update before more = ok (.Ok after)) :
    Http2Spec.WindowIncrease before.val after.val more.val := by
  have castMore := UScalar.hcast_inBounds_spec .I64 more (by scalar_tac)
  simp only [lift, WP.spec_ok] at castMore
  have add := I64.checked_add_bv_spec before (UScalar.hcast .I64 more)
  unfold http2.window_update at accepted
  split at accepted
  · simp_all
  · split at accepted
    · simp_all
    · simp only [lift, bind_ok, I64.checked_add] at accepted
      cases h : core.num.checked_add_IScalar before (UScalar.hcast .I64 more) with
      | none => simp [h] at accepted
      | some value =>
        simp only [h] at add
        by_cases over : value > UScalar.hcast .I64 http2.MAX_WINDOW
        · simp [h, over] at accepted
        · simp [h, over] at accepted
          subst after
          have maximum : http2.MAX_WINDOW.val = 2147483647 := by unfold http2.MAX_WINDOW; rfl
          have limit : (UScalar.hcast .I64 http2.MAX_WINDOW).val = 2147483647 := by
            unfold http2.MAX_WINDOW
            rfl
          simp only [Http2Spec.WindowIncrease, Http2Spec.MaxWindow]
          scalar_tac

private theorem add_val (a b : U32) :
    (core.num.U32.saturating_add a b).val = min (2^32-1) (a.val + b.val) := by
  simp only [core.num.U32.saturating_add, UScalar.saturating_add, UScalar.val,
    BitVec.toNat_ofNat]
  have maximum : UScalar.max .U32 = 4294967295 := by
    simp [U32.max_eq]
  rw [maximum]
  apply Nat.mod_eq_of_lt
  have bound := Nat.min_le_left 4294967295 (a.bv.toNat + b.bv.toNat)
  norm_num [UScalarTy.numBits] at *

private theorem clamp_bounds (x : I64) :
    ∃ y, core.cmp.impls.OrdI64.clamp x 0#i64 2147483647#i64 = ok y ∧
      0 ≤ y.val ∧ y.val ≤ 2147483647 ∧ y.val.toNat ≤ x.val.toNat := by
  simp [core.cmp.impls.OrdI64.clamp, IScalar.clamp, massert]
  split
  · exact ⟨0#i64, rfl, by decide, by decide, by simp⟩
  · split
    · exact ⟨2147483647#i64, rfl, by decide, by decide, by norm_num; omega⟩
    · exact ⟨x, rfl, by omega, by omega, by omega⟩

theorem grants_reserve_buffer_and_both_windows
    (queued credit connection : U32) (window : I64)
    (fits : queued.val + credit.val ≤ 65535) :
    ∃ more, http2.grant queued credit window connection = ok more ∧
      (more.val = 0 ∨
        Http2Spec.Grant queued.val credit.val more.val 65535 window.val connection.val) := by
  obtain ⟨positive, clamp, lower, upper, below⟩ := clamp_bounds window
  have castPositive := IScalar.hcast_inBounds_spec .U32 positive (by scalar_tac)
  simp only [lift, WP.spec_ok] at castPositive
  have limit : UScalar.hcast .I64 http2.MAX_WINDOW = 2147483647#i64 := by
    unfold http2.MAX_WINDOW
    rfl
  simp only [http2.grant, lift, bind_ok, limit]
  rw [clamp]
  simp only [bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [Http2Spec.Grant, core.cmp.impls.OrdU32.min_val, sub_val, add_val]
  norm_num [http2.WINDOW] at *
  omega

theorem receive_accounts_for_payload_and_padding (before after : U32)
    (bytes : Usize) (padding : U16)
    (accepted : http2.received before bytes padding = ok (.Ok after)) :
    Http2Spec.ReceiveDebit before.val after.val bytes.val padding.val := by
  have castWindow := cast_val .Usize before (by scalar_tac)
  have castPadding := cast_val .U32 padding (by scalar_tac)
  unfold http2.received at accepted
  split at accepted
  · simp_all
  · simp only [lift, bind_ok] at accepted
    split at accepted
    · simp_all
    · have castBytes := cast_val .U32 bytes (by scalar_tac)
      have sub := U32.checked_sub_bv_spec
        (core.num.U32.saturating_sub before (UScalar.cast .U32 bytes)) (UScalar.cast .U32 padding)
      cases h : U32.checked_sub
        (core.num.U32.saturating_sub before (UScalar.cast .U32 bytes)) (UScalar.cast .U32 padding) with
      | none => simp [h] at accepted
      | some value =>
        simp [h] at accepted
        subst after
        simp only [Http2Spec.ReceiveDebit]
        rw [sub_val] at sub
        scalar_tac

theorem output_backpressure_preserves_machine_and_source {N : Usize} {I : Type}
    (source : fictionet_core.Source I http2.Input) (s after : http2.Http2 N)
    (now : U64) (inputs : I) (did : Bool) (due : Option U64) (free : Usize)
    (ticked : http2.Http2.expire s now = ok (did, after))
    (full : http2.Http2.vacancy after = ok (none, free))
    (woke : http2.Http2.Insts.Fictionet_enginesShapeTimed.wake after = ok due) :
    http2.Http2.Insts.Fictionet_coreSMInput.step source s now inputs =
      ok (if did then some now else due, after, inputs) := by
  have room : http2.Http2.Insts.Fictionet_enginesShapeTakesInput.room after = ok false := by
    cases h : after.error <;>
      simp [http2.Http2.Insts.Fictionet_enginesShapeTakesInput.room, h, full,
        core.option.Option.is_some, core.option.Option.is_none]
  let TI := http2.Http2.Insts.Fictionet_enginesShapeTakesInput N
  have room_eq : ∀ m, m = after → TI.room m = ok false := by
    intro m h
    subst m
    exact room
  have take_eq : ∀ m time x, m = after → false = true → ∃ m1,
      TI.take m time x = ok m1 ∧ id m1 = id m ∧ m1 = after := by
    intro m time x h impossible
    cases impossible
  have wake_eq : ∀ m, m = after → TI.TimedInst.wake m = ok due := by
    intro m h
    subst m
    exact woke
  have htick : TI.TimedInst.tick s now = ok (did, after) := by
    simpa [TI, http2.Http2.Insts.Fictionet_enginesShapeTimed.tick] using ticked
  obtain ⟨m1, i1, _, hstep, _, _, hgood, hinput⟩ :=
    ShapeProofs.drive_refines TI source (fun m => m = after) id
      (fun _ _ => (did, after)) (fun _ => due) (fun _ => false) (fun m _ _ => m)
      (fun _ => ([] : List http2.Input)) (fun _ => True)
      room_eq take_eq wake_eq now s after inputs htick rfl rfl
      (by intro impossible; cases impossible) trivial
  have input_eq : i1 = inputs := hinput rfl
  change m1 = after at hgood
  subst m1
  subst i1
  simpa [http2.Http2.Insts.Fictionet_coreSMInput.step, TI,
    ShapeProofs.answered, ShapeProofs.stepped, ShapeProofs.feed] using hstep

theorem dead_commands_do_nothing {N : Usize} (s : http2.Http2 N) (id : U32)
    (bytes : alloc.vec.Vec U8) (more : Usize) (flag : Bool)
    (dead : http2.Http2.find s id = ok none) :
    http2.Http2.command s (.Answer id flag) = ok s ∧
    http2.Http2.command s (.Accept id) = ok s ∧
    http2.Http2.command s (.Reject id) = ok s ∧
    http2.Http2.command s (.Write id bytes) = ok s ∧
    http2.Http2.command s (.Read id more) = ok s ∧
    http2.Http2.command s (.Close id) = ok s ∧
    http2.Http2.command s (.Trailers id) = ok s ∧
    http2.Http2.command s (.Reset id) = ok s := by
  simp [http2.Http2.command, dead]

theorem answered_request_rejects_another_answer {N : Usize} (s : http2.Http2 N)
    (id : U32) (i : Usize) (slot : http2.Slot) (flag : Bool)
    (located : http2.Http2.find s id = ok (some i))
    (found : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice http2.Slot)
      (Array.to_slice s.slots) i = ok (some slot))
    (answered : slot.pending = false) (opened : slot.state = .Open) :
    http2.Http2.command s (.Answer id flag) = ok s := by
  simp [http2.Http2.command, located, lift, found,
    core.option.OptionShared0T.copied, answered, opened,
    core.option.Option.is_some, core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default,
    http2.State.Insts.CoreCmpPartialEqState.eq, http2.State.read_discriminant]

theorem refused_row_waits_for_peer_pull {N : Usize} (s : http2.Http2 N)
    (i : Usize) (slot : http2.Slot)
    (found : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice http2.Slot)
      (Array.to_slice s.slots) i = ok (some slot))
    (refused : slot.state = .Refused) :
    http2.Http2.event s i = ok (none, s) := by
  simp [http2.Http2.event, lift, found,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch, refused,
    http2.State.Insts.CoreCmpPartialEqState.eq, http2.State.read_discriminant]

theorem peer_pull_materializes_refused_reset {N : Usize} (s : http2.Http2 N)
    (i : Usize) (slot : http2.Slot) (error : fictionet_protocols.http2.ErrorCode)
    (found : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice http2.Slot)
      (Array.to_slice s.slots) i = ok (some slot))
    (named : slot.id ≠ 0#u32) (refused : slot.state = .Refused)
    (reset : slot.reset_out = some error) :
    http2.Http2.wire s i = (do
      let after ← http2.Http2.release s i
      ok (some (.Frame slot.id (.Reset error)), after)) := by
  simp [http2.Http2.wire, lift, found,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch, named, refused, reset,
    http2.State.Insts.CoreCmpPartialEqState.eq, http2.State.read_discriminant]

/- The remaining statements require invariants and induction over the table. -/
def AdmissionRefusalPreservesState : Prop :=
  ∀ (N : Usize) (s after : http2.Http2 N) (flag : Bool) (parent : U32),
    http2.Http2.open s flag parent = ok (false, after) → after = s

def ResetDoesNotGrowTheTable : Prop :=
  ∀ (N : Usize) (s after : http2.Http2 N) (i : Usize)
      (error : fictionet_protocols.http2.ErrorCode) (send : Bool),
    http2.Http2.reset s i error send = ok after →
      (after.slots.val.filter (fun slot => slot.id != 0#u32)).length ≤
        (s.slots.val.filter (fun slot => slot.id != 0#u32)).length

def StoredTransitionsRefineSpec : Prop :=
  ∀ (N : Usize) (s after : http2.Http2 N) (now : U64) (id : U32)
      (flag : Bool) (beforeState afterState : http2.State),
    http2.Http2.peer_headers s now id flag = ok after → after.error = none →
    http2.Http2.state s id = ok (.Ok beforeState) →
    http2.Http2.state after id = ok (.Ok afterState) → afterState ≠ .Refused →
    Http2Spec.Step (state beforeState) .receive (.headers flag) (state afterState)

#print axioms transition_refines
#print axioms grants_reserve_buffer_and_both_windows
#print axioms receive_accounts_for_payload_and_padding
#print axioms output_backpressure_preserves_machine_and_source

end Http2Proofs
