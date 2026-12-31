import SshEngine.Effect.Commit

/-! # Transport sends preserve the initial exchange -/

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

variable {m : types.Msg B N} {effect : engine.Sent B}
  {v : View B N M} {q : ring.Ring (types.Msg B N)} {n : Nat}

theorem Holds.taken (holds : Holds v.queue n xs) (pop : ring.Ring.pop v.queue = ok (some m, q)) :
    ∃ tail, xs = m :: tail ∧ Holds q n tail := by
  cases xs with
  | nil => rw [holds.pop_nil] at pop; simp at pop
  | cons item tail =>
    obtain ⟨head, rest⟩ := holds.pop_cons pop
    cases Option.some.inj head
    exact ⟨tail, rfl, rest⟩

theorem empty_pop (holds : Holds v.queue n xs) (pop : ring.Ring.pop v.queue = ok (none, q)) :
    q = v.queue := by
  cases xs with
  | nil =>
    rw [holds.pop_nil] at pop
    exact (Prod.mk.inj (Result.ok.injEq.mp pop)).2.symm
  | cons item tail => cases (holds.pop_cons pop).1

theorem Stage.commit (stage : Stage read peer v chosen first sent)
    (live : v.closed = false) (pop : ring.Ring.pop v.queue = ok (some m, q))
    (same : view s = {v with queue := q})
    (out : Output s outs (sent ++ [m]))
    (sentOf : engine.sent_of buf.corecloneCloneInst m = ok effect)
    (run : engine.Server.sent_effects buf w a s effect = ok next) :
    Seen read peer chosen first next outs := by
  have qeq : s.transport_ready = q := congrArg View.queue same
  cases stage with
  | cold _ _ _ _ _ _ held =>
    obtain ⟨_, holds⟩ := held
    rw [holds.pop_nil] at pop
    simp at pop
  | lists open_ id plain fresh idle fixed holds order =>
    obtain ⟨tail, rfl, rest⟩ := Holds.taken holds pop
    have other := (order.eligible m (by simp)).resolve_right fun bad => Bool.false_ne_true bad.1
    cases other.no_effect sentOf
    cases Result.ok.injEq.mp run
    refine ⟨_, out, ?_⟩
    rw [same]
    exact .lists open_ id plain fresh idle fixed rest (order.take_other other)
  | talking holds talk =>
    obtain ⟨tail, rfl, rest⟩ := Holds.taken holds pop
    have updated := talk.on_queue (q := q)
    rw [← same] at updated
    exact updated.commit (qeq.symm ▸ rest) out sentOf run
  | stopped closed => simp [live] at closed
  | free safe =>
    exact after_send out (safe.append _) ((congrArg View.closed same).trans live) run

theorem Seen.transport (h : Seen read peer chosen first s outs) (live : s.closed = false)
    (space : s.send_material = none → s.output.len.val < s.settings.outputs.val)
    (run : engine.Server.flush_transport buf w a s = ok next) :
    Seen read peer chosen first next outs := by
  rw [engine.Server.flush_transport] at run
  obtain ⟨m, q, pop, act⟩ := pair_ok run
  obtain ⟨sent, out, stage⟩ := h
  have open_ : (view s).closed = false := live
  cases m with
  | none =>
    cases Result.ok.injEq.mp act
    refine ⟨sent, out.frame rfl rfl, ?_⟩
    have idem : q = (view s).queue ∨ Stage read peer
        (view {s with transport_ready := q}) chosen first sent := by
      cases stage with
      | stopped closed => simp [open_] at closed
      | free safe => exact .inr (.free safe)
      | cold _ _ _ _ _ _ held =>
        obtain ⟨_, holds⟩ := held
        exact .inl (empty_pop holds pop)
      | lists _ _ _ _ _ _ holds | talking holds => exact .inl (empty_pop holds pop)
    rcases idem with rfl | ok
    · exact stage
    · exact ok
  | some m =>
    obtain ⟨effect, sentOf, act⟩ := bind_ok_inv act
    obtain ⟨mid, emit, done⟩ := bind_ok_inv act
    have before : Output {s with transport_ready := q} outs sent := out.frame rfl rfl
    by_cases plain : s.send_material = none
    · obtain ⟨same, added⟩ := before.committed (space plain) emit
      exact stage.commit live pop same added sentOf done
    have keyed : ¬ (view s).plain := plain
    cases stage with
    | stopped closed => simp [open_] at closed
    | cold _ _ _ no | lists _ _ no => exact absurd no keyed
    | talking _ state => exact absurd state.plain keyed
    | free safe => exact after_emit before safe live emit done

end SshEngine.StrictRun
