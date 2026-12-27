import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::follow`, the one place proofs read it

Follows names from the question's (at the stage's front) until the answer is
complete: `one_name` on each, the first as the question's, the next the
target it hands back (`Step::Next`), for at most one turn more than the
sections hold rows; past the last turn, `Full`. A `Done` or a `Missing`
ends it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {M Z R B O S X : Type}

namespace Follow

/-- The turns from `turn`, following the name at `at_`, `len` octets long. -/
inductive Walk (MI : responder.Memory M Z R B O S X) (ask : responder.Ask) (turns : Usize) :
    responder.Server M Z R B O S X → responder.write.Reply → Usize → Usize → Bool → Usize →
      core.result.Result responder.resolve.Step responder.resolve.Full →
      responder.Server M Z R B O S X → responder.write.Reply → Prop
  | next {s s1 s' : responder.Server M Z R B O S X} {reply reply1 reply' : responder.write.Reply}
      {at_ len a l turn turn1 : Usize} {first : Bool}
      {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      (lt : turn.val < turns.val)
      (one : responder.resolve.Server.one_name MI s reply at_ len first ask =
        ok (.Ok (.Next a l), s1, reply1))
      (step : turn1.val = turn.val + 1)
      (rest : Walk MI ask turns s1 reply1 a l false turn1 res s' reply') :
      Walk MI ask turns s reply at_ len first turn res s' reply'
  | done {s s1 : responder.Server M Z R B O S X} {reply reply1 : responder.write.Reply}
      {at_ len turn : Usize} {first : Bool} (lt : turn.val < turns.val)
      (one : responder.resolve.Server.one_name MI s reply at_ len first ask =
        ok (.Ok .Done, s1, reply1)) :
      Walk MI ask turns s reply at_ len first turn (.Ok .Done) s1 reply1
  | missing {s s1 : responder.Server M Z R B O S X} {reply reply1 : responder.write.Reply}
      {at_ len a l turn : Usize} {first : Bool} (lt : turn.val < turns.val)
      (one : responder.resolve.Server.one_name MI s reply at_ len first ask =
        ok (.Ok (.Missing a l), s1, reply1)) :
      Walk MI ask turns s reply at_ len first turn (.Ok (.Missing a l)) s1 reply1
  | full {s s1 : responder.Server M Z R B O S X} {reply reply1 : responder.write.Reply}
      {at_ len turn : Usize} {first : Bool} (lt : turn.val < turns.val)
      (one : responder.resolve.Server.one_name MI s reply at_ len first ask =
        ok (.Err (), s1, reply1)) :
      Walk MI ask turns s reply at_ len first turn (.Err ()) s1 reply1
  | out {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
      {at_ len turn : Usize} {first : Bool} (past : turns.val ≤ turn.val) :
      Walk MI ask turns s reply at_ len first turn (.Err ()) s reply

/-- What a run of `follow` answered: the turns counted from the sections
arena, then the walk from the question's name. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (ask : responder.Ask) :
    core.result.Result responder.resolve.Step responder.resolve.Full →
      responder.Server M Z R B O S X → responder.write.Reply → Prop
  | mk {rows : Slice fictionet_proto_dns.dns_message.Record} {turns : Usize}
      {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
      (view : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows)
      (turns_ : turns.val = rows.length + 1)
      (walk : Walk MI ask turns s reply 0#usize reply.qname_len true 0#usize res s' reply') :
      Run MI s reply ask res s' reply'

variable {MI : responder.Memory M Z R B O S X}

theorem of_walk {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {ask : responder.Ask}
    {turns at_ len : Usize} {first : Bool} {turn : Usize}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (walk : Walk MI ask turns s reply at_ len first turn res s' reply') :
    responder.resolve.Server.follow_loop MI s reply ask at_ len first turns turn = ok (res, s', reply') := by
  induction walk with
  | @next s s1 s' reply reply1 reply' at_ len a l turn turn1 first res lt one step rest ih =>
    unfold responder.resolve.Server.follow_loop
    have : turn < turns := by scalar_tac
    simp only [this, ↓reduceIte, one, bind_ok, uncurry_apply_pair, branch_ok]
    rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
  | @done s s1 reply reply1 at_ len turn first lt one =>
    unfold responder.resolve.Server.follow_loop
    have : turn < turns := by scalar_tac
    simp only [this, ↓reduceIte, one, bind_ok, uncurry_apply_pair, branch_ok]
  | @missing s s1 reply reply1 at_ len a l turn first lt one =>
    unfold responder.resolve.Server.follow_loop
    have : turn < turns := by scalar_tac
    simp only [this, ↓reduceIte, one, bind_ok, uncurry_apply_pair, branch_ok]
  | @full s s1 reply reply1 at_ len turn first lt one =>
    unfold responder.resolve.Server.follow_loop
    have : turn < turns := by scalar_tac
    simp only [this, ↓reduceIte, one, bind_ok, uncurry_apply_pair, branch_err, residual_err]
  | @out s reply at_ len turn first past =>
    unfold responder.resolve.Server.follow_loop
    have : ¬ turn < turns := by scalar_tac
    simp only [this, ↓reduceIte]

theorem to_walk {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {ask : responder.Ask}
    {turns at_ len : Usize} {first : Bool} {turn : Usize}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (h : responder.resolve.Server.follow_loop MI s reply ask at_ len first turns turn = ok (res, s', reply')) :
    Walk MI ask turns s reply at_ len first turn res s' reply' := by
  unfold responder.resolve.Server.follow_loop at h
  split at h
  · rename_i lt
    have lt' : turn.val < turns.val := by scalar_tac
    obtain ⟨r, s1, reply1, hbind⟩ := bind_inv3 h
    have one := hbind.run; have h := hbind.rest
    simp only [uncurry_apply_pair] at h
    cases r with
    | Ok st =>
      simp only [branch_ok, bind_ok] at h
      cases st with
      | Next a l =>
        simp only at h
        obtain ⟨turn1, ht1, h⟩ := bind_inv h
        have step : turn1.val = turn.val + 1 := by have := add_val ht1; simpa using this
        exact .next lt' one step (to_walk h)
      | Done =>
        simp only at h
        obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
        exact .done lt' one
      | Missing a l =>
        simp only at h
        obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
        exact .missing lt' one
    | Err u =>
      cases u
      simp only [branch_err, bind_ok, residual_err] at h
      obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
      exact .full lt' one
  · rename_i ge
    obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
    exact .out (by scalar_tac)
termination_by Usize.max + 1 - turn.val
decreasing_by all_goals (have := add_val ht1; have := turn1.hBounds; simp at this; scalar_tac)

theorem of_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {ask : responder.Ask}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (run : Run MI s reply ask res s' reply') :
    responder.resolve.Server.follow MI s reply ask = ok (res, s', reply') := by
  cases run with
  | @mk rows turns res s' reply' view turns_ walk =>
    unfold responder.resolve.Server.follow
    simp only [view, bind_ok]
    rw [add_eq_of_val (z := turns) (by simp; omega), bind_ok]
    exact of_walk walk

theorem to_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {ask : responder.Ask}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (h : responder.resolve.Server.follow MI s reply ask = ok (res, s', reply')) :
    Run MI s reply ask res s' reply' := by
  unfold responder.resolve.Server.follow at h
  obtain ⟨rows, view, h⟩ := bind_inv h
  obtain ⟨turns, hturns, h⟩ := bind_inv h
  exact .mk view (by have := add_val hturns; simpa using this) (to_walk h)

end Follow

/-- The effect lemma of `follow`. -/
theorem follow_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (ask : responder.Ask)
    (res : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (reply' : responder.write.Reply) :
    responder.resolve.Server.follow MI s reply ask = ok (res, s', reply') ↔
      Follow.Run MI s reply ask res s' reply' :=
  ⟨Follow.to_run, Follow.of_run⟩

end DnsEffect.Responder.Resolve
