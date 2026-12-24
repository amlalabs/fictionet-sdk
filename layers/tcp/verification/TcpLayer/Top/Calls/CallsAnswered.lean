import RfcFormTcpSettle.Form

/-! # Which answer belongs to which call

The reading keeps the order of the calls and the order of the answers. In a step where every call of the program has its
answer right behind it (`CallsAnswered`), an event of the log that takes one call and gives one answer took a call that
crossed and gave that call's own answer (`answer_of_call`): no event answers more often than it is called, so a wrong
pairing would leave a later call, or an earlier one, without an answer. -/

open Aeneas Aeneas.Std Result
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

local notation "Msg" => fictionet_interface_datagrams.IcmpMessage

/-- Every call of the program in `xs` has its answer right behind it, and the program refuses nothing. -/
inductive CallsAnswered : List LayerEvSettle → Prop
  | nil : CallsAnswered []
  | call {q x xs} (rest : CallsAnswered xs) :
      CallsAnswered (.above (.call (.inl q)) :: .up (.answer (.inl x)) :: xs)
  | other {e xs} (called : ∀ q, e ≠ .above (.call (.inl q))) (refused : ∀ why, e ≠ .above (.refusal why))
      (rest : CallsAnswered xs) : CallsAnswered (e :: xs)

private def isCall : TcpSettleAbove → Bool
  | .base _ => true
  | _ => false

private def isReply : TcpSettleUp → Bool
  | .base (.user _ (.report _)) => false
  | .base _ => true
  | _ => false

private def isAnswer {A N : Type} : Told A TcpSettleAnswer N → Bool
  | .answer (.inl _) => true
  | _ => false

section Events

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
  {cookies : Option Cookie.Tag} {es : List TcpSettleEv} {done xs : List LayerEvSettle}

local notation "settleForm" =>
  formWithSettle fun settled => formWithResolution Msg cfgOf secret tolPpm cfg cookies settled

/-- No event gives more answers than it takes calls. -/
private theorem replies_le_one (e : TcpSettleEv) :
    ((settleForm).up e).countP isReply ≤ ((settleForm).above e).countP isCall := by
  cases e with
  | base e =>
    change ((CallsEv.up e).map TcpSettleUp.base).countP isReply ≤
      ((CallsEv.above e).map TcpSettleAbove.base).countP isCall
    cases e with
    | host e =>
      cases e with
      | conn _ x =>
        obtain ⟨_, _, ev⟩ := x
        cases ev with
        | entry y =>
          cases y with
          | user _ c =>
            cases c <;> simp [CallsEv.up, CallsEv.above, HostEv.up, HostEv.above, Tagged.up, Tagged.above,
              TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.above, Ev.isOpen, isReply, isCall]
          | _ =>
            simp [CallsEv.up, CallsEv.above, HostEv.up, HostEv.above, Tagged.up, Tagged.above, TcpProtoSpec.Ev.up,
              TcpProtoSpec.Ev.above, Ev.isOpen, isReply, isCall]
        | _ => exact Nat.zero_le _
      | refused _ _ _ _ => exact Nat.le_refl _
      | _ => exact Nat.zero_le _
    | hostRefused _ ask _ => cases ask <;> exact Nat.le_refl _
    | pullReport _ _ _ => exact Nat.zero_le _
    | abortOwe _ _ _ _ _ | release _ _ _ | localSetting _ _ => exact Nat.le_refl _
    | _ => exact Nat.zero_le _
  | pullReport empty => cases empty <;> exact Nat.zero_le _
  | _ => exact Nat.zero_le _

private theorem replies_le (es : List TcpSettleEv) :
    (es.flatMap (settleForm).up).countP isReply ≤ (es.flatMap (settleForm).above).countP isCall := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e _ ih =>
    simpa only [List.flatMap_cons, List.countP_append] using Nat.add_le_add (replies_le_one e) ih

private theorem isReply_of_read {t u} (read : tcpReadingWithSettle.up t u) (is : isAnswer t = true) :
    isReply u = true := by
  cases t with
  | answer a =>
    rcases a with ⟨a, _⟩ | _
    · cases u with
      | base u =>
        cases a with
        | Named _ => obtain rfl := read; rfl
        | Refused _ => rcases read with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
        | _ => obtain ⟨_, rfl⟩ := read; rfl
      | _ => cases read
    · cases is
  | _ => cases is

private theorem answers_le {ts us} (read : List.Forall₂ tcpReadingWithSettle.up ts us) :
    ts.countP isAnswer ≤ us.countP isReply := by
  induction read with
  | nil => exact Nat.le_refl _
  | @cons t _ _ _ read _ ih =>
    simp only [List.countP_cons]
    by_cases is : isAnswer t = true
    · rw [ite_eq_left is, ite_eq_left (isReply_of_read read is)]
      exact Nat.succ_le_succ ih
    · rw [ite_eq_right is]
      exact Nat.le_add_right_of_le ih

/-- What is no call of the program and no refusal of it reads as none. -/
private theorem uncalled {e : LayerEvSettle} (called : ∀ q, e ≠ .above (.call (.inl q)))
    (refused : ∀ why, e ≠ .above (.refusal why)) :
    ∃ quiet, quiet.countP isCall = 0 ∧ ∀ done xs, tookAbove tcpReadingWithSettle done (e :: xs) =
      quiet ++ tookAbove tcpReadingWithSettle (done ++ [e]) xs := by
  cases e with
  | above w =>
    cases w with
    | unit rq _ => cases rq
    | request rq => cases rq
    | refusal why => exact (refused why rfl).elim
    | call q =>
      rcases q with q | at_ | _
      · exact (called q rfl).elim
      · exact ⟨[.settle at_.val], rfl, fun _ _ => rfl⟩
      · exact ⟨[.pullReport], rfl, fun _ _ => rfl⟩
  | _ => exact ⟨[], rfl, fun _ _ => rfl⟩

private theorem answers_le_cons (e : LayerEvSettle) (xs : List LayerEvSettle) :
    (ups xs).countP isAnswer ≤ (ups (e :: xs)).countP isAnswer :=
  ((List.sublist_cons_self e xs).filterMap Machines.Calls.Ev.asUp).countP_le

private theorem calls_le (answered : CallsAnswered xs) :
    (tookAbove tcpReadingWithSettle done xs).countP isCall ≤ (ups xs).countP isAnswer := by
  induction answered generalizing done with
  | nil => exact Nat.le_refl _
  | call _ ih => simpa [tookAbove, tcpReadingWithSettle, isCall, isAnswer, List.countP_cons] using ih
  | @other e xs called refused _ ih =>
    obtain ⟨quiet, none_, took⟩ := uncalled called refused
    rw [took, List.countP_append, none_, Nat.zero_add]
    exact ih.trans (answers_le_cons e xs)

/-- The call that an input from above reads, with its answer, and as many answers as calls on both sides of it. -/
private theorem split_at_call (answered : CallsAnswered xs) {before after : List TcpSettleAbove} {ask : Above}
    (took : tookAbove tcpReadingWithSettle done xs = before ++ .base ask :: after) :
    ∃ a q x b, xs = a ++ .above (.call (.inl q)) :: .up (.answer (.inl x)) :: b ∧
      tcpReading.above [] (.call q) = ask ∧ before.countP isCall ≤ (ups a).countP isAnswer ∧
      after.countP isCall ≤ (ups b).countP isAnswer := by
  induction answered generalizing done before with
  | nil => cases before <;> cases took
  | call rest ih =>
    cases before with
    | nil =>
      injection took with same later
      exact ⟨[], _, _, _, rfl, TcpSettleAbove.base.inj same, Nat.le_refl _, later ▸ calls_le rest⟩
    | cons c before =>
      injection took with same later
      obtain ⟨a, q, x, b, rfl, reads, left, right⟩ := ih later
      refine ⟨_ :: _ :: a, q, x, b, rfl, reads, ?_, right⟩
      subst same
      change _ ≤ (Told.answer (.inl _) :: ups a).countP isAnswer
      simp only [List.countP_cons]
      exact Nat.succ_le_succ left
  | @other e _ called refused _ ih =>
    obtain ⟨quiet, none_, is⟩ := uncalled called refused
    rw [is] at took
    obtain ⟨m, rfl, later⟩ : ∃ m, before = quiet ++ m ∧ _ = m ++ .base ask :: after := by
      rcases List.append_eq_append_iff.mp took with split | ⟨m, rfl, later⟩
      · exact split
      · cases m with
        | nil => exact ⟨[], by simp, later.symm⟩
        | cons _ _ => cases later; simp [isCall] at none_
    obtain ⟨a, q, x, b, rfl, reads, left, right⟩ := ih later
    refine ⟨e :: a, q, x, b, rfl, reads, ?_, right⟩
    rw [List.countP_append, none_, Nat.zero_add]
    exact left.trans (answers_le_cons e a)

/-- The answer that an event gives to a call is the one behind the call. -/
theorem answer_of_call (answered : CallsAnswered xs)
    (above : es.flatMap (settleForm).above = tookAbove tcpReadingWithSettle done xs)
    (up : List.Forall₂ tcpReadingWithSettle.up (ups xs) (es.flatMap (settleForm).up)) {e : CallsEv Msg}
    (inside : .base e ∈ es) {ask : Above} {told : Up} (asks : e.above = [ask]) (tells : e.up = [told]) :
    ∃ a q x b, xs = a ++ .above (.call (.inl q)) :: .up (.answer (.inl x)) :: b ∧
      tcpReading.above [] (.call q) = ask ∧ tcpReading.up (.answer x) told := by
  obtain ⟨es₁, es₂, rfl⟩ := List.append_of_mem inside
  have asked : (settleForm).above (.base e) = [.base ask] := congrArg (List.map TcpSettleAbove.base) asks
  have given : (settleForm).up (.base e) = [.base told] := congrArg (List.map TcpSettleUp.base) tells
  rw [List.flatMap_append, List.flatMap_cons, asked, List.singleton_append] at above
  rw [List.flatMap_append, List.flatMap_cons, given, List.singleton_append] at up
  obtain ⟨a, q, x, b, rfl, reads, left, right⟩ := split_at_call answered above.symm
  refine ⟨a, q, x, b, rfl, reads, ?_⟩
  have first := List.forall₂_take_append _ _ _ up
  obtain ⟨t, ts, read, rest, dropped⟩ := List.forall₂_cons_right_iff.mp (List.forall₂_drop_append _ _ _ up)
  have crossed := (dropped ▸ List.take_append_drop _ _).trans (ups_append a _)
  change _ = ups a ++ Told.answer (.inl x) :: ups b at crossed
  have told₁ := (answers_le first).trans (replies_le es₁)
  have told₂ := (answers_le rest).trans (replies_le es₂)
  -- An answer of another place leaves too many on one side.
  rcases List.append_eq_append_iff.mp crossed with ⟨m, -, later⟩ | ⟨m, earlier, later⟩
  · cases m with
    | nil => cases later; exact read
    | cons _ _ =>
      rw [List.cons_append] at later
      obtain ⟨-, rfl⟩ := List.cons.inj later
      simp only [List.countP_append, List.countP_cons, isAnswer, ↓reduceIte] at told₂
      omega
  · cases m with
    | nil => cases later; exact read
    | cons _ _ =>
      rw [List.cons_append] at later
      obtain ⟨rfl, -⟩ := List.cons.inj later
      rw [earlier] at told₁
      simp only [List.countP_append, List.countP_cons, isAnswer, ↓reduceIte] at told₁
      omega

end Events

end TcpTop
