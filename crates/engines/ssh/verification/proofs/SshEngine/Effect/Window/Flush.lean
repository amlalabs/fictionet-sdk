import FictionetEngineSsh.Groups.step_Server_flush_one
import SshEngine.Effect.Transport
import SshEngine.Effect.Window.Sent

/-! # Packets that leave -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)
open SshEngine.StrictRun (pair_ok)

set_option autoImplicit false

namespace SshEngine.Window

variable {B W A N M : Type} {s mid next : engine.Server B W A N M} {buf : world.Bytes B}
  {w : world.World W B N M} {a : world.Accounts A B} {read : B → Slice U8}
  {done now ins outs : List (types.Msg B N)} {acc : Account} {n p : U32} {sent : engine.Sent B}
  {m : types.Msg B N}

/-- A packet goes to the adapter's queue. -/
theorem Tie.emit (h : Tie read done now ins outs s acc)
    (said : ((given outs s ++ (mark m).toList).filterMap Sum.getLeft? ++
      ((items s.ready).filterMap readyMark).filterMap Sum.getLeft?).Sublist acc.said)
    (run : engine.Server.emit buf w a s m = ok next) :
    Tie read done now ins outs next
      { acc with opened := acc.opened ++ (mark m).toList.filterMap Sum.getRight? } := by
  simpa only [List.append_nil] using (moves_emit run).tie h said

/-- What the oldest waiting record becomes. -/
theorem Tie.take_ready {o : Option (types.Msg B N)} (h : Tie read done now ins outs s acc)
    (run : engine.Server.take_ready buf w a s = ok (o, next)) :
    Quiet s next ∧ ∀ m, o = some m →
      ((given outs next ++ (mark m).toList).filterMap Sum.getLeft? ++
        ((items next.ready).filterMap readyMark).filterMap Sum.getLeft?).Sublist acc.said ∧
      ∀ n peer window, mark m = some (.inr ⟨n, peer, window⟩) → window = acc.size ∧
        match peer with
        | none => ∃ more, (n :: more).Subperm acc.opens ∧
            ((items next.held).filterMap mark).Subperm (more.map fun n => .inr ⟨n, none, acc.size⟩)
        | some p => ((p, n) :: ((items next.ready).filterMap readyMark).filterMap Sum.getRight?).Sublist
            acc.confirms := by
  rw [engine.Server.take_ready] at run
  obtain ⟨x, _, pop, run⟩ := pair_ok run
  obtain ⟨-, all, -⟩ := Queue.pop h.ready pop
  have said := h.said
  have confirms := h.confirms
  cases x with
  | none =>
    cases Result.ok.injEq.mp run
    exact ⟨by constructor <;> grind, nofun⟩
  | some x =>
    simp only [all, Option.toList_some, List.singleton_append] at said confirms
    cases x with
    | Held =>
      obtain ⟨m, _, pop, run⟩ := pair_ok run
      cases Result.ok.injEq.mp run
      obtain ⟨-, all, -⟩ := Queue.pop h.held pop
      refine ⟨by constructor <;> grind, fun m found => ?_⟩
      subst found
      have opens := h.opens
      rw [all, Option.toList_some, List.singleton_append] at opens
      cases counts : mark m with
      | none => exact ⟨by simpa [given, readyMark, List.filterMap_cons] using said, nofun⟩
      | some y =>
        rw [List.filterMap_cons_some counts] at opens
        obtain ⟨n, waits, rfl⟩ := List.mem_map.mp (opens.subset List.mem_cons_self)
        refine ⟨by simpa [given, readyMark, List.filterMap_cons] using said, ?_⟩
        rintro _ _ _ ⟨⟩
        have split_ := List.perm_cons_erase waits
        exact ⟨rfl, _, split_.symm.subperm,
          (List.subperm_cons _).mp (opens.trans (split_.map _).subperm)⟩
    | _ =>
      obtain ⟨_, note, run⟩ := bind_ok_inv run
      cases Result.ok.injEq.mp run
      refine ⟨by constructor <;> grind, fun m found => ?_⟩
      subst found
      simp only [engine.Server.message] at note
      first
      | cases Result.ok.injEq.mp note
      | (obtain ⟨_, -, note⟩ := bind_ok_inv note; cases Result.ok.injEq.mp note)
      refine ⟨by simpa [given, mark, readyMark, List.filterMap_cons] using said, ?_⟩
      rintro _ _ _ ⟨⟩
      all_goals exact ⟨h.size.symm, by simpa [readyMark, List.filterMap_cons] using confirms⟩

/-- What the server must note on a channel once the packet left. -/
inductive Kind (clone : core.clone.Clone B) : types.Msg B N → Prop
  | close {p : U32} : Kind clone (.ChannelClose p)
  | ask {n window most : U32} {kind} : Kind clone (.ChannelOpen n window most kind)
  | confirm {p n window most : U32} {data : B} : Kind clone (.ChannelOpenConfirmation p n window most data)
  /-- The packet opens nothing and there is nothing to note. -/
  | plain (m : types.Msg B N) (opens : (mark m).toList.filterMap Sum.getRight? = [])
      (tell : ∀ sent, engine.sent_of clone m = ok sent → ¬ Marks sent) : Kind clone m

theorem kind (clone : core.clone.Clone B) (m : types.Msg B N) : Kind clone m := by
  cases m
  case ChannelClose => exact .close
  case ChannelOpen => exact .ask
  case ChannelOpenConfirmation => exact .confirm
  all_goals
    refine .plain _ rfl fun sent tell => ?_
    first
    | cases Result.ok.injEq.mp tell
    | (obtain ⟨_, -, tell⟩ := bind_ok_inv tell; cases Result.ok.injEq.mp tell)
    exact id

theorem steady_flush_service (h : Steady read now ins outs s)
    (run : engine.Server.flush_service buf w a s = ok next) : Steady read now ins outs next := by
  obtain ⟨done, acc, sound, h⟩ := h
  rw [engine.Server.flush_service] at run
  obtain ⟨o, mid, take, run⟩ := pair_ok run
  obtain ⟨quiet, record⟩ := h.take_ready take
  have h := quiet.tie h
  cases o with
  | none => cases Result.ok.injEq.mp run; exact ⟨_, _, sound, h⟩
  | some m =>
    obtain ⟨said, opens⟩ := record m rfl
    obtain ⟨sent, tell, rest⟩ := bind_ok_inv run
    obtain ⟨out, emit, effects⟩ := bind_ok_inv rest
    cases kind buf.corecloneCloneInst m with
    | close =>
      cases Result.ok.injEq.mp tell
      exact closed_effects (by simpa [mark, List.filterMap_cons] using h.emit said emit) sound effects
    | @ask n =>
      cases Result.ok.injEq.mp tell
      obtain ⟨rfl, more, waits, fewer⟩ := opens _ _ _ rfl
      have h : Tie read done now ins outs mid { acc with opens := more } := { h with opens := fewer }
      have h := h.emit said emit
      have sound := sound.drop (.refl _) waits
      have ours := sound.opens_for n List.mem_cons_self
      have account := h.asks n.val
      cases held : item out.openings n.val with
      | none => rw [held] at account; simp_all
      | some o =>
        exact ⟨_, _, sound.ask_sent rfl (account.trans (by rw [held]; rfl)),
          opened_effects h held effects⟩
    | @confirm p n =>
      cases Result.ok.injEq.mp tell
      obtain ⟨rfl, waits⟩ := opens _ _ _ rfl
      have h : Tie read done now ins outs mid { acc with
          confirms := ((items mid.ready).filterMap readyMark).filterMap Sum.getRight? } := { h with confirms := .refl _ }
      have h := h.emit said emit
      have sound := sound.drop waits (.refl _)
      have theirs := sound.confirms_for p n List.mem_cons_self
      have account := h.chans n.val
      cases held : item out.channels n.val with
      | none => rw [held] at account; simp_all
      | some ch =>
        rw [held, Option.map_some] at account
        have peer : ch.peer = p := by
          rw [account] at theirs
          simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at theirs
          exact theirs.1.1
        exact ⟨_, _, sound.confirm rfl account,
          confirmed_effects h held peer effects⟩
    | plain _ none_ plain =>
      exact (quiet_effects (plain _ tell) effects).steady
        ⟨_, _, sound, by simpa [none_] using h.emit said emit⟩

theorem steady_flush_transport (h : Steady read now ins outs s)
    (run : engine.Server.flush_transport buf w a s = ok next) : Steady read now ins outs next := by
  have h₀ := h
  obtain ⟨done, acc, sound, h⟩ := h
  rw [engine.Server.flush_transport] at run
  obtain ⟨o, queue, pop, run⟩ := pair_ok run
  obtain ⟨-, all, -⟩ := Queue.pop h.transport pop
  have popped : Quiet s { s with transport_ready := queue } := by constructor <;> grind
  cases o with
  | none => cases Result.ok.injEq.mp run; exact popped.steady h₀
  | some m =>
    have none_ : mark m = none := by
      have := h.plain
      rw [all] at this
      cases eq : mark m <;> simp [eq] at this ⊢
    obtain ⟨sent, tell, rest⟩ := bind_ok_inv run
    obtain ⟨out, emit, effects⟩ := bind_ok_inv rest
    cases kind buf.corecloneCloneInst m with
    | plain _ _ plain =>
      exact (popped.trans ((quiet_emit emit none_).trans (quiet_effects (plain _ tell) effects))).steady h₀
    | _ => cases none_

/-- Only data is sent in parts. -/
private theorem part_plain {cut : U64} {whole : types.Msg B N}
    (run : step.data_prefix buf whole cut = ok (some m)) : mark m = none := by
  cases whole
  case ChannelData | ChannelExtendedData =>
    obtain ⟨_, -, run⟩ := bind_ok_inv run
    simp only [lift, bind_ok] at run
    split at run
    · cases Result.ok.injEq.mp run
    · obtain ⟨_, -, run⟩ := bind_ok_inv run
      cases Result.ok.injEq.mp run
      rfl
  all_goals cases Result.ok.injEq.mp run

theorem prefix_plain {cut : U64} (run : step.Server.flush_plan buf w a s = ok (some (.Prefix cut m))) :
    mark m = none := by
  rw [step.Server.flush_plan] at run
  split at run
  · cases Result.ok.injEq.mp run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨_, -, run⟩ := bind_ok_inv run
  obtain ⟨plan, choose, run⟩ := bind_ok_inv run
  cases plan with
  | some plan =>
    cases Result.ok.injEq.mp run
    cases (selected buf w a s _ _ (by simp [aborts]) choose).transport
  | none =>
    dsimp only at run
    repeat' first
      | (with_reducible apply bind_ok_inv at run); obtain ⟨_, _, run⟩ := run
      | split at run
    all_goals first
      | cases Result.ok.injEq.mp run; exact part_plain ‹_›
      | cases Result.ok.injEq.mp run

/-- What is left of the data says as little about the window. -/
theorem drop_plain {cut : U64} {rest : types.Msg B N}
    (run : step.drop_data_prefix buf m cut = ok rest) : mark rest = mark m := by
  cases m <;> first
    | cases Result.ok.injEq.mp run; rfl
    | obtain ⟨_, -, run⟩ := bind_ok_inv run; cases Result.ok.injEq.mp run; rfl

theorem steady_flush_one {more : Bool} (h : Steady read now ins outs s)
    (run : step.Server.flush_one buf w a s = ok (more, next)) : Steady read now ins outs next := by
  rw [step.Server.flush_one] at run
  obtain ⟨plan, choose, run⟩ := bind_ok_inv run
  cases plan with
  | none => cases Result.ok.injEq.mp run; exact h
  | some plan =>
    cases plan with
    | Disconnect reason =>
      obtain ⟨_, stop, run⟩ := bind_ok_inv run
      cases Result.ok.injEq.mp run
      exact (quiet_disconnect stop).steady h
    | Transport =>
      obtain ⟨_, flush, run⟩ := bind_ok_inv run
      cases Result.ok.injEq.mp run
      exact steady_flush_transport h flush
    | Service =>
      obtain ⟨_, flush, run⟩ := bind_ok_inv run
      cases Result.ok.injEq.mp run
      exact steady_flush_service h flush
    | Prefix cut first =>
      obtain ⟨m, back, front, run⟩ := pair_ok run
      obtain ⟨held, cut, run⟩ := bind_ok_inv run
      obtain ⟨_, emit, run⟩ := bind_ok_inv run
      cases Result.ok.injEq.mp run
      have shorter : Same mark s.held held := fun kept => by
        obtain ⟨first, after⟩ := Queue.front_mut kept front
        cases m with
        | none =>
          cases Result.ok.injEq.mp cut
          exact ⟨(after none).1, by simp [(after none).2, List.head?_eq_none_iff.mp first.symm]⟩
        | some m =>
          obtain ⟨rest, drop, cut⟩ := bind_ok_inv cut
          cases Result.ok.injEq.mp cut
          obtain ⟨kept, items⟩ := after (some rest)
          obtain ⟨_, all⟩ := List.head?_eq_some_iff.mp first.symm
          exact ⟨kept, by simp [items, all, List.filterMap_cons, drop_plain drop]⟩
      have shorter : Quiet s { s with held } := { Quiet.refl with held := shorter }
      exact (shorter.trans (quiet_emit emit (prefix_plain choose))).steady h

end SshEngine.Window
