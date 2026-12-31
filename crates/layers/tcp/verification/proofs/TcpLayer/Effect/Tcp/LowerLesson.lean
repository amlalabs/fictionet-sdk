import TcpLayer.Effect.Tcp.DeferredChosen
import TcpLayer.Effect.Tcp.LayerDeferred
import TcpLayer.Effect.Tcp.LayerThenGrows
import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Effect.Tcp.LessonWalk
import TcpLayer.Effect.Tcp.ClearDeferred
import TcpLayer.Effect.Tcp.PullReport
import TcpLayer.Effect.Tcp.PullReportAt
import TcpLayer.Effect.Tcp.TakeGeneralLesson
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Effect.Tcp.TakesPull
import TcpLayer.Effect.Tcp.TooLargeChosen
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Tcp.WriteReset
import TcpLayer.Inv.TopInv.OfFrame

/-! # A report pulled and a segment sent preserve the pending path lesson

`pull`, `emit`, `unsent`, `deferred` and `unblocked` leave `aside` as they found it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.PathLesson

variable {M B E R O : Type} (mem : memory.Memory M B E R O) {s t : Tcp M B E R O} {now : U64}

theorem take_owed_keeps_aside {owed : Owed} (run : Tcp.take_owed mem s = ok (owed, t)) :
    aside t = aside s := by
  obtain ⟨_, _, _, -, rfl⟩ := Tcp.take_owed_shape run
  rfl

private theorem write_reset_keeps_aside {out out' : Slice U8} (run : Tcp.write_reset mem s out = ok (t, out')) :
    aside t = aside s := by
  rw [Tcp.write_reset_eq] at run
  obtain ⟨⟨owed, _⟩, taken, run⟩ := Library.bind_ok_inv run
  rw [← take_owed_keeps_aside mem taken]
  rw [uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, chosen, run⟩ := Library.bind_ok_inv run
  rw [uncurry_apply_pair] at run
  have same := chosen
  rcases TcpLayerWalk.ite_cases same with ⟨-, same⟩ | ⟨-, same⟩
  on_goal 2 => obtain ⟨_, -, same⟩ := Library.bind_ok_inv same
  all_goals
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj same
    walk_lesson with_reducible
      (have result := Library.ok_pair_inj run
       obtain ⟨rfl, -⟩ := result
       rfl)

private theorem grow_sent_keeps_aside {chosen : Prepared} (run : Tcp.grow_sent mem s chosen = ok t) :
    aside t = aside s := by
  rw [Tcp.grow_sent_rest mem run]

theorem write_chosen_keeps_aside {out out' : Slice U8}
    (run : Tcp.write_chosen mem s now out = ok (t, out')) : aside t = aside s := by
  rw [Tcp.write_chosen_eq] at run
  obtain ⟨⟨_, _⟩, clock, run⟩ := Library.bind_ok_inv run
  rw [← step_clock_keeps_aside mem clock]
  walk_lesson with_reducible (first
    | (have result := Library.ok_pair_inj run
       obtain ⟨rfl, -⟩ := result
       rfl)
    | (have bound := Library.bind_ok_inv run; obtain ⟨_, call, run⟩ := bound; split_pairs
       rw [← write_reset_keeps_aside mem call]))

/-- `emit` preserves the pending path lesson. -/
theorem emit_keeps_aside {out out' : Slice U8}
    (run : (TcpLayerTopInv.tcpTakes mem).LayerInst.emit s now out = ok (t, out')) : aside t = aside s := by
  obtain ⟨_, write, grow⟩ := Tcp.layer_emit_ok.mp run
  exact (grow_sent_keeps_aside mem grow).trans (write_chosen_keeps_aside mem write)

private theorem unsent_chosen_keeps_aside (run : Tcp.unsent_chosen mem s now = ok t) :
    aside t = aside s := by
  rw [Tcp.unsent_chosen_eq] at run
  obtain ⟨⟨_, _⟩, clock, run⟩ := Library.bind_ok_inv run
  rw [← step_clock_keeps_aside mem clock]
  walk_lesson with_reducible (first
    | (obtain rfl := Library.ok_inj run; rfl)
    | (have bound := Library.bind_ok_inv run; obtain ⟨_, call, run⟩ := bound; split_pairs
       rw [← take_owed_keeps_aside mem call]))

private theorem too_large_chosen_keeps_aside {limit : icmp.Limit}
    (run : Tcp.too_large_chosen mem s now limit = ok t) : aside t = aside s := by
  rw [Tcp.too_large_chosen_eq] at run
  split at run
  · exact unsent_chosen_keeps_aside mem run
  · exact unsent_chosen_keeps_aside mem run
  · obtain ⟨⟨conn, _⟩, _, run⟩ := Library.bind_ok_inv run
    rw [uncurry_apply_pair] at run
    cases conn with
    | none =>
      dsimp only at run
      exact (unsent_chosen_keeps_aside mem run).trans rfl
    | some conn =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      rcases TcpLayerWalk.ite_cases run with ⟨-, run⟩ | ⟨-, run⟩
      · obtain ⟨⟨_, _⟩, clock, run⟩ := Library.bind_ok_inv run
        obtain rfl := Library.ok_inj run
        exact (step_clock_keeps_aside mem clock).trans rfl
      · exact (unsent_chosen_keeps_aside mem run).trans rfl

/-- `deferred` preserves the pending path lesson. -/
theorem deferred_keeps_aside (run : (TcpLayerTopInv.tcpTakes mem).LayerInst.deferred s now = ok t) :
    aside t = aside s := by
  replace run := (Tcp.layer_deferred_eq mem s now).symm.trans run
  rw [Tcp.deferred_chosen_eq] at run
  obtain ⟨⟨_, _⟩, clock, run⟩ := Library.bind_ok_inv run
  rw [← step_clock_keeps_aside mem clock]
  walk_lesson with_reducible (first
    | (obtain rfl := Library.ok_inj run; rfl)
    | (have bound := Library.bind_ok_inv run; obtain ⟨_, call, run⟩ := bound; split_pairs
       rw [← take_owed_keeps_aside mem call]))

theorem refused_keeps_aside {why : TcpLayerTopInv.Nr} (run : Tcp.refusedChosen mem s now why = ok t) :
    aside t = aside s := by
  unfold Tcp.refusedChosen at run
  cases why with
  | TooLarge => exact too_large_chosen_keeps_aside mem run
  | Arguments | NoRoute =>
    dsimp only at run
    split at run
    · exact deferred_keeps_aside mem run
    all_goals exact unsent_chosen_keeps_aside mem run
  | LocalNetwork => exact unsent_chosen_keeps_aside mem run
  | AddressUnreachable6 =>
    obtain ⟨⟨_, _, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    exact (unsent_chosen_keeps_aside mem run).trans rfl

/-- `unsent` preserves the pending path lesson. -/
theorem unsent_keeps_aside {why : TcpLayerTopInv.Nr}
    (run : (TcpLayerTopInv.tcpTakes mem).LayerInst.unsent s now why = ok t) : aside t = aside s := by
  obtain ⟨_, refuse, grow⟩ := Tcp.layer_unsent_ok.mp run
  exact (grow_sent_keeps_aside mem grow).trans (refused_keeps_aside mem refuse)

/-- `unblocked` preserves the pending path lesson. -/
theorem unblocked_keeps_aside (run : (TcpLayerTopInv.tcpTakes mem).LayerInst.unblocked s = ok t) :
    aside t = aside s := by
  replace run := (Tcp.layer_unblocked_eq mem s).symm.trans run
  split at run
  · rw [Tcp.clear_deferred_eq] at run
    walk_lesson with_reducible (obtain rfl := Library.ok_inj run; rfl)
  · obtain rfl := Library.ok_inj run; rfl

/-- `pull` preserves the pending path lesson. -/
theorem pull_keeps_aside {p : fictionet_core.layer.Pulled TcpLayerTopInv.Ab}
    (run : (TcpLayerTopInv.tcpTakes mem).pull s now = ok (p, t)) : aside t = aside s := by
  replace run := (Tcp.takes_pull_eq mem s now).symm.trans run
  obtain ⟨mid, moved, run⟩ := Library.bind_ok_inv run
  have same : aside mid = aside s := by
    split at moved
    · obtain ⟨⟨_, _⟩, clock, moved⟩ := Library.bind_ok_inv moved
      obtain rfl := Library.ok_inj moved
      exact step_clock_keeps_aside mem clock
    · obtain rfl := Library.ok_inj moved; rfl
  rw [← same]
  split at run
  · rw [Tcp.pull_report_at_eq] at run
    obtain ⟨⟨_, _⟩, clock, run⟩ := Library.bind_ok_inv run
    rw [← step_clock_keeps_aside mem clock]
    rw [uncurry_apply_pair, Tcp.pull_report_eq] at run
    walk_lesson with_reducible lesson_return
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; rfl

theorem emit_keeps_lesson {out out' : Slice U8}
    (run : (TcpLayerTopInv.tcpTakes mem).LayerInst.emit s now out = ok (t, out')) : t.too_big = s.too_big :=
  congrArg Prod.fst (emit_keeps_aside mem run)

theorem deferred_keeps_lesson (run : (TcpLayerTopInv.tcpTakes mem).LayerInst.deferred s now = ok t) :
    t.too_big = s.too_big := congrArg Prod.fst (deferred_keeps_aside mem run)

theorem unsent_keeps_lesson {why : TcpLayerTopInv.Nr}
    (run : (TcpLayerTopInv.tcpTakes mem).LayerInst.unsent s now why = ok t) : t.too_big = s.too_big :=
  congrArg Prod.fst (unsent_keeps_aside mem run)

theorem unblocked_keeps_lesson (run : (TcpLayerTopInv.tcpTakes mem).LayerInst.unblocked s = ok t) :
    t.too_big = s.too_big := congrArg Prod.fst (unblocked_keeps_aside mem run)

theorem pull_keeps_lesson {p : fictionet_core.layer.Pulled TcpLayerTopInv.Ab}
    (run : (TcpLayerTopInv.tcpTakes mem).pull s now = ok (p, t)) : t.too_big = s.too_big :=
  congrArg Prod.fst (pull_keeps_aside mem run)

end TcpEffect.PathLesson
