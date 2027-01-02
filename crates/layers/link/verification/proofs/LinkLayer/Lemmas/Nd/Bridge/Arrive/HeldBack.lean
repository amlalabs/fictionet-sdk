import LinkLayer.Effect.MarkFree.PruneOwed
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.Unblocked
import LinkLayer.Effect.Advance
import LinkLayer.Inv.State.Mark
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.AskTotal

/-! # A frame held back only by the deferral mark

`advance`, `timers` and `prune_owed` read no deferral mark (`Effect/MarkFree`):
clearing the mark before them gives what clearing it after them gives
(`withMark_advance`, `withMark_timers`, `withMark_prune_owed`). So when
`prepare`'s prefix leaves an owed frame, `unblocked` then `prepare` offers it:
`Machines.Calls.HeldBack` (`heldBack_of_settle`), whatever the mark was. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkMarkFree

set_option autoImplicit false

namespace LinkLayerNdBridge

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `advance` commutes with setting the deferral mark. -/
theorem withMark_advance {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (e : When) (now : U64) :
    Link.advance mem (withMark e s) now = (Link.advance mem s now >>= fun r => ok (withMark e r)) := by
  rw [LinkEffect.advance_eq, LinkEffect.advance_eq, bind_tc_ok]
  rfl

/-- `timers` commutes with setting the deferral mark. -/
theorem withMark_timers {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (e : When) (now : U64) :
    discovery.Link.timers mem (withMark e s) now =
      (discovery.Link.timers mem s now >>= fun r => ok (withMark e r)) := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27⟩ := s
  simp only [withMark]
  rw [timers_mark, timers_mark]
  simp only [withMark, bind_tc_eq, Std.bind_assoc, Std.bind_ok]

/-- `prune_owed` commutes with setting the deferral mark. -/
theorem withMark_prune_owed {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (e : When) (now : U64) :
    discovery.Link.prune_owed mem (withMark e s) now =
      (discovery.Link.prune_owed mem s now >>= fun r => ok (withMark e r)) := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27⟩ := s
  simp only [withMark]
  rw [pruneOwed_mark, pruneOwed_mark]
  simp only [withMark, bind_tc_eq, Std.bind_assoc, Std.bind_ok]

/-- When `prepare`'s prefix (`advance`, due timers, `prune_owed`) leaves an
owed frame, `unblocked` then `prepare` offers it. -/
theorem heldBack_of_settle {s s1 s2 s3 : lm.State} {now : U64}
    (settle : LinkEffect.PrepareSettle lm.mem s now s1 s2 s3)
    (asks : ∃ header t, LinkEffect.PrepareAsk lm.mem (withMark .Never s3) header t)
    (owed : 0 < s3.owed_len.val) (startBelow : s3.owed_start.val < 8) :
    Machines.Calls.HeldBack lm.takes s now := by
  have hadv : Link.advance lm.mem (withMark .Never s) now = ok (withMark .Never s1) := by
    rw [withMark_advance, settle.advance, bind_tc_ok]
  have htim : LinkEffect.PrepareTimers lm.mem (withMark .Never s1) (withMark .Never s2) := by
    cases settle.timers with
    | due hdue run =>
      refine .due hdue ?_
      change discovery.Link.timers lm.mem (withMark .Never s1) s1.now = _
      rw [withMark_timers, run, bind_tc_ok]
    | early hdue => exact .early hdue
  have hpr : LinkEffect.PreparePrune lm.mem (withMark .Never s2) (withMark .Never s1).now
      (withMark .Never s3) := by
    cases settle.prune with
    | owed hpos run =>
      refine .owed hpos ?_
      change discovery.Link.prune_owed lm.mem (withMark .Never s2) s1.now = _
      rw [withMark_prune_owed, run, bind_tc_ok]
    | empty hpos => exact .empty hpos
  have settle' : LinkEffect.PrepareSettle lm.mem (withMark .Never s) now (withMark .Never s1)
      (withMark .Never s2) (withMark .Never s3) :=
    { advance := hadv, timers := htim, prune := hpr }
  obtain ⟨header, t, run⟩ := owed_offered settle' rfl asks (fun none_ => by
    have : s3.owed_len = 0#usize := none_
    simp [this] at owed) startBelow
  exact ⟨withMark .Never s, LinkEffect.unblocked_eq lm.mem s, header, t, (LinkEffect.prepare_effect lm.mem _ now _ _).mpr run⟩

/-- When `prepare`'s prefix leaves an owed frame, `prepare` offers one, or the layer below holds it back. -/
theorem owes_of_settle {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {s s1 s2 s3 : lm.State} {now : U64}
    (settle : LinkEffect.PrepareSettle lm.mem s now s1 s2 s3) (inv : StateInv c s3 q) (owed : 0 < s3.owed_len.val) :
    Machines.Calls.OwesPrepare lm.takes s now ∨ Machines.Calls.HeldBack lm.takes s now := by
  cases free : LinkEffect.deferredAt s3.deferred s3.now with
  | true => exact .inr (heldBack_of_settle settle (ask_total (inv.mark .Never nofun nofun)) owed inv.owed_start_lt)
  | false =>
    obtain ⟨header, t, run⟩ :=
      owed_offered settle free (ask_total inv) (fun none_ => by simp [none_] at owed) inv.owed_start_lt
    exact .inl ⟨header, t, (LinkEffect.prepare_effect lm.mem s now _ _).mpr run⟩

end LinkLayerNdBridge
