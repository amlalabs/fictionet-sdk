import LinkLayer.Effect.MarkFree.PruneOwed
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.Unblocked
import LinkLayer.Effect.Advance
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Nd.Wire.Octets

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
  have notEmpty : (withMark .Never s3).owed_len ≠ 0#usize := by
    intro h
    have h0 : s3.owed_len.val = 0 := by
      have := congrArg UScalar.val h
      simpa [withMark] using this
    omega
  obtain ⟨item, hitem, -⟩ := Library.ok_of_spec
    (Slice.index_usize_spec (withMark .Never s3).owed.to_slice (withMark .Never s3).owed_start
      (by simpa [withMark, Slice.length, Array.val_to_slice, s3.owed.property] using startBelow))
  obtain ⟨n_len, post_len⟩ := LinkLayerNdWire.owed_len_of_spec item
  exact ⟨withMark .Never s, LinkEffect.unblocked_eq lm.mem s, { len := n_len, requested := (), least := 0#usize },
    withMark .Never s3, (LinkEffect.prepare_effect lm.mem _ now _ _).mpr
      (.owed settle' rfl notEmpty (mem_owed_ref _) hitem post_len.run)⟩

end LinkLayerNdBridge
