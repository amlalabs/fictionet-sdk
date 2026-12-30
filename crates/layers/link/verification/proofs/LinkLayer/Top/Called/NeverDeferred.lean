import LinkLayer.Effect.Learn
import LinkLayer.Effect.MarkKept.EveryCall
import LinkLayer.Effect.New
import LinkLayer.Effect.Unblocked
import LinkLayer.Top.Called

/-! # A link that was never told of a deferral -/

open Aeneas.Std LinkLayerState LinkEffect LinkMarkKept

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- When `deferred` is not one of the calls, the link holds no deferral. -/
theorem LinkCalled.never_deferred {config : fictionet_layer_link.memory.Config} {s : lm.State}
    (called : LinkCalled config False s) : s.deferred = .Never := by
  induction called with
  | new ran => exact link_new_deferred _ _ _ _ _ _ _ _ ran
  | advance _ ran ih => exact (advance_mark _ ran).trans ih
  | arrive _ ran ih => exact (arrive_mark _ ran).trans ih
  | @refused _ now why _ _ ran ih => exact (refused_mark lm.mem (now := now) (why := why) ran).trans ih
  | pull _ ran ih => exact (pull_mark _ ran).trans ih
  | prepare _ ran ih => exact (prepare_mark _ ran).trans ih
  | emit _ ran ih => exact (emit_mark _ ran).trans ih
  | @unsent _ _ why _ _ ran ih => exact (unsent_mark _ (why := why) ran).trans ih
  | deferred may => exact may.elim
  | unblocked _ ran => cases Library.ok_inj ((unblocked_eq lm.mem _).symm.trans ran); rfl
  | want _ ran ih => exact (want_mark _ ran).trans ih
  | want_retry _ ran ih => exact (want_retry_mark _ ran).trans ih
  | header _ ran ih => exact (header_mark _ ran).trans ih
  | wrap _ ran ih => exact (wrap_mark _ ran).trans ih
  | send_to _ ran ih => exact (send_to_mark _ ran).trans ih
  | wrap_resolved _ ran ih => exact (wrap_resolved_mark _ ran).trans ih
  | learn _ ran ih => exact (merge_mark _ (merge_of_learn ran)).trans ih
  | call _ ran ih => exact (call_mark _ ran).trans ih
  | address4 _ ran ih => exact (address4_mark _ ran).trans ih
  | request _ ran ih => exact (request_mark _ ran).trans ih
  | set_ipv4_broadcasts _ ran ih => exact (set_ipv4_broadcasts_mark _ ran).trans ih
  | set_hardware_addr _ ran ih => exact (set_hardware_addr_mark _ ran).trans ih
  | set_receive_limit _ ran ih => exact (set_receive_limit_mark _ ran).trans ih

/-- So it puts off nothing now, and its wake is that of its timers. -/
theorem LinkCalled.puts_nothing_off {config : fictionet_layer_link.memory.Config} {s : lm.State}
    (called : LinkCalled config False s) : deferredAt s.deferred s.now = false := by
  rw [called.never_deferred]; rfl

#print axioms LinkCalled.never_deferred
#print axioms LinkCalled.puts_nothing_off

end LinkLayerTop
