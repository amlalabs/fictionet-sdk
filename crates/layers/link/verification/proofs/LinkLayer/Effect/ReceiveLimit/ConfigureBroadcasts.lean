import LinkLayer.Effect.ReceiveLimit.Receive
import LinkLayer.Effect.ReceiveLimit.EgressBase
import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Effect.ReceiveLimit.RearmArp

/-! The IPv4 broadcasts set, with the neighbours they clear: the same under any receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkEffect LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace LinkReceiveLimit

open LinkLayerTop (limited)
unseal limited

variable {lm : _root_.Link.Calls.LinkMemory}
variable {M A N O N6 R6 D6 Ow OU : Type} {mem : memory.Memory M A N O N6 R6 D6 Ow OU}

private theorem forgotten_limited (limit : Usize) {cur start : Link M A N O N6 R6 D6 Ow OU} {at_ : Usize}
    (forgot : FailureForgotten mem cur at_ start) :
    FailureForgotten mem (limited limit cur) at_ (limited limit start) ∧
      start.receive_limit = cur.receive_limit := by
  cases forgot with
  | kept asRef read other => exact ⟨.kept asRef read other, rfl⟩
  | cleared asRef read named asMut write => exact ⟨.cleared asRef read named asMut write, rfl⟩

/-- The pass over the neighbours reads no receive limit. -/
private theorem loop_limited (limit : Usize) {cur final : Link M A N O N6 R6 D6 Ow OU} {at_ : Usize}
    (run : SetIpv4BroadcastsLoopRun mem cur at_ final) :
    SetIpv4BroadcastsLoopRun mem (limited limit cur) at_ (limited limit final) ∧
      final.receive_limit = cur.receive_limit := by
  induction run with
  | done past => exact ⟨.done past, rfl⟩
  | @clear cur start mid final at_ _ _ _ _ _ _ _ low forgot asRef read broadcast forget asMut write next _ ih =>
    rw [forget_neighbour_hint_eq, ok.injEq] at forget
    subst forget
    exact ⟨.clear (mid := limited limit (forgottenHintLink start at_)) low (forgotten_limited limit forgot).1 asRef read broadcast
      (forget_neighbour_hint_eq ..) asMut write next ih.1, ih.2.trans (forgotten_limited limit forgot).2⟩
  | keep low forgot asRef read other next _ ih =>
    exact ⟨.keep low (forgotten_limited limit forgot).1 asRef read other next ih.1,
      ih.2.trans (forgotten_limited limit forgot).2⟩

/-- `Link.set_ipv4_broadcasts` does not read the receive limit and returns the one it got. -/
theorem set_ipv4_broadcasts_kept (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (broadcasts : Slice U32) :
    KeptBy limited (fun s => Link.set_ipv4_broadcasts mem s broadcasts) := by
  intro before after ran
  obtain ⟨w, run⟩ := set_ipv4_broadcasts_to_run mem before broadcasts after ran
  obtain ⟨_, trim⟩ : ∃ used, w.afterTrim = { w.afterLoop with neighbours_used := used } := by
    have trimmed := (trim_neighbours_effect mem _ _).mp run.trimCall
    generalize w.afterTrim = out at trimmed ⊢
    cases trimmed with | ok _ _ => exact ⟨_, rfl⟩
  refine ⟨fun limit => set_ipv4_broadcasts_of_run mem _ _ _
    (w := { w with afterLoop := limited limit w.afterLoop, afterTrim := limited limit w.afterTrim }) {
      bcastMut := run.bcastMut
      copyRun := run.copyRun
      loopRun := (loop_limited limit run.loopRun).1
      trimCall := by
        have trimmed := (trim_neighbours_effect mem _ _).mp run.trimCall
        refine (trim_neighbours_effect mem _ _).mpr ?_
        generalize w.afterTrim = out at trimmed ⊢
        cases trimmed with | ok asRef loop => exact .ok (s := limited limit w.afterLoop) asRef loop
      rearmCall := (rearm_arp_kept mem run.rearmCall).1 limit
      outEq := by rw [run.outEq]; rfl }, ?_⟩
  have same : after.receive_limit = before.receive_limit := by
    rw [run.outEq, trim]; exact (loop_limited 0#usize run.loopRun).2
  exact same ▸ rfl

/-- The same call on the comparison Link returns the comparison of the actual Link,
which keeps its limit. -/
theorem unlimited_set_ipv4_broadcasts {before after : lm.State} {broadcasts : Slice U32}
    (run : Link.set_ipv4_broadcasts lm.mem before broadcasts = ok after) :
    Link.set_ipv4_broadcasts lm.mem (limited core.num.Usize.MAX before) broadcasts = ok (limited core.num.Usize.MAX after) ∧
      after.receive_limit = before.receive_limit := by
  obtain ⟨same, kept⟩ := set_ipv4_broadcasts_kept lm.mem broadcasts run
  exact ⟨same core.num.Usize.MAX, (congrArg (fun p => p.receive_limit) kept).symm⟩

end LinkReceiveLimit
