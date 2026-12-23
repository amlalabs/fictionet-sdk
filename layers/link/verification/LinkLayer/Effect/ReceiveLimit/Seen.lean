import LayerRfc.Seen
import LinkLayer.Effect.ReceiveLimit.Arrive
import LinkLayer.Effect.ReceiveLimit.EgressDeferred
import LinkLayer.Effect.ReceiveLimit.EgressEmit
import LinkLayer.Effect.ReceiveLimit.EgressHeader
import LinkLayer.Effect.ReceiveLimit.EgressPrepare
import LinkLayer.Effect.ReceiveLimit.EgressPull
import LinkLayer.Effect.ReceiveLimit.EgressRefused
import LinkLayer.Effect.ReceiveLimit.EgressRelease
import LinkLayer.Effect.ReceiveLimit.EgressUnblocked
import LinkLayer.Effect.ReceiveLimit.EgressUnsent
import LinkLayer.Effect.ReceiveLimit.EgressWake
import LinkLayer.Effect.ReceiveLimit.EgressWant
import LinkLayer.Effect.ReceiveLimit.EgressWrap

/-! # A link seen without its receive limit

Every call of a link with the limit `limit` does what it does on the same link with no limit; an arrival
does if its frame is no longer than `limit`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree LinkLayerState

set_option autoImplicit false

namespace LinkReceiveLimit

theorem unbounded_withLimit {x : ArrayLink} (own : x.receive_limit = core.num.Usize.MAX) (limit : Usize) :
    unboundedReceive (withLimit limit x) = x := by
  cases x
  cases own
  rfl

/-- A run on the link without the limit is one on the link itself. -/
theorem lift_link {call : ArrayLink → Result ArrayLink} (kept : KeptBy withLimit call) {s x : ArrayLink}
    (ran : call (unboundedReceive s) = ok x) :
    ∃ s', call s = ok s' ∧ unboundedReceive s' = x ∧ s'.receive_limit = s.receive_limit := by
  obtain ⟨other, own⟩ := kept ran
  exact ⟨withLimit s.receive_limit x, other s.receive_limit, own, rfl⟩

theorem lift_snd {α : Type} {call : ArrayLink → Result (α × ArrayLink)} (kept : KeptBy limitSnd call)
    {s x : ArrayLink} {answer : α} (ran : call (unboundedReceive s) = ok (answer, x)) :
    ∃ s', call s = ok (answer, s') ∧ unboundedReceive s' = x ∧ s'.receive_limit = s.receive_limit := by
  obtain ⟨other, own⟩ := kept ran
  exact ⟨withLimit s.receive_limit x, other s.receive_limit, congrArg Prod.snd own, rfl⟩

theorem lift_fst {β : Type} {call : ArrayLink → Result (ArrayLink × β)} (kept : KeptBy limitFst call)
    {s x : ArrayLink} {written : β} (ran : call (unboundedReceive s) = ok (x, written)) :
    ∃ s', call s = ok (s', written) ∧ unboundedReceive s' = x ∧ s'.receive_limit = s.receive_limit := by
  obtain ⟨other, own⟩ := kept ran
  exact ⟨withLimit s.receive_limit x, other s.receive_limit, congrArg Prod.fst own, rfl⟩

/-- An arrival of a frame that fits, run on the link without the limit, is one on the link itself. -/
theorem lift_arrive {s x : ArrayLink} {now : U64}
    {frame : fictionet_interface_frames.Wire (Slice U8)}
    {answer : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (fits : frame.bytes.length ≤ s.receive_limit.val)
    (ran : linkTakes.arrive (unboundedReceive s) now frame = ok (answer, x)) :
    ∃ s', linkTakes.arrive s now frame = ok (answer, s') ∧ unboundedReceive s' = x ∧
      s'.receive_limit = s.receive_limit := by
  obtain ⟨other, own⟩ := receive_fitting_of_run s.receive_limit
    (Nat.not_lt.mp (LinkEffect.slice_len_not_gt_max frame.bytes)) fits ran
  exact ⟨withLimit s.receive_limit x, other, unbounded_withLimit own _, rfl⟩

theorem seen_without_limit (limit : Usize) :
    Machines.Calls.Seen linkTakes unboundedReceive (fun s => s.receive_limit = limit)
      (fun frame => frame.bytes.length ≤ limit.val) where
  same := by
    rintro ⟨⟩ ⟨⟩ rfl one eq
    simp only [unboundedReceive, Link.mk.injEq] at eq one ⊢
    simp_all
  arrive := by
    rintro s x now b a rfl fits ran
    exact lift_arrive fits ran
  refused := by
    rintro s x now why rfl ran
    exact lift_link (call := (linkTakes.refused · now why)) (refused_kept Mem now why) ran
  held := fun _ => rfl
  held_refused := fun _ _ => rfl
  release := by
    rintro s x now k rfl ran
    exact lift_link (call := (linkTakes.HoldsInst.release · now k)) (release_kept Mem now k) ran
  pull := by
    rintro s x now p rfl ran
    exact lift_snd (call := (linkTakes.pull · now)) (pull_kept Mem now) ran
  header := by
    rintro s x rq o rfl ran
    exact lift_snd (call := (linkTakes.LayerInst.header · rq)) (header_kept Mem rq) ran
  forward_refusal := fun _ _ => rfl
  forward_prepared_refusal := fun _ _ _ => rfl
  wrap := by
    rintro s x now rq out out' rfl ran
    exact lift_fst (call := (linkTakes.LayerInst.wrap · now rq out)) (wrap_kept Mem now rq out) ran
  want := by
    rintro s x now rq rfl ran
    exact lift_link (call := (linkTakes.LayerInst.want · now rq)) (want_kept Mem now rq) ran
  prepare := by
    rintro s x now o rfl ran
    exact lift_snd (call := (linkTakes.LayerInst.prepare · now)) (prepare_kept Mem now) ran
  emit := by
    rintro s x now out out' rfl ran
    exact lift_fst (call := (linkTakes.LayerInst.emit · now out)) (emit_kept Mem now out) ran
  unsent := by
    rintro s x now why rfl ran
    exact lift_link (call := (linkTakes.LayerInst.unsent · now why)) (unsent_kept Mem now why) ran
  deferred := by
    rintro s x now rfl ran
    exact lift_link (call := (linkTakes.LayerInst.deferred · now)) (deferred_kept Mem now) ran
  unblocked := by
    rintro s x rfl ran
    exact lift_link (call := (linkTakes.LayerInst.unblocked)) (unblocked_kept Mem) ran
  wake := fun s => unboundedReceive_wake s
  pull_seen := fun ran => (unboundedReceive_pull ran).1
  header_seen := fun ran => (unboundedReceive_header ran).1
  want_seen := fun ran => (unboundedReceive_want ran).1
  prepare_seen := fun ran => (unboundedReceive_prepare ran).1
  emit_seen := fun ran => (unboundedReceive_emit ran).1
  unsent_seen := fun {_ _ _ why} ran => (unboundedReceive_unsent (why := why) ran).1

end LinkReceiveLimit
