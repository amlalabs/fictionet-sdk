import LayerRfc.Seen
import LinkLayer.Effect.ReceiveLimit.Discovery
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

open LinkLayerTop (limited)
unseal limited

variable {lm : _root_.Link.Calls.LinkMemory}

theorem unlimited_limited {x : lm.State} (own : x.receive_limit = core.num.Usize.MAX) (limit : Usize) :
    limited core.num.Usize.MAX (limited limit x) = x := by
  cases x
  cases own
  rfl

/-- A run on the link without the limit is one on the link itself. -/
theorem lift_link {call : lm.State → Result lm.State} (kept : KeptBy limited call) {s x : lm.State}
    (ran : call (limited core.num.Usize.MAX s) = ok x) :
    ∃ s', call s = ok s' ∧ limited core.num.Usize.MAX s' = x ∧ s'.receive_limit = s.receive_limit := by
  obtain ⟨other, own⟩ := kept ran
  exact ⟨limited s.receive_limit x, other s.receive_limit, own, rfl⟩

theorem lift_snd {α : Type} {call : lm.State → Result (α × lm.State)} (kept : KeptBy limitSnd call)
    {s x : lm.State} {answer : α} (ran : call (limited core.num.Usize.MAX s) = ok (answer, x)) :
    ∃ s', call s = ok (answer, s') ∧ limited core.num.Usize.MAX s' = x ∧ s'.receive_limit = s.receive_limit := by
  obtain ⟨other, own⟩ := kept ran
  exact ⟨limited s.receive_limit x, other s.receive_limit, congrArg Prod.snd own, rfl⟩

theorem lift_fst {β : Type} {call : lm.State → Result (lm.State × β)} (kept : KeptBy limitFst call)
    {s x : lm.State} {written : β} (ran : call (limited core.num.Usize.MAX s) = ok (x, written)) :
    ∃ s', call s = ok (s', written) ∧ limited core.num.Usize.MAX s' = x ∧ s'.receive_limit = s.receive_limit := by
  obtain ⟨other, own⟩ := kept ran
  exact ⟨limited s.receive_limit x, other s.receive_limit, congrArg Prod.fst own, rfl⟩

/-- An arrival of a frame that fits, run on the link without the limit, is one on the link itself. -/
theorem lift_arrive {s x : lm.State} {now : U64}
    {frame : fictionet_interface_frames.Wire (Slice U8)}
    {answer : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (fits : frame.bytes.length ≤ s.receive_limit.val)
    (ran : lm.takes.arrive (limited core.num.Usize.MAX s) now frame = ok (answer, x)) :
    ∃ s', lm.takes.arrive s now frame = ok (answer, s') ∧ limited core.num.Usize.MAX s' = x ∧
      s'.receive_limit = s.receive_limit := by
  obtain ⟨other, own⟩ := receive_fitting_of_run s.receive_limit
    (Nat.not_lt.mp (LinkEffect.slice_len_not_gt_max frame.bytes)) fits ran
  exact ⟨limited s.receive_limit x, other, unlimited_limited own _, rfl⟩

theorem seen_without_limit (limit : Usize) :
    Machines.Calls.Seen lm.takes (limited core.num.Usize.MAX) (fun s => s.receive_limit = limit)
      (fun frame => frame.bytes.length ≤ limit.val) where
  same := by
    rintro ⟨⟩ ⟨⟩ rfl one eq
    simp only [limited, Link.mk.injEq] at eq one ⊢
    simp_all
  arrive := by
    rintro s x now b a rfl fits ran
    exact lift_arrive fits ran
  refused := by
    rintro s x now why rfl ran
    exact lift_link (call := (lm.takes.refused · now why)) (refused_kept lm.mem now why) ran
  held := fun _ => rfl
  held_refused := fun _ _ => rfl
  release := by
    rintro s x now k rfl ran
    exact lift_link (call := (lm.takes.HoldsInst.release · now k)) (release_kept lm.mem now k) ran
  pull := by
    rintro s x now p rfl ran
    exact lift_snd (call := (lm.takes.pull · now)) (pull_kept lm.mem now) ran
  header := by
    rintro s x rq o rfl ran
    exact lift_snd (call := (lm.takes.LayerInst.header · rq)) (header_kept lm.mem rq) ran
  forward_refusal := fun _ _ => rfl
  forward_prepared_refusal := fun _ _ _ => rfl
  wrap := by
    rintro s x now rq out out' rfl ran
    exact lift_fst (call := (lm.takes.LayerInst.wrap · now rq out)) (wrap_kept lm.mem now rq out) ran
  want := by
    rintro s x now rq rfl ran
    exact lift_link (call := (lm.takes.LayerInst.want · now rq)) (want_kept lm.mem now rq) ran
  prepare := by
    rintro s x now o rfl ran
    exact lift_snd (call := (lm.takes.LayerInst.prepare · now)) (prepare_kept lm.mem now) ran
  emit := by
    rintro s x now out out' rfl ran
    exact lift_fst (call := (lm.takes.LayerInst.emit · now out)) (emit_kept lm.mem now out) ran
  unsent := by
    rintro s x now why rfl ran
    exact lift_link (call := (lm.takes.LayerInst.unsent · now why)) (unsent_kept lm.mem now why) ran
  deferred := by
    rintro s x now rfl ran
    exact lift_link (call := (lm.takes.LayerInst.deferred · now)) (deferred_kept lm.mem now) ran
  unblocked := by
    rintro s x rfl ran
    exact lift_link (call := (lm.takes.LayerInst.unblocked)) (unblocked_kept lm.mem) ran
  wake := fun s => unlimited_wake s
  pull_seen := fun ran => (unlimited_pull ran).1
  header_seen := fun ran => (unlimited_header ran).1
  want_seen := fun ran => (unlimited_want ran).1
  prepare_seen := fun ran => (unlimited_prepare ran).1
  emit_seen := fun ran => (unlimited_emit ran).1
  unsent_seen := fun {_ _ _ why} ran => (unlimited_unsent (why := why) ran).1

end LinkReceiveLimit
