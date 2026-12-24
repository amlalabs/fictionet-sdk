import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Top.LookupOwed

/-! # Calls that keep every lookup

`LookupsKept a b`: what waits for a lookup at `a` waits for it at `b`. Every call keeps the lookups but one that
reads an ARP packet, and a pull that hands IP a notice: that one keeps the waits (`WaitsUntil.pull`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

variable {a b c : ArrayLink} {address : U32} {now t : U64}

/-- A lookup that waits until after a time at `a` does at `b`, and one whose end IP hears of at `a` is so at `b`. -/
structure LookupsKept (a b : ArrayLink) : Prop where
  waits : ∀ {address t}, WaitsUntil a address t → WaitsUntil b address t
  owed : ∀ {address}, LookupOwed a address → LookupOwed b address

/-- A pull keeps the waits, whatever it hands up. -/
theorem WaitsUntil.pull {answer} (waits : WaitsUntil a address t) (ran : linkTakes.pull a now = ok (answer, b)) :
    WaitsUntil b address t :=
  pull_preserves waitsKeeper waits ran

namespace LookupsKept

theorem refl (a : ArrayLink) : LookupsKept a a := ⟨id, id⟩

theorem trans (first : LookupsKept a b) (second : LookupsKept b c) : LookupsKept a c :=
  ⟨second.waits ∘ first.waits, second.owed ∘ first.owed⟩

private theorem of_keeper (kept : ∀ {P : ArrayLink → Prop}, Keeper P (fun _ => False) False → P a → P b) :
    LookupsKept a b :=
  ⟨kept { waitsKeeper with notice := fun took => took.elim }, kept lookupOwedKeeper⟩

theorem step (kept : StepKept a b) : LookupsKept a b := of_keeper fun K held => K.step held kept

theorem prepare {o} (ran : linkLayer.prepare a now = ok (o, b)) : LookupsKept a b :=
  of_keeper fun K held => prepare_preserves K held ran

theorem emit {out out' : Slice U8} (ran : linkLayer.emit a now out = ok (b, out')) : LookupsKept a b :=
  of_keeper fun K held => emit_preserves K held ran

theorem want {request} (ran : linkLayer.want a now request = ok b) : LookupsKept a b :=
  of_keeper fun K held => want_preserves K held ran

theorem wrap {request} {out out' : Slice U8} (ran : linkLayer.wrap a now request out = ok (b, out')) :
    LookupsKept a b :=
  of_keeper fun K held => wrap_preserves K held ran

theorem wrap_resolved {request mac} {out out' : Slice U8}
    (ran : Link.wrap_resolved Mem a now request mac out = ok (b, out')) : LookupsKept a b :=
  of_keeper fun K held => wrap_resolved_preserves K held ran

/-- A header writes only the hint of the table. -/
theorem header {request answer} (ran : linkLayer.header a request = ok (answer, b)) : LookupsKept a b := by
  have hint (table : LinkCoherent a ∧ Distinct a) := header_preserves_coherent table.1 ran
  refine ⟨fun held => ?_, fun held => ?_⟩ <;> obtain ⟨frame, coherent⟩ := hint held.table
  · exact ⟨⟨coherent, held.table.2.same (by rw [frame])⟩, EmptySpacedAt.of_rows held.spaced (by rw [frame]) (by rw [frame]),
      fun le => (held.waits (by rwa [frame] at le)).of_rows (by rw [frame])⟩
  · exact ⟨held.ready.unread (by rw [frame]; rfl), ⟨coherent, held.table.2.same (by rw [frame])⟩,
      held.owed_of (by rw [frame]) (rowOpen_of_rows (by rw [frame]))⟩

theorem send_to {request answer} (ran : Link.send_to Mem a request = ok (answer, b)) : LookupsKept a b :=
  header (header_of_send_to Mem _ _ _ _ ran).choose_spec

/-- A frame that Link does not take itself. -/
theorem arrive {below answer} (ran : linkTakes.arrive a now below = ok (answer, b)) (more : answer ≠ .Done) :
    LookupsKept a b :=
  ⟨(·.arrive ran more), (·.arrive ran more)⟩

/-- A pull that hands nothing up. -/
theorem pull (ran : linkTakes.pull a now = ok (.Nothing, b)) : LookupsKept a b := ⟨(·.pull ran), (·.pull ran)⟩

end LookupsKept

end LinkLayerTop
