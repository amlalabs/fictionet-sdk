import DhcpEngine.ClientCalls
import DhcpEngine.Effect.Queue.Queued
import DhcpEngine.Effect.Result

/-! # Which caller operations construction uses -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_core

set_option autoImplicit false

namespace DhcpReturns

variable {B M O Q V W S : Type}

/-- The loop in the ring constructor depends only on the slice it has
borrowed. Instantiate the existing queue proof on that slice itself. -/
private theorem clear_returns {T : Type} (rows : Slice (Option T)) :
    ∃ out, queue.Ring.new_loop rows 0#usize = ok out := by
  let read : core.convert.AsRef (Slice (Option T)) (Slice (Option T)) := ⟨fun s => ok s⟩
  let write : core.convert.AsMut (Slice (Option T)) (Slice (Option T)) := ⟨fun s => ok (s, id)⟩
  have law : Machines.Storage.SliceLawful read write := by
    intro s
    have held : ∀ y : Slice (Option T), y.length = s.length → read.as_ref (id y) = ok y :=
      fun _ _ => rfl
    have readBack := And.intro (show write.as_mut s = ok (s, id) from rfl) held
    exact ⟨s, id, rfl, readBack⟩
  obtain ⟨q, new, -⟩ := RingProofs.new_spec law (slots := rows) (rows := rows) rfl
  simp only [queue.Ring.new, write, bind_ok, uncurry_apply_pair] at new
  obtain ⟨out, run, -⟩ := DhcpEffect.bind_eq_ok.mp new
  exact ⟨out, run⟩

theorem ring_returns {inst : Memory M B O Q V W S} (calls : BuilderCalls inst) (slots : Q) :
    ∃ q, queue.Ring.new inst.coreconvertAsRefSelf_OutputsSliceOptionOutputInst
      inst.coreconvertAsMutSelf_OutputsSliceOptionOutputInst slots = ok q := by
  obtain ⟨⟨rows, back⟩, write⟩ := calls.writeOutputs slots
  obtain ⟨out, clear⟩ := clear_returns rows
  simp only [queue.Ring.new, write, bind_ok, uncurry_apply_pair, clear]
  exact ⟨_, rfl⟩

end DhcpReturns
