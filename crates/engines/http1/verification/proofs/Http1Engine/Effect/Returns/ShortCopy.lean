import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.RetryRest
import FictionetEngineHttp1.Groups.rules_error_head

open Aeneas Aeneas.Std Result fictionet_engine_http1
open fictionet_core.byte_stream.octets

set_option autoImplicit false

namespace Http1EngineReturns
private theorem copy_loop (bytes : Slice U8) (out : Short) (limit i : Usize) :
    Returns (rules.short_copy_loop bytes out limit i) := by
  rw [rules.short_copy_loop.eq_1]
  split
  · rename_i more
    obtain ⟨j, inc, size⟩ := Http1Bridge.usize_add_ok i 1#usize (by scalar_tac)
    simp only [Short.room, lift, Array.to_slice_mut, core.slice.Slice.get_mut,
      core.slice.index.Usize.get_mut, core.slice.Slice.get, core.slice.index.Usize.get, inc]
    repeat' first
      | exact ⟨_, rfl⟩
      | exact copy_loop bytes _ limit j
      | simp only [bind_ok, uncurry_apply_pair]
      | split
  · exact ⟨_, rfl⟩
termination_by limit.val - i.val
decreasing_by all_goals scalar_tac

theorem short_copy_returns (bytes : Slice U8) : Returns (rules.short_copy bytes) := by
  obtain ⟨out, fresh⟩ : Returns Short.new := ⟨_, rfl⟩
  obtain ⟨_, copied⟩ := copy_loop bytes out (core.cmp.impls.OrdUsize.min bytes.len SHORT) 0#usize
  simp only [rules.short_copy, fresh, lift, bind_ok, copied, Short.keep]
  split <;> exact ⟨_, rfl⟩

end Http1EngineReturns
