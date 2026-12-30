import Http1Engine.Effect.Core.Octets
import FictionetEngineHttp1.Groups.Http1_rest
import Http1Engine.Effect.Http1.RetryWriter

open Aeneas Aeneas.Std Result fictionet_engine_http1
open fictionet_core.byte_stream.octets
open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1EnginePorts

/-- Copying starts at output position zero. Both cursors advance together,
so even at the largest stop the output cursor cannot overflow. -/
private theorem copy_returns (a : Array U8 64#usize) (out : Short) (stop i j : Usize)
    (behind : j.val ≤ i.val) : ∃ result, Short.part_loop a out stop i j = ok result := by
  rw [Short.part_loop, loop.eq_1]
  by_cases more : i < stop
  · obtain ⟨i', inc, src⟩ := Http1Bridge.usize_add_ok i 1#usize (by scalar_tac)
    obtain ⟨j', next, dst⟩ := Http1Bridge.usize_add_ok j 1#usize (by scalar_tac)
    have copied : ∃ out', Short.part_loop.body a stop out i j = ok (.cont (out', i', j')) := by
      simp only [Short.part_loop.body, ite_eq_left more, lift, bind_ok, Array.to_slice_mut,
        core.slice.Slice.get, core.slice.index.Usize.get,
        core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, inc, next]
      split <;> simp only [bind_ok, uncurry_apply_pair] <;> split <;>
        simp only [bind_ok] <;> exact ⟨_, rfl⟩
    obtain ⟨out', step⟩ := copied
    simp only [step, bind_ok]
    exact copy_returns a out' stop i' j' (by scalar_tac)
  · simp only [Short.part_loop.body, ite_eq_right more, bind_ok]
    exact ⟨_, rfl⟩
termination_by stop.val - i.val
decreasing_by scalar_tac

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

open fictionet_core.piece

theorem octets_part_bound (clones : ∀ b, ∃ copy, cB.clone b = ok copy)
    (bytes : Octets B) (start stop : Usize) :
    ∃ rest, Octets.part aR cB bytes start stop = ok rest ∧
      Http1EngineLengthBody.olen rest ≤ stop.val - start.val := by
  cases bytes with
  | Range whole =>
    obtain ⟨_, cloned⟩ := clones whole.bytes
    have width : ∃ n, (if start < stop then stop - start else ok 0#usize) = ok n ∧
        n.val = stop.val - start.val := by
      split
      · obtain ⟨n, sub, _⟩ := Http1ChunkLine.of_spec
          (Usize.sub_spec (x := stop) (y := start) (by scalar_tac))
        exact ⟨n, sub, (Http1EngineLengthBody.usub_ok sub).2⟩
      · exact ⟨_, rfl, by scalar_tac⟩
    obtain ⟨_, size, len⟩ := width
    simp only [Octets.part, Piece.Insts.CoreCloneClone.clone, cloned, Piece.skip,
      OctetsProofs.piece_len_spec, lift, bind_ok, size, Piece.truncate]
    split
    · simp only [bind_ok]
      refine ⟨_, rfl, ?_⟩
      simp only [Http1EngineLengthBody.olen, core.num.Usize.saturating_add_val_eq]
      omega
    · rename_i bound
      simp only [bind_ok]
      refine ⟨_, rfl, ?_⟩
      simp only [UScalar.lt_equiv, Http1EngineLengthBody.usize_saturating_sub_val] at bound
      simp only [Http1EngineLengthBody.olen]
      omega
  | Short short =>
    obtain ⟨out, fresh⟩ : ∃ out, Short.new = ok out := ⟨_, rfl⟩
    obtain ⟨n, limit, le⟩ : ∃ n, (if stop < short.len then ok stop else ok short.len) = ok n ∧
        n.val ≤ stop.val := by
      split <;> exact ⟨_, rfl, by scalar_tac⟩
    obtain ⟨⟨_, _⟩, copied⟩ := copy_returns short.octets out n start 0#usize (by simp)
    simp only [Octets.part, Short.part, fresh, limit, copied, bind_ok, uncurry_apply_pair]
    have count := Http1EngineLengthBody.short_part_loop short.octets n (out, start, 0#usize) _ copied
    refine ⟨_, rfl, ?_⟩
    simp only [Http1EngineLengthBody.olen] at count ⊢
    scalar_tac

theorem octets_part_returns (clones : ∀ b, ∃ copy, cB.clone b = ok copy)
    (bytes : Octets B) (start stop : Usize) :
    ∃ rest, Octets.part aR cB bytes start stop = ok rest := by
  obtain ⟨_, ran, _⟩ := octets_part_bound aR cB clones bytes start stop
  exact ⟨_, ran⟩

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- Only a buffer-backed range needs the caller's clone operation. -/
theorem rest_returns (clones : ∀ b, ∃ copy, cB.clone b = ok copy)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    ∃ answer after, Http1.rest aR aM cB hH kK cC s = ok (answer, after) := by
  unfold Http1.rest
  split
  · cases held : s.segment with
    | none => exact ⟨_, _, rfl⟩
    | some part =>
      obtain ⟨_, copied⟩ := octets_part_returns aR cB clones part.bytes part.at
        (OctetsProofs.length part.bytes)
      simp only [core.option.Option.take, uncurry_apply_pair, OctetsProofs.len_spec, bind_ok, copied]
      exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- Even without any caller guarantees, a returned state differs only
in the receive slot, which is cleared after handoff. -/
theorem rest_frame {answer} (ran : Http1.rest aR aM cB hH kK cC s = ok (answer, next)) :
    next = if s.handed then { s with segment := none } else s := by
  unfold Http1.rest at ran
  split at ran
  · rename_i handed
    rw [ite_eq_left handed]
    simp only [core.option.Option.take, uncurry_apply_pair, OctetsProofs.len_spec, bind_ok] at ran
    split at ran
    · exact (Prod.mk.inj (Library.ok_inj ran)).2.symm
    · obtain ⟨_, _, done⟩ := bind_eq_ok.mp ran
      exact (Prod.mk.inj (Library.ok_inj done)).2.symm
  · rename_i before
    rw [ite_eq_right before]
    exact (Prod.mk.inj (Library.ok_inj ran)).2.symm

theorem rest_keeps {answer} (ran : Http1.rest aR aM cB hH kK cC s = ok (answer, next))
    (held : RetryQueues s ∧ WriterSafe s) : RetryQueues next ∧ WriterSafe next := by
  rw [rest_frame aR aM cB hH kK cC ran]
  split <;> exact held

end Http1EnginePorts
