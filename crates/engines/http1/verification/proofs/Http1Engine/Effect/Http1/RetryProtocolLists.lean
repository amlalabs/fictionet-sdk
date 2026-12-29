import Http1Engine.Effect.Http1.RetryRanges
import Http1BridgeSendProtocol

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender

variable {K : Type} (api : Knowledge K)

/-- The knowledge queries used for the selected protocol stack. -/
structure UpgradeQueries : Prop where
  honors : ∀ k stack, ∃ b, api.honors_request k stack = ok b
  layer : ∀ k lower upper, ∃ b, api.layer_below k lower upper = ok b
  prefers : ∀ k a b, ∃ yes, api.prefers k a b = ok yes

namespace Protocol

private theorem listed (bytes : Slice U8) (rs : Slice http1.send.Range) (wanted : Slice U8)
    (i : Usize) (found : Bool) :
    ∃ b, http1.send.listed_protocol_loop bytes rs wanted i found = ok b := by
  rw [http1.send.listed_protocol_loop.eq_1]
  split
  · obtain ⟨j, inc, size, entry⟩ := Ranges.step rs i ‹_›
    obtain ⟨_, read⟩ := part bytes rs.val[i.val].start rs.val[i.val].end
    simp only [Ranges.get, entry, inc, bind_ok]
    erw [read, bind_ok, protocol_matches_spec, bind_ok, bind_ok]
    exact listed bytes rs wanted j _
  · exact ⟨_, rfl⟩
termination_by rs.val.length - i.val
decreasing_by scalar_tac

private theorem reverse (v : Slice U8) (ps : Slice http1.send.Range) (other : Slice U8)
    (qs : Slice http1.send.Range) (i : Usize) (valid : Bool) :
    ∃ b, http1.send.protocol_lists_loop1 v ps other qs i valid = ok b := by
  rw [http1.send.protocol_lists_loop1.eq_1]
  split
  · rename_i test
    simp at test
    obtain ⟨j, inc, size, entry⟩ := Ranges.step qs i test.1
    obtain ⟨s, read⟩ := part other qs.val[i.val].start qs.val[i.val].end
    obtain ⟨_, check⟩ := listed v ps s 0#usize false
    simp only [Ranges.get, entry, read, http1.send.listed_protocol, check, inc, bind_ok]
    exact reverse v ps other qs j _
  · exact ⟨_, rfl⟩
termination_by qs.val.length - i.val
decreasing_by scalar_tac

private theorem ordered (calls : UpgradeQueries api) (k : K) (bytes : Slice U8)
    (rs : Slice http1.send.Range) (status : U16) (p : http1.send.Range) (i : Usize) (valid : Bool) :
    ∃ b, http1.send.ordered_after_loop api k bytes rs status p i valid = ok b := by
  rw [http1.send.ordered_after_loop.eq_1]
  split
  · rename_i test
    simp at test
    obtain ⟨j, inc, size, entry⟩ := Ranges.step rs i test.1
    obtain ⟨a, first⟩ := part bytes p.start p.end
    obtain ⟨b, later⟩ := part bytes rs.val[i.val].start rs.val[i.val].end
    obtain ⟨_, layer⟩ := calls.layer k a b
    obtain ⟨_, prefers⟩ := calls.prefers k b a
    have more := ordered calls k bytes rs status p j
    simp only [Ranges.get, entry, first, later, http1.send.protocol_ordered, layer, prefers,
      inc, bind_ok]
    split <;> simp only [bind_ok, uncurry_apply_pair] <;> exact more _
  · exact ⟨_, rfl⟩
termination_by rs.val.length - i.val
decreasing_by scalar_tac

private theorem forward (calls : UpgradeQueries api) (k : K) (v : Slice U8)
    (ps : Slice http1.send.Range) (other : Slice U8) (qs : Slice http1.send.Range)
    (status : U16) (i : Usize) (valid : Bool) :
    ∃ b, http1.send.protocol_lists_loop0 api k v ps other qs status i valid = ok b := by
  rw [http1.send.protocol_lists_loop0.eq_1]
  split
  · rename_i test
    simp at test
    obtain ⟨j, inc, size, entry⟩ := Ranges.step ps i test.1
    obtain ⟨s, read⟩ := part v ps.val[i.val].start ps.val[i.val].end
    obtain ⟨_, check⟩ := listed other qs s 0#usize false
    obtain ⟨_, order⟩ := ordered api calls k v ps status ps.val[i.val]
      (core.num.Usize.wrapping_add i 1#usize) true
    have more := forward calls k v ps other qs status j
    simp only [Ranges.get, entry, read, http1.send.listed_protocol, check, http1.send.ordered_after,
      order, lift, inc, bind_ok]
    split <;> simp only [bind_ok] <;> exact more _
  · exact ⟨_, rfl⟩
termination_by ps.val.length - i.val
decreasing_by scalar_tac

theorem lists (calls : UpgradeQueries api) (k : K) (v : Slice U8) (ps : Slice http1.send.Range)
    (other : Slice U8) (qs : Slice http1.send.Range) (status : U16) :
    ∃ b, http1.send.protocol_lists api k v ps other qs status = ok b := by
  obtain ⟨_, run⟩ := forward api calls k v ps other qs status 0#usize true
  rw [http1.send.protocol_lists, run, bind_ok]
  split
  · exact reverse v ps other qs _ _
  · exact ⟨_, rfl⟩

end Protocol
end Http1EnginePorts.Sender
