import Http1Engine.Effect.Returns.Field
import Http1Engine.Effect.Returns.Fields
import Http1Engine.Effect.Returns.Octets
import Http1Engine.Effect.Http1.RetryCountedFields

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EnginePorts

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

private theorem value_span_loop (octets label : Slice U8) (count i : Usize) :
    Returns (Http1.value_span_loop aR aM cB hH kK cC s octets label count i) := by
  rw [Http1.value_span_loop.eq_1]
  split
  · obtain ⟨row, atRow⟩ := field_returns aR aM cB hH kK cC s i
    rw [atRow, bind_ok]
    cases row with
    | none => exact ⟨_, rfl⟩
    | some row =>
      obtain ⟨nm, read⟩ := part_returns octets row.name.start row.name.end
      obtain ⟨_, compared⟩ := CountedFields.same nm label
      simp only [read, compared, bind_ok]
      split
      · exact ⟨_, rfl⟩
      · obtain ⟨j, add, next⟩ := Http1Bridge.usize_add_ok i 1#usize (by scalar_tac)
        rw [add, bind_ok]
        exact value_span_loop octets label count j
  · exact ⟨_, rfl⟩
termination_by count.val - i.val
decreasing_by all_goals scalar_tac

/-- Looking up a field returns for any name and any state in which the
caller's buffer can be read. -/
theorem field_value_returns (read : ∀ b, Returns (aR.as_ref b)) (label : Slice U8) :
    Returns (Http1.field_value aR aM cB hH kK cC s label) := by
  obtain ⟨octets, view⟩ := octets_returns aR aM cB hH kK cC s read
  obtain ⟨count, size⟩ := fields_returns aR aM cB hH kK cC s
  obtain ⟨value, found⟩ := value_span_loop aR aM cB hH kK cC s octets label count 0#usize
  simp only [Http1.field_value, Http1.value_span, view, size, found, bind_ok]
  cases value with
  | none => exact ⟨_, rfl⟩
  | some span =>
    obtain ⟨_, bytes⟩ := part_returns octets span.start span.end
    simp only [bytes, bind_ok]
    exact ⟨_, rfl⟩

end Http1EngineReturns
