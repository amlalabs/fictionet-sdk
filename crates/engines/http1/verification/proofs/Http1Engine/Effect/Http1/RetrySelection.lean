import Http1Engine.Effect.Http1.RetryCountedFields
import Http1Engine.Effect.Http1.RetryResponseEncoding

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_engine_http1
open Http1EngineRuns Http1EngineRules
open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1EnginePorts.Response

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}


open CountedFields

private theorem name_length (v : Slice U8) (i : Usize) :
    ∃ n, fields.name_length_loop v i = ok n := by
  obtain ⟨_, byte⟩ := at_returns v i
  rw [fields.name_length_loop.eq_1, byte, bind_ok, lift, bind_ok]
  split
  · rename_i step
    have lt : i.val < v.val.length := by simpa [Slice.len] using (Bool.and_eq_true _ _ |>.mp step).1
    obtain ⟨j, inc, eq⟩ := Http1Bridge.usize_add_ok i 1#usize (by scalar_tac)
    rw [inc, bind_ok]
    exact name_length v j
  · exact ⟨_, rfl⟩
termination_by v.val.length - i.val
decreasing_by scalar_tac

private theorem tail (v : Slice U8) (i : Usize) : ∃ out, fields.tail v i = ok out := by
  simp only [fields.tail, core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  split <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩

private theorem exact_loop (a b : Slice U8) (i : Usize) (equal : Bool) :
    ∃ result, fields.exact_loop a b i equal = ok result := by
  rw [fields.exact_loop.eq_1]
  split
  · rename_i step
    have lt : i.val < a.val.length := by simpa [Slice.len] using (Bool.and_eq_true _ _ |>.mp step).2
    obtain ⟨_, ax⟩ := at_returns a i
    obtain ⟨_, by'⟩ := at_returns b i
    obtain ⟨j, inc, eq⟩ := Http1Bridge.usize_add_ok i 1#usize (by scalar_tac)
    simp only [ax, by', inc, bind_ok]
    exact exact_loop a b j _
  · exact ⟨_, rfl⟩
termination_by a.val.length - i.val
decreasing_by scalar_tac

private theorem protocol (a b : Slice U8) : ∃ result, fields.same_protocol a b = ok result := by
  obtain ⟨n, an⟩ := name_length a 0#usize
  obtain ⟨m, bm⟩ := name_length b 0#usize
  obtain ⟨x, ax⟩ := part_returns a 0#usize n
  obtain ⟨y, by'⟩ := part_returns b 0#usize m
  obtain ⟨_, eq⟩ := same x y
  obtain ⟨_, ta⟩ := tail a n
  obtain ⟨_, tb⟩ := tail b m
  simp only [fields.same_protocol, fields.name_length, an, bm, ax, by', eq, ta, tb, bind_ok,
    fields.exact]
  split
  · rw [bind_ok]; exact ⟨_, rfl⟩
  · refine CodecInputProofs.bind_total _ _ (exact_loop _ _ _ _) (fun _ => ⟨_, rfl⟩)

theorem lists (v : Slice U8)
    (wanted : Slice U8) (found : Bool) (i : Usize) :
    ∃ b, fields.lists_protocol_loop v wanted found i = ok b := by
  rw [fields.lists_protocol_loop.eq_1]
  split
  · rename_i step
    obtain ⟨room, inside⟩ := cursor (v := v) step
    refine (member v i room inside).elim fun m spec => ?_
    obtain ⟨read, more, lo, hi⟩ := spec
    obtain ⟨view, part, _⟩ := part_spec v m.start m.end lo hi
    obtain ⟨_, eq⟩ := protocol wanted view
    simp only [read, part, eq, bind_ok]
    exact lists v wanted _ m.next
  · exact ⟨_, rfl⟩
termination_by v.length + 1 - i.val
decreasing_by omega

private theorem selected (offer v : Slice U8)
    (all : Bool) (i : Usize) :
    ∃ b, rules.selected_from_loop offer v all i = ok b := by
  rw [rules.selected_from_loop.eq_1]
  split
  · rename_i step
    obtain ⟨room, inside⟩ := cursor (v := v) step
    refine (member v i room inside).elim fun m spec => ?_
    obtain ⟨read, more, lo, hi⟩ := spec
    obtain ⟨view, part, _⟩ := part_spec v m.start m.end lo hi
    obtain ⟨_, eq⟩ := lists offer view false 0#usize
    simp only [read, part, fields.lists_protocol, eq, bind_ok]
    exact selected offer v _ m.next
  · exact ⟨_, rfl⟩
termination_by v.length + 1 - i.val
decreasing_by omega

variable {h : H}

private theorem line_returns (calls : HeadCalls hH) (i : Usize) :
    ∃ b, rules.Http1.selected_line_offered aR aM cB hH kK cC s h i = ok b := by
  obtain ⟨row, entry⟩ := calls.field h i
  cases row with
  | none => simp [rules.Http1.selected_line_offered, entry]
  | some field =>
    obtain ⟨bytes, octets⟩ := calls.octets h
    obtain ⟨nm, nameRead⟩ := part_returns bytes field.name.start field.name.end
    obtain ⟨v, valueRead⟩ := part_returns bytes field.value.start field.value.end
    simp only [rules.Http1.selected_line_offered, entry, octets, nameRead, valueRead, lift, bind_ok]
    refine CodecInputProofs.bind_total _ _ (same _ _) fun b => ?_
    split
    · have get := TableProofs.get_spec s.exchanges s.oldest
      generalize (s.exchanges.rows.val[s.oldest.val]?).bind TableProofs.valueOf = record at get
      rw [get, bind_ok]
      cases record with
      | none => exact ⟨_, rfl⟩
      | some req =>
        dsimp only
        cases offered : req.request.upgrade with
        | none => exact ⟨_, rfl⟩
        | some offer => exact selected _ _ _ _
    · exact ⟨_, rfl⟩

private theorem selection_loop (calls : HeadCalls hH)
    {count} (read : hH.fields h = ok count) (all : Bool) (i : Usize) :
    ∃ b, rules.Http1.response_selects_offered_loop aR aM cB hH kK cC s h all i = ok b := by
  rw [rules.Http1.response_selects_offered_loop.eq_1, read, bind_ok]
  split
  · rename_i step
    have inside : i.val < count.val := by simpa using (Bool.and_eq_true _ _ |>.mp step).2
    obtain ⟨_, line⟩ := line_returns aR aM cB hH kK cC (s := s) (h := h) calls i
    obtain ⟨j, inc, eq⟩ := Http1Bridge.usize_add_ok i 1#usize (by scalar_tac)
    simp only [line, inc, bind_ok]
    exact selection_loop calls read _ j
  · exact ⟨_, rfl⟩
termination_by count.val - i.val
decreasing_by scalar_tac

/-- Both scans advance even when a value takes the whole slice. -/
theorem selection_returns (calls : HeadCalls hH) :
    ∃ b, rules.Http1.response_selects_offered aR aM cB hH kK cC s h = ok b := by
  obtain ⟨_, read⟩ := calls.count h
  exact selection_loop aR aM cB hH kK cC calls read _ _

end Http1EnginePorts.Response
