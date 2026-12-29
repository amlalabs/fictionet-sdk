import Http1Engine.Effect.Http1.RetryWrittenChecks

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender

theorem append (out : alloc.vec.Vec U8) (bytes : Slice U8)
    (fits : out.length + bytes.length ≤ Usize.max) :
    ∃ next, http1.send.append out bytes = ok next ∧ next.val = out.val ++ bytes.val := by
  obtain ⟨_, copy, eq, _⟩ := Http1ChunkLine.of_spec
    (Std.List.clone_spec (clone := core.clone.CloneU8.clone) (l := bytes.val) (fun _ _ => rfl))
  simp only [http1.send.append, alloc.vec.Vec.extend_from_slice, fits, ↓reduceDIte, copy, bind_tc_ok]
  exact ⟨_, rfl, by simp [eq]⟩

theorem comma (out : alloc.vec.Vec U8) (found : Bool)
    (room : found = true → out.val.length < Usize.max) :
    ∃ next, (if found then alloc.vec.Vec.push out 44#u8 else ok out) = ok next ∧
      next.val.length ≤ out.val.length + (if found then 1 else 0) := by
  split
  · obtain ⟨_, run, eq⟩ := Library.ok_of_spec (alloc.vec.Vec.push_spec out 44#u8 (room ‹_›))
    exact ⟨_, run, by simp [eq]⟩
  · exact ⟨_, rfl, by simp⟩

end Http1EnginePorts.Sender
