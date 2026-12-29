import Http1Engine.Effect.Http1.RetryCodingNames
import Http1Engine.Effect.Http1.RetryCombined
import Http1Engine.Effect.Http1.RetryTe

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender

private theorem acceptable (v : Slice U8) (ns : Slice http1.send.Range)
    (offer : Option (Slice U8)) (i chunked : Usize) (allowed : Bool) :
    ∃ result, http1.send.codings_acceptable_loop v ns offer i chunked allowed = ok result := by
  rw [http1.send.codings_acceptable_loop.eq_1]
  split
  · rename_i test
    simp at test
    obtain ⟨j, inc, size, entry⟩ := Ranges.step ns i test.1
    obtain ⟨nm, read⟩ := part v ns.val[i.val].start ns.val[i.val].end
    have more := acceptable v ns offer j
    simp only [Ranges.get, entry, read, lift, send_same_spec, inc, bind_ok]
    split
    · simp only [bind_ok, uncurry_apply_pair]
      exact more _ _
    · cases offer with
      | none =>
        simp only [bind_ok, uncurry_apply_pair]
        exact more _ _
      | some bytes =>
        obtain ⟨⟨_, _, _⟩, te⟩ := Te.returns bytes true nm
        simp only [te, bind_ok, uncurry_apply_pair]
        exact more _ _
  · exact ⟨_, rfl⟩
termination_by ns.val.length - i.val
decreasing_by scalar_tac

variable {h : Headers} {src : Slice http1.lines.Row} {fs : List Http1Spec.Field}

theorem response_codings (chain : Chained h src fs) (count : h.count.val = fs.length)
    (ctx : http1.send.ServerSendCtx) (version : http1.start.Version) (status : U16) :
    ∃ b, http1.send.response_codings ctx h version status = ok b := by
  simp only [http1.send.response_codings, lift, exact_spec, Headers.lines, Head.lines_of_spec,
    at_least_11_spec, bind_ok]
  refine CodecInputProofs.bind_total _ _ (combined_value chain count _) ?_
  rintro (_ | v)
  · exact ⟨_, rfl⟩
  obtain ⟨o, names⟩ := Coding.names (alloc.vec.Vec.deref v)
  simp only [names]
  split
  · exact ⟨_, rfl⟩
  rw [bind_ok]
  cases o with
  | none => exact ⟨_, rfl⟩
  | some ns =>
    obtain ⟨⟨_, _⟩, run⟩ := acceptable (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref ns)
      ctx.request_te 0#usize 0#usize true
    simp only [http1.send.codings_acceptable, run, bind_ok, uncurry_apply_pair]
    exact ⟨_, rfl⟩

end Http1EnginePorts.Sender
