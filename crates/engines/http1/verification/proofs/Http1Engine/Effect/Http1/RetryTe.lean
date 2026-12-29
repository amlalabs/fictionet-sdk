import Http1Engine.Effect.Http1.RetryTeMember
import Http1Engine.Effect.Http1.RetrySingleRow
import Http1Engine.Effect.Http1.RetryAppend

open Aeneas Aeneas.Std Result fictionet_proto_http1
open http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender.Te

private theorem reads (bytes : Slice U8) : SingleRow.Reads inst (fun _ => 0) bytes := by
  intro m rows c last fit _
  obtain ⟨result, run, next⟩ := read bytes m rows c fit.le
  refine ⟨result, run, fun yes => ?_⟩
  exact ⟨(next yes).1, (next yes).2.trans last, Nat.zero_le _⟩

theorem returns (bytes : Slice U8) (recipient : Bool) (coding : Slice U8) :
    ∃ result, http1.send.te bytes recipient coding = ok result := by
  obtain ⟨_, add, _⟩ := append (alloc.vec.Vec.new U8) coding (by
    change 0 + coding.length ≤ Usize.max
    scalar_tac)
  simp only [http1.send.te, add, SingleRow.make, lift, bind_ok]
  refine CodecInputProofs.bind_total _ _ ?_ ?_
  · obtain ⟨_, run, _⟩ := SingleRow.list _ _ (reads bytes) _ rfl _
    exact ⟨_, run⟩
  · rintro ⟨_, _⟩
    exact ⟨_, rfl⟩

end Http1EnginePorts.Sender.Te
