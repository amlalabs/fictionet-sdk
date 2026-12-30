import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.WakeWork
import Http1Engine.Effect.Http1.Active
import Http1Engine.Effect.Http1.ReadMessage

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns

theorem arrival_returns (ops : Supplied aR aM cB hH kK cC)
    (ev : fictionet_interface_byte_stream.Event B) :
    Returns (rules.Http1.receive_stream aR aM cB hH kK cC s ev) := by
  cases ev
  case Data span =>
    obtain ⟨_, backing, _⟩ := OctetsProofs.backing_len_spec aR
      (fun b => (ops.read b).choose) (fun b => (ops.read b).choose_spec) span
    obtain ⟨_, timed⟩ := wake_timed_out aR aM cB hH kK cC s
    simp only [rules.Http1.receive_stream, OctetsProofs.len_spec, backing, timed, active_eq, bind_ok]
    repeat' first | exact ⟨_, rfl⟩ | split
  case Ended =>
    cases closed : s.below <;>
      simp only [rules.Http1.receive_stream, closed, bind_ok, uncurry_apply_pair] <;> exact ⟨_, rfl⟩
  all_goals exact ⟨_, rfl⟩

end Http1EngineReturns
