import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Receive
import Http1Engine.Effect.Returns.Ready
import Http1Engine.Effect.Returns.Drive

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns Http1EnginePorts
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {did : Bool}
open Http1EngineLengthBody (bind_eq_ok)

theorem reader_selected (work : Working aR aM cB hH kK cC s)
    (idle : rules.Http1.own_work aR aM cB hH kK cC s = ok none) :
    rules.Http1.readable aR aM cB hH kK cC s = ok true ∧
      rules.Http1.advance aR aM cB hH kK cC s = rules.Http1.receive aR aM cB hH kK cC s := by
  have ready := work.ready
  have pass := (drive_iff aR aM cB hH kK cC s s false).mpr (.none rfl rfl idle)
  unfold rules.Http1.enabled at ready
  unfold rules.Http1.advance
  cases below : s.below with
  | Failed => exact (work.below below).elim
  | Open | Ended _ =>
    simp only [work.live, below, ↓reduceIte, bind_ok, uncurry_apply_pair, Bool.false_eq_true] at ready ⊢
    rw [← below] at ready ⊢
    rw [idle, bind_ok] at ready
    obtain ⟨read, check, eq⟩ := bind_eq_ok.mp ready
    have yes : read = true := Result.ok_injective eq
    rw [yes] at check
    exact ⟨check, by simp only [pass, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]⟩

theorem advance_iff_read (ops : Supplied aR aM cB hH kK cC)
    (path : Underway aR aM cB hH kK cC s did) (work : Working aR aM cB hH kK cC s) :
    Returns (rules.Http1.advance aR aM cB hH kK cC s) ↔
      (rules.Http1.own_work aR aM cB hH kK cC s = ok none → ReadTasks aR aM cB hH kK cC s) := by
  obtain ⟨action, select⟩ := wake_own_work aR aM cB hH kK cC s
  cases action with
  | none =>
    obtain ⟨ready, read⟩ := reader_selected aR aM cB hH kK cC work select
    rw [read, receive_iff_tasks aR aM cB hH kK cC ops path ready, select]
    exact ⟨fun task _ => task, fun task => task rfl⟩
  | some action =>
    obtain ⟨_, drive⟩ := drive_returns aR aM cB hH kK cC ops path.safe.left select
    exact ⟨fun _ none => (by cases Result.ok_injective (select.symm.trans none)),
      fun _ => ⟨_, (advance_iff ..).mpr (.drove work.live work.below drive rfl)⟩⟩

end Http1EngineReturns
