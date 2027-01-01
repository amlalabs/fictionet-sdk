import DhcpEngine.Top.Client.Built
import DhcpEngine.Top.Client.Statement
import DhcpEngine.Effect.Builder.BuildIn

/-! # Refusing every step fails even on the opening instant -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineCheck DhcpEngineRfc

namespace DhcpClientCheck

/-- Clones of `sliceClone` hold the same octets. -/
theorem clone_law : ∀ b b', core.clone.Clone.clone sliceClone b = ok b' →
    core.convert.AsRef.as_ref sliceAsRef b' = core.convert.AsRef.as_ref sliceAsRef b := by
  intro b b' h
  rw [← Library.ok_inj h]

/-- Only the answer to a step differs from the public calls. -/
def refuseStep {B M E O Q V W S : Type}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (EInst : Entropy E) (c : Client B M O Q V W S)
    (entropy : E) (a : clPort B) : Result (clObs B × Client B M O Q V W S) :=
  match a with
  | .Step _ => ok (.Refused, c)
  | _ => clPublic asRef cl inst EInst c entropy a

theorem refutes_refusal : ¬ (clRunsRfc @refuseStep @Client.wake) := by
  intro h
  obtain ⟨c, made, -⟩ := build_ok 2#u8 ⟨0#u64⟩
  obtain ⟨n, vals, fresh, -⟩ := DhcpEffect.build_in_ok (block_lawful _) (block_lawful _) made
  obtain ⟨-, stages, hst, -⟩ := h sliceAsRef sliceClone sampleMemory zeroEntropy
    (block_lawful _) (block_lawful _) (block_lawful _) (block_lawful _) (block_lawful _) clone_law
    _ _ _ c made () 1 (fun _ => c) (fun _ => .Step ⟨0#u64⟩) (fun _ => .Refused) rfl
    (fun _ _ => rfl) (fun _ _ _ _ => Nat.zero_le _) (fun _ _ _ _ received => by cases received)
  have cut := hst 0 (by decide)
  generalize stages 0 = ss at cut
  cases cut with
  | refused reason =>
    simp [Dhcp.ClientStepRefusal, Dhcp.ClientCountersExceeded, fresh.now, fresh.entropy_index,
      fresh.tries] at reason

end DhcpClientCheck
