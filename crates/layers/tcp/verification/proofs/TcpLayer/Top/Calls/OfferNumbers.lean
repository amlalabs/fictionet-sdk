import TcpLayer.Effect.RowKept.Conn.RefreshColdMask
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Walk
import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Top.Join.ResolutionHost.Calls

/-! # The setting that offers ECN chooses no initial number -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpRowKept
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow} {now : U64}

/-- The setting that offers ECN leaves the numbers. -/
theorem offer_numbers (laws : TcpStorageLaws mem) {slot : TcpName} {answer}
    (run : Tcp.host_call mem s now (.Set slot (.Ecn true)) = ok (answer, s')) :
    RowsRel mem (fun _ old row => NumberKept default row old) s s' := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, clocked⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  refine (RowsRel.of_rows (R := fun _ old row => row = old) (fun _ _ => rfl) (step_clock_rows clock).1).comp
    (S := fun _ old row => NumberKept default row old) ?_ fun _ _ _ _ same kept => same ▸ kept
  refine .of_host_set laws (fun _ _ => .same rfl) (fun {old _ _} _ _ applied => ?_) run
  rw [TcpLayerTopHandshakeRowSpecs.apply_setting_ecn_readback] at applied
  rcases TcpLayerWalk.ite_cases applied with ⟨-, refresh⟩ | ⟨-, same⟩
  · have number : NumberKept default _ _ :=
      («fictionet_layer_tcp.conn.Conn.refresh_cold_mask» (seat := default) refresh).number.trans (c := old) (.same rfl)
    exact ⟨number, number.written⟩
  · obtain rfl := Library.ok_inj same
    exact ⟨.same rfl, .same rfl⟩

end TcpTop
