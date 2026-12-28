import FictionetLayerTcp.Groups.output_Conn_shut
import TcpLayer.Effect.Output.Probing
import TcpLayer.Effect.Output.RetransmitTimeout

/-! # `Conn::shut`, the one place proofs read it

Whether the peer has acknowledged our SYN and closed its window (`zeroWindow`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The effect lemma of `Conn::shut`. -/
theorem shut_eq (row : conn.Conn B E) :
    output.Conn.shut iR iM eR eM row = ok (TcpLayerRetransmitTimeout.zeroWindow row) := by
  unfold output.Conn.shut TcpLayerRetransmitTimeout.zeroWindow
  by_cases start : row.incarnation.send.una = row.incarnation.send.iss <;> simp [start]

theorem window_of_zeroWindow {row : conn.Conn B E} (shut : TcpLayerRetransmitTimeout.zeroWindow row = true) :
    row.incarnation.send.window = 0#u64 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp shut).2

theorem acked_of_zeroWindow {row : conn.Conn B E} (shut : TcpLayerRetransmitTimeout.zeroWindow row = true) :
    row.incarnation.send.una ≠ row.incarnation.send.iss :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp shut).1

/-- A row that probes has its window closed. -/
theorem zeroWindow_of_probing {row : conn.Conn B E} (probes : probing row = true) :
    TcpLayerRetransmitTimeout.zeroWindow row = true := by
  obtain ⟨closed, -, acked, -⟩ := probing_iff.mp probes
  have : row.incarnation.send.una ≠ row.incarnation.send.iss := fun same => by rw [same] at acked; omega
  simp [TcpLayerRetransmitTimeout.zeroWindow, closed, this]

end TcpEffect
