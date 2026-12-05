import FictionetLayerUdp
import Library

/-! # Effect of `Udp::send_progress`

`send_progress` reads where the next fragment of the chosen socket's front
datagram starts: none when no socket is chosen, otherwise what its send
queue records. `send_progress_effect` states a run as `SendProgressRun`. It
is the only proof that unfolds `Udp.send_progress`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The runs of `send_progress`. -/
inductive SendProgressRun (s : Udp X M P R AD) : Option SendProgress → Prop
  /-- No socket is chosen. -/
  | noRow (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok none) :
      SendProgressRun s none
  /-- The chosen socket's send queue records it. -/
  | socket {socket : Socket M P}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen =
        ok (some socket)) :
      SendProgressRun s socket.tx.fragment

/-- `send_progress`'s answers are its runs. -/
theorem send_progress_effect (s : Udp X M P R AD) (o : Option SendProgress) :
    Udp.send_progress mem s = ok o ↔ SendProgressRun mem s o := by
  constructor
  · intro h
    unfold Udp.send_progress at h
    obtain ⟨o1, row, h⟩ := Library.bind_ok_inv h
    rcases o1 with _ | socket
    · simp only [Result.ok.injEq] at h
      subst h
      exact .noRow row
    · simp only [Result.ok.injEq] at h
      subst h
      exact .socket row
  · intro run
    unfold Udp.send_progress
    cases run with
    | noRow row => simp only [row, bind_ok]
    | socket row => simp only [row, bind_ok]

end UdpLayerSim
