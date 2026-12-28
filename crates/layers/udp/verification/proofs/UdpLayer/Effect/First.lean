import FictionetLayerUdp
import Library

/-! # Effect of `Udp::first`

`first` reads the datagram the socket at `at` sends next: none when no socket
is there, otherwise the first of its send queue that does not wait. `first_effect` states a run as `FirstRun`. It is the only
proof that unfolds `Udp.first`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The runs of `first`. -/
inductive FirstRun (s : Udp X M P R AD) (at_ : Usize) : Option Meta → Prop
  /-- No socket is there. -/
  | noRow (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok none) :
      FirstRun s at_ none
  /-- The first datagram of the socket's send queue that does not wait. -/
  | socket {socket : Socket M P} {o : Option Meta}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some socket))
      (next : Queue.at mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst socket.tx socket.waiting = ok o) :
      FirstRun s at_ o

/-- `first`'s answers are its runs. -/
theorem first_effect (s : Udp X M P R AD) (at_ : Usize) (o : Option Meta) :
    Udp.first mem s at_ = ok o ↔ FirstRun mem s at_ o := by
  constructor
  · intro h
    unfold Udp.first at h
    obtain ⟨o1, row, h⟩ := Library.bind_ok_inv h
    rcases o1 with _ | socket
    · simp only [Result.ok.injEq] at h
      subst h
      exact .noRow row
    · exact .socket row h
  · intro run
    unfold Udp.first
    cases run with
    | noRow row => simp only [row, bind_ok]
    | socket row next => simp only [row, bind_ok, next]

end UdpLayerSim
