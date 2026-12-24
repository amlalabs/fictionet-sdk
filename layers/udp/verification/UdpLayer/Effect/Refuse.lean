import FictionetLayerUdp
import Library

/-! # What `Udp::refuse` does

It drops the first datagram a socket has queued and clears the wait for its IPv6 source. Every other
proof reads `refuse` through `refuse_effect`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- What `refuse` leaves of `s`: a row with no socket stays, a socket loses its first datagram. -/
inductive Refuses (s : Udp X M P R AD) (at_ : Usize) : Udp X M P R AD → Prop
  | absent {back : Option (Socket M P) → R}
      (write : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (none, back)) :
      Refuses s at_ { s with rows := back none }
  | popped {sock : Socket M P} {back : Option (Socket M P) → R} {tx : Queue M P}
      (write : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (some sock, back))
      (pop : Queue.pop mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok tx) :
      Refuses s at_ { s with rows := back (some { sock with wait_v6 := .None, tx }) }

theorem refuse_effect (s : Udp X M P R AD) (at_ : Usize) (s2 : Udp X M P R AD) :
    Udp.refuse mem s at_ = ok s2 ↔ Refuses mem s at_ s2 := by
  constructor
  · intro run
    unfold Udp.refuse at run
    obtain ⟨⟨o, back⟩, write, run⟩ := Library.bind_ok_inv run
    cases o with
    | none =>
      obtain rfl := Library.ok_inj run
      exact .absent write
    | some sock =>
      obtain ⟨tx, pop, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      exact .popped write pop
  · intro effect
    cases effect with
    | absent write => simp [Udp.refuse, write]
    | popped write pop => simp [Udp.refuse, write, pop]

end UdpLayerSim
