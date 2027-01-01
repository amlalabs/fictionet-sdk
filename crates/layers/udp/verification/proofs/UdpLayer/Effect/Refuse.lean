import FictionetLayerUdp
import Library

/-! # What `Udp::refuse` does

It drops the datagram a socket sends next, the one behind those that wait. Every other proof reads
`refuse` through `refuse_effect`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type _} (mem : memory.Memory X M P R AD)

/-- What `refuse` leaves of `s`: a row with no socket stays, a socket loses the datagram it sends next. -/
inductive Refuses (s : Udp X M P R AD) (at_ : Usize) : Udp X M P R AD → Prop
  | absent {back : Option (Socket M P) → R}
      (write : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (none, back)) :
      Refuses s at_ { s with rows := back none }
  | dropped {sock : Socket M P} {back : Option (Socket M P) → R} {tx : Queue M P}
      (write : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (some sock, back))
      (drop : Queue.remove mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx sock.waiting = ok tx) :
      Refuses s at_ { s with rows := back (some { sock with tx }) }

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
      obtain ⟨sock', sent, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      obtain ⟨tx, drop, sent⟩ := Library.bind_ok_inv sent
      simp only [lt_self_iff_false, ↓reduceIte, Result.ok.injEq] at sent
      subst sent
      exact .dropped write drop
  · intro effect
    cases effect with
    | absent write => simp [Udp.refuse, write]
    | dropped write drop => simp [Udp.refuse, Socket.drop_send, write, drop]

end UdpLayerSim
