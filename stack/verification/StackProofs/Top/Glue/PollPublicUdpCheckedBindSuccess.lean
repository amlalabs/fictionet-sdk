import StackProofs.Top.Glue.PollPublicUdpCheckedBindNative

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams_with_ports

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The actual selected write made by a successful checked bind. -/
inductive UdpBindAtWrite (mem : memory.Memory UM U P Rows Addr) (before after : UdpState)
    (slot : Usize) (req : BindRequest) (bound : ReceivePort) : Prop where
  | fixed (port : req.port ≠ 0#u16)
      (apart : Udp.port_overlaps mem before req = ok false)
      (write : Udp.bind_row mem before slot req = ok (.Bound bound, after)) :
      UdpBindAtWrite mem before after slot req bound
  | ephemeral (port : req.port = 0#u16) (draw : U32) (counter : U64) (selected : U16)
      (drawn : ephemeral_draw before.ephemeral_key before.ephemeral_binds = ok draw)
      (advanced : (lift (core.num.U64.wrapping_add before.ephemeral_binds 1#u64) : Result U64) = ok counter)
      (selection : Udp.select_ephemeral mem { before with ephemeral_binds := counter }
        req.address req.remote draw = ok (some selected))
      (write : Udp.bind_row mem { before with ephemeral_binds := counter } slot
        { req with port := selected } = ok (.Bound bound, after)) :
      UdpBindAtWrite mem before after slot req bound

theorem udp_bind_at_success_of_run {mem : memory.Memory UM U P Rows Addr}
    {before after : UdpState} {slot : Usize} {req : BindRequest} {bound : ReceivePort}
    (run : Udp.bind_at mem before slot req = ok (.Bound bound, after)) :
    Udp.bind_invalid mem before req = ok none ∧
      (∃ row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before.rows slot =
        ok (some row) ∧ row.port = 0#u16) ∧ UdpBindAtWrite mem before after slot req bound := by
  unfold Udp.bind_at at run
  obtain ⟨invalid, valid, run⟩ := Library.bind_ok_inv run
  cases invalid with
  | some _ => cases (Library.ok_pair_inj run).1
  | none =>
      obtain ⟨current, read, run⟩ := Library.bind_ok_inv run
      cases current with
      | none => cases (Library.ok_pair_inj run).1
      | some row =>
          by_cases free : row.port = 0#u16
          · have isBound : (row.port != 0#u16) = false := by simp [free]
            simp only [isBound, Bool.false_eq_true, ↓reduceIte] at run
            refine ⟨valid, ⟨row, read, free⟩, ?_⟩
            by_cases useEphemeral : req.port = 0#u16
            · simp only [useEphemeral, ↓reduceIte] at run
              obtain ⟨draw, drawn, run⟩ := Library.bind_ok_inv run
              obtain ⟨counter, advanced, run⟩ := Library.bind_ok_inv run
              obtain ⟨selected, selection, run⟩ := Library.bind_ok_inv run
              cases selected with
              | none => cases (Library.ok_pair_inj run).1
              | some chosen => exact .ephemeral useEphemeral draw counter chosen drawn advanced selection run
            · simp only [useEphemeral, ↓reduceIte] at run
              obtain ⟨clash, checked, run⟩ := Library.bind_ok_inv run
              cases clash with
              | false => exact .fixed useEphemeral checked run
              | true => cases (Library.ok_pair_inj run).1
          · have isBound : (row.port != 0#u16) = true := by simp [free]
            simp only [isBound, ↓reduceIte] at run
            cases (Library.ok_pair_inj run).1

#print axioms udp_bind_at_success_of_run

end StackGlue.Poll
