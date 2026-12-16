import StackProofs.Top.Glue.PollPublicUdpCheckedBindNative
import StorageLaws

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams_with_ports Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

private abbrev rowOps (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- A checked bind is allowed to change its ephemeral draw counter and the
contents of the selected row. All other layer state is read back verbatim. -/
structure UdpBindAtFrame (mem : memory.Memory UM U P Rows Addr)
    (before after : UdpState) (slot : Usize) : Prop where
  state : after = { before with rows := after.rows, ephemeral_binds := after.ephemeral_binds }
  rows : after.rows = before.rows ∨
    ∃ previous final back,
      (rowOps mem).row_mut before.rows slot = ok (some previous, back) ∧
      after.rows = back (some final)

private theorem udp_bind_row_frame {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsLawful (rowOps mem)) {before after : UdpState} {slot : Usize}
    {req : BindRequest} {answer : BindOutcome}
    (run : Udp.bind_row mem before slot req = ok (answer, after)) :
    UdpBindAtFrame mem before after slot := by
  unfold Udp.bind_row at run
  obtain ⟨row, back, _, writable⟩ := rows.1 before.rows slot
  rw [writable, Std.bind_ok] at run
  cases row with
  | none =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact ⟨rfl, Or.inl (rows.2.2.2 before.rows slot back writable)⟩
  | some row =>
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, bound⟩, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨final, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact ⟨rfl, Or.inr ⟨row, final, back, writable, rfl⟩⟩

theorem udp_bind_at_frame {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsLawful (rowOps mem)) {before after : UdpState} {slot : Usize}
    {req : BindRequest} {answer : BindOutcome}
    (run : Udp.bind_at mem before slot req = ok (answer, after)) :
    UdpBindAtFrame mem before after slot := by
  unfold Udp.bind_at at run
  obtain ⟨invalid, _, run⟩ := Library.bind_ok_inv run
  cases invalid with
  | some _ =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact ⟨rfl, Or.inl rfl⟩
  | none =>
      obtain ⟨read, _, run⟩ := Library.bind_ok_inv run
      cases read with
      | none =>
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact ⟨rfl, Or.inl rfl⟩
      | some row =>
          by_cases free : row.port = 0#u16
          · have isBound : (row.port != 0#u16) = false := by simp [free]
            simp only [isBound, Bool.false_eq_true, ↓reduceIte] at run
            by_cases ephemeral : req.port = 0#u16
            · simp only [ephemeral, ↓reduceIte] at run
              obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
              obtain ⟨counter, _, run⟩ := Library.bind_ok_inv run
              obtain ⟨selected, _, run⟩ := Library.bind_ok_inv run
              cases selected with
              | none =>
                  obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
                  exact ⟨rfl, Or.inl rfl⟩
              | some port =>
                  have frame := udp_bind_row_frame rows
                    (before := { before with ephemeral_binds := counter })
                    (req := { req with port }) run
                  exact ⟨frame.state, frame.rows⟩
            · simp only [ephemeral, ↓reduceIte] at run
              obtain ⟨clash, _, run⟩ := Library.bind_ok_inv run
              cases clash with
              | false => exact udp_bind_row_frame rows run
              | true =>
                  obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
                  exact ⟨rfl, Or.inl rfl⟩
          · have isBound : (row.port != 0#u16) = true := by simp [free]
            simp only [isBound, ↓reduceIte] at run
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
            exact ⟨rfl, Or.inl rfl⟩

#print axioms udp_bind_at_frame

end StackGlue.Poll
