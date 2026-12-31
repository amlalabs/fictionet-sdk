import FictionetLayerTcp.Groups.Tcp_grow_sent
import Library

/-! # `Tcp::grow_sent` and `Tcp::move_sent`, the one place proofs read them

After a segment with text of the row `chosen` names: when the row's table is short of places, the
memory is asked for more runs, and the packets move to them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)

/-- `Tcp::move_sent` as the translation writes it. -/
theorem Tcp.move_sent_eq (at_ : Usize) :
    Tcp.move_sent mem s at_ = (do
      let found ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_
      match found with
      | none => ok s
      | some row =>
        let bytes ← ring.Ring.capacity mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst row.send_buffer
        let most ← flight.flight_runs_for bytes
        let size ← flight.Flight.more_runs mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row.flight most
        match size with
        | none => ok s
        | some runs =>
          let (answer, rows) ← mem.more_sent s.rows runs
          match answer with
          | none => ok { s with rows }
          | some larger =>
            let (slot, put) ←
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut rows at_
            match slot with
            | none => ok { s with rows := put none }
            | some row =>
              let flight ← flight.Flight.move_to mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst row.flight larger
              ok { s with rows := put (some { row with flight }) }) := rfl

/-- `Tcp::grow_sent` as the translation writes it. -/
theorem Tcp.grow_sent_eq (chosen : Prepared) :
    Tcp.grow_sent mem s chosen =
      if s.built.plan.text != 0#u64 then
        match chosen with
        | .Nothing | .Reset => ok s
        | .Row at_ => (do
          let found ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_
          match found with
          | none => ok s
          | some row =>
            let short ← flight.Flight.is_short row.flight
            if short then Tcp.move_sent mem s at_ else ok s)
      else ok s := by
  unfold Tcp.grow_sent
  cases chosen <;> rfl

/-- Without a row's segment, no table grows. -/
theorem Tcp.grow_sent_none {chosen : Prepared} (notRow : ∀ r, chosen ≠ .Row r) :
    Tcp.grow_sent mem s chosen = ok s := by
  rw [Tcp.grow_sent_eq]
  cases chosen with
  | Row r => exact absurd rfl (notRow r)
  | _ => exact ite_self _

private theorem Tcp.move_sent_rest {s t : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (run : Tcp.move_sent mem s at_ = ok t) : t = { s with rows := t.rows } := by
  rw [Tcp.move_sent_eq] at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | none => obtain rfl := Library.ok_inj run; rfl
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨size, _, run⟩ := Library.bind_ok_inv run
    cases size with
    | none => obtain rfl := Library.ok_inj run; rfl
    | some runs =>
      obtain ⟨⟨answer, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases answer with
      | none => obtain rfl := Library.ok_inj run; rfl
      | some larger =>
        obtain ⟨⟨slot, _⟩, _, run⟩ := Library.bind_ok_inv run
        cases slot with
        | none => obtain rfl := Library.ok_inj run; rfl
        | some row =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain rfl := Library.ok_inj run; rfl

/-- `Tcp::grow_sent` leaves the host as it is or asks for a larger table for the row `chosen` names. -/
theorem Tcp.grow_sent_cases {s t : Tcp M Bf Rn Rw Ow} {chosen : Prepared}
    (run : Tcp.grow_sent mem s chosen = ok t) : t = s ∨ ∃ at_, chosen = .Row at_ ∧ Tcp.move_sent mem s at_ = ok t := by
  rw [Tcp.grow_sent_eq] at run
  split at run
  · cases chosen with
    | Nothing | Reset => exact .inl (Library.ok_inj run).symm
    | Row at_ =>
      obtain ⟨_ | row, _, run⟩ := Library.bind_ok_inv run
      · exact .inl (Library.ok_inj run).symm
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · exact .inr ⟨at_, rfl, run⟩
        · exact .inl (Library.ok_inj run).symm
  · exact .inl (Library.ok_inj run).symm

/-- `Tcp::grow_sent` changes no field of the host but the rows. -/
theorem Tcp.grow_sent_rest {s t : Tcp M Bf Rn Rw Ow} {chosen : Prepared}
    (run : Tcp.grow_sent mem s chosen = ok t) : t = { s with rows := t.rows } := by
  rcases Tcp.grow_sent_cases mem run with rfl | ⟨_, _, run⟩
  · rfl
  · exact Tcp.move_sent_rest mem run

/-- Memory that never has more places leaves the host as it is. -/
theorem Tcp.grow_sent_fixed {s t : Tcp M Bf Rn Rw Ow} {chosen : Prepared}
    (fixed : ∀ rows runs, mem.more_sent rows runs = ok (none, rows))
    (run : Tcp.grow_sent mem s chosen = ok t) : t = s := by
  rcases Tcp.grow_sent_cases mem run with same | ⟨_, _, run⟩
  · exact same
  rw [Tcp.move_sent_eq] at run
  obtain ⟨_ | row, _, run⟩ := Library.bind_ok_inv run
  · exact (Library.ok_inj run).symm
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_ | runs, _, run⟩ := Library.bind_ok_inv run
  · exact (Library.ok_inj run).symm
  simp only [fixed, bind_ok, uncurry_apply_pair] at run
  exact (Library.ok_inj run).symm

end TcpEffect
