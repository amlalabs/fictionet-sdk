import FictionetLayerTcp.Groups.Tcp_refit
import TcpLayer.Effect.Conn.SetMemory
import TcpLayer.Effect.Memory.LengthsFit
import TcpLayer.Effect.Tcp.Rests

/-! # `Tcp::refit`, the one place proofs read it

It settles the row of a place as `Tcp::settle` does, unless the row `Rests`, then gives the row other memory. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
  {at_ : Usize} {replacement : memory.RowMemory Bf Rn}

/-- The host `next` is `mid` with other memory in the row of the place `at_`, when there is one. -/
inductive Tcp.Placed (mem : memory.Memory M Bf Rn Rw Ow) (at_ : Usize) (replacement : memory.RowMemory Bf Rn)
    (receive send : Usize) (mid : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → Prop
  | fitted {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
      (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut mid.rows at_ = ok (some row, back)) :
      Placed mem at_ replacement receive send mid
        { mid with rows := back (some (withMemory row replacement receive send)) }
  /-- The table held no row at the place. -/
  | empty {back : Option (conn.Conn Bf Rn) → Rw}
      (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut mid.rows at_ = ok (none, back)) :
      Placed mem at_ replacement receive send mid { mid with rows := back none }

/-- What `Tcp::refit` answers, and the host it leaves, for buffers of the lengths `receive` and `send`. -/
inductive Tcp.Refit (mem : memory.Memory M Bf Rn Rw Ow) (s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (replacement : memory.RowMemory Bf Rn) (receive send : Usize) : Bool → fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → Prop
  /-- A buffer is too long. -/
  | long (fits : memory.lengths_fit receive send = ok false) : Refit mem s at_ replacement receive send false s
  /-- The row did not settle, and does not rest. -/
  | kept {next : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} (settle : Tcp.settle mem s at_ = ok (false, next))
      (busy : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) → ¬ Rests row) :
      Refit mem s at_ replacement receive send false next
  /-- The row settled and has the memory. -/
  | settled {mid next : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} (fits : memory.lengths_fit receive send = ok true)
      (settle : Tcp.settle mem s at_ = ok (true, mid)) (placed : Tcp.Placed mem at_ replacement receive send mid next) :
      Refit mem s at_ replacement receive send true next
  /-- The row rests and has the memory. -/
  | rested {row : conn.Conn Bf Rn} {next : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
      (fits : memory.lengths_fit receive send = ok true)
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row)) (rests : Rests row)
      (placed : Tcp.Placed mem at_ replacement receive send s next) : Refit mem s at_ replacement receive send true next

section

variable {receive send : Slice U8} (readReceive : mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref replacement.receive = ok receive)
  (readSend : mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref replacement.send = ok send)
include readReceive readSend

private theorem placed_of {mid next : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {did : Bool}
    (run : (do
      let (found, back) ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut mid.rows at_
      match found with
      | none => ok (true, { mid with rows := back none })
      | some row => do
        let row ← conn.Conn.set_memory mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row replacement
        ok (true, { mid with rows := back (some row) })) = ok (did, next)) :
    did = true ∧ Tcp.Placed mem at_ replacement (Slice.len receive) (Slice.len send) mid next := by
  obtain ⟨⟨found, back⟩, select, run⟩ := Library.bind_ok_inv run
  cases found with
  | none => cases Library.ok_inj run; exact ⟨rfl, .empty select⟩
  | some row =>
    simp only [uncurry_apply_pair, set_memory_eq readReceive readSend, bind_ok] at run
    cases Library.ok_inj run
    exact ⟨rfl, .fitted select⟩

theorem Tcp.refit_cases {did : Bool} {next : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
    (run : fictionet_layer_tcp.Tcp.refit mem s at_ replacement = ok (did, next)) :
    Tcp.Refit mem s at_ replacement (Slice.len receive) (Slice.len send) did next := by
  unfold fictionet_layer_tcp.Tcp.refit at run
  simp only [readReceive, readSend, bind_ok] at run
  obtain ⟨fits, checked, run⟩ := Library.bind_ok_inv run
  cases fits with
  | false => cases Library.ok_inj run; exact .long checked
  | true =>
    obtain ⟨waits, rests, run⟩ := Library.bind_ok_inv run
    cases waits with
    | true =>
      obtain ⟨found, slot, -⟩ := Library.bind_ok_inv rests
      rw [Tcp.rests_eq slot] at rests
      cases found with
      | none => cases Library.ok_inj rests
      | some row =>
        obtain ⟨rfl, placed⟩ := placed_of readReceive readSend run
        exact .rested checked slot (of_decide_eq_true (Library.ok_inj rests)) placed
    | false =>
      obtain ⟨⟨settled, mid⟩, settle, run⟩ := Library.bind_ok_inv run
      cases settled with
      | false =>
        cases Library.ok_inj run
        refine .kept settle fun row slot resting => ?_
        rw [Tcp.rests_eq slot] at rests
        exact of_decide_eq_false (Library.ok_inj rests) resting
      | true =>
        obtain ⟨rfl, placed⟩ := placed_of readReceive readSend run
        exact .settled checked settle placed

/-- `Tcp::refit` returns when the place can be read, the row settles or not, and the table can be written. -/
theorem Tcp.refit_returns {found : Option (conn.Conn Bf Rn)}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok found)
    (settles : ∃ out, Tcp.settle mem s at_ = ok out)
    (selects : ∀ rows, ∃ out, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut rows at_ = ok out) :
    ∃ out, fictionet_layer_tcp.Tcp.refit mem s at_ replacement = ok out := by
  obtain ⟨⟨settled, mid⟩, settle⟩ := settles
  obtain ⟨⟨here, back⟩, select⟩ := selects s.rows
  obtain ⟨⟨there, back'⟩, select'⟩ := selects mid.rows
  unfold fictionet_layer_tcp.Tcp.refit
  simp only [readReceive, readSend, bind_ok, lengths_fit_effect.mpr decide_eq_true_iff, Tcp.rests_eq slot, settle, select,
    select', set_memory_eq readReceive readSend, uncurry_apply_pair]
  repeat' split
  all_goals exact ⟨_, rfl⟩

end

end TcpEffect
