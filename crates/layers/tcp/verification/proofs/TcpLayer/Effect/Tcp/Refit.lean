import FictionetLayerTcp.Groups.Tcp_refit
import TcpLayer.Effect.Conn.SetMemory
import TcpLayer.Effect.Memory.LengthsFit

/-! # `Tcp::refit`, the one place proofs read it

It settles the row of a place as `Tcp::settle` does, then gives the row other memory. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
  {at_ : Usize} {replacement : memory.RowMemory Bf Rn}

/-- What `Tcp::refit` answers, and the host it leaves. -/
inductive Tcp.Refit (mem : memory.Memory M Bf Rn Rw Ow) (s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (replacement : memory.RowMemory Bf Rn) : Bool → fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → Prop
  /-- A buffer is too long. -/
  | long {receive send : Slice U8}
      (readReceive : mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref replacement.receive = ok receive)
      (readSend : mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref replacement.send = ok send)
      (fits : memory.lengths_fit (Slice.len receive) (Slice.len send) = ok false) :
      Refit mem s at_ replacement false s
  /-- The row did not settle. -/
  | kept {next : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} (settle : Tcp.settle mem s at_ = ok (false, next)) :
      Refit mem s at_ replacement false next
  /-- The row settled and has the memory. -/
  | fitted {mid : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}
      {back : Option (conn.Conn Bf Rn) → Rw} {receive send : Slice U8}
      (settle : Tcp.settle mem s at_ = ok (true, mid))
      (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut mid.rows at_ = ok (some row, back))
      (readReceive : mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref replacement.receive = ok receive)
      (readSend : mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref replacement.send = ok send)
      (fits : memory.lengths_fit (Slice.len receive) (Slice.len send) = ok true) :
      Refit mem s at_ replacement true { mid with rows := back (some (withMemory row replacement)) }
  /-- The table held no row at the place after the settlement. -/
  | empty {mid : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {back : Option (conn.Conn Bf Rn) → Rw}
      {receive send : Slice U8}
      (settle : Tcp.settle mem s at_ = ok (true, mid))
      (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut mid.rows at_ = ok (none, back))
      (readReceive : mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref replacement.receive = ok receive)
      (readSend : mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref replacement.send = ok send)
      (fits : memory.lengths_fit (Slice.len receive) (Slice.len send) = ok true) :
      Refit mem s at_ replacement true { mid with rows := back none }

theorem Tcp.refit_cases {did : Bool} {next : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
    (run : fictionet_layer_tcp.Tcp.refit mem s at_ replacement = ok (did, next)) :
    Tcp.Refit mem s at_ replacement did next := by
  unfold fictionet_layer_tcp.Tcp.refit at run
  obtain ⟨receive, readReceive, run⟩ := Library.bind_ok_inv run
  obtain ⟨send, readSend, run⟩ := Library.bind_ok_inv run
  obtain ⟨fits, checked, run⟩ := Library.bind_ok_inv run
  cases fits with
  | false => cases Library.ok_inj run; exact .long readReceive readSend checked
  | true =>
    obtain ⟨⟨settled, mid⟩, settle, run⟩ := Library.bind_ok_inv run
    cases settled with
    | false => cases Library.ok_inj run; exact .kept settle
    | true =>
      obtain ⟨⟨found, back⟩, select, run⟩ := Library.bind_ok_inv run
      cases found with
      | none => cases Library.ok_inj run; exact .empty settle select readReceive readSend checked
      | some row =>
        obtain ⟨_, set, run⟩ := Library.bind_ok_inv run
        rw [set_memory_eq] at set
        cases Library.ok_inj set
        cases Library.ok_inj run
        exact .fitted settle select readReceive readSend checked

/-- `Tcp::refit` returns when the buffers can be read, the row settles or not, and the table can be written. -/
theorem Tcp.refit_returns {receive send : Slice U8}
    (readReceive : mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref replacement.receive = ok receive)
    (readSend : mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref replacement.send = ok send)
    (settles : ∃ out, Tcp.settle mem s at_ = ok out)
    (selects : ∀ rows, ∃ out, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut rows at_ = ok out) :
    ∃ out, fictionet_layer_tcp.Tcp.refit mem s at_ replacement = ok out := by
  obtain ⟨⟨settled, mid⟩, settle⟩ := settles
  obtain ⟨⟨found, back⟩, select⟩ := selects mid.rows
  unfold fictionet_layer_tcp.Tcp.refit
  simp only [readReceive, readSend, bind_ok, lengths_fit_effect.mpr decide_eq_true_iff, settle, select, set_memory_eq,
    uncurry_apply_pair]
  repeat' split
  all_goals exact ⟨_, rfl⟩

end TcpEffect
