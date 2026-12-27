import FictionetLayerTcp.Groups.memory_Layout
import Library

/-! # `memory::row_fits`, the one place proofs read it

`row_fits` answers whether a row's two buffers have exactly the configured
lengths and its two run tables at least the configured places. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The four capacities `row_fits` reads, and its answer from them. -/
inductive RowFitsRun {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (lay : memory.Layout) : Bool → Prop
  | read {rx tx early sacked out}
      (recv_read : ring.Ring.capacity bR bM row.recv_buffer = ok rx)
      (send_read : ring.Ring.capacity bR bM row.send_buffer = ok tx)
      (early_read : assemble.Runs.capacity eR eM row.early = ok early)
      (sacked_read : assemble.Runs.capacity eR eM row.sacked = ok sacked)
      (result : out = true ↔ rx = lay.receive_bytes ∧ tx = lay.send_bytes ∧
        lay.early ≤ early ∧ lay.runs ≤ sacked) :
      RowFitsRun bR bM eR eM row lay out

theorem row_fits_effect {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (lay : memory.Layout) (out : Bool) :
    memory.row_fits bR bM eR eM row lay = ok out ↔ RowFitsRun bR bM eR eM row lay out := by
  unfold memory.row_fits
  constructor
  · intro run
    obtain ⟨rx, recvRead, run⟩ := Library.bind_ok_inv run
    obtain ⟨tx, sendRead, run⟩ := Library.bind_ok_inv run
    obtain ⟨early, earlyRead, run⟩ := Library.bind_ok_inv run
    obtain ⟨sacked, sackedRead, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact .read recvRead sendRead earlyRead sackedRead (by
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, and_assoc])
  · rintro ⟨recvRead, sendRead, earlyRead, sackedRead, result⟩
    rw [recvRead, bind_ok, sendRead, bind_ok, earlyRead, bind_ok, sackedRead, bind_ok]
    refine congrArg ok (Bool.eq_iff_iff.mpr (Iff.trans ?_ result.symm))
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, and_assoc]

end TcpEffect
