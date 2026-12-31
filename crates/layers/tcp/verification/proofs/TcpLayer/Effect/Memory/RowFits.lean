import FictionetLayerTcp.Groups.memory_row_fits
import TcpLayer.Effect.Memory.LengthsFit

/-! # `memory::row_fits`, the one place proofs read it

`row_fits` answers whether neither of a row's two buffers is longer than `MAX_HALF`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The two capacities `row_fits` reads, and its answer from them. -/
inductive RowFitsRun {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (row : conn.Conn B E) : Bool → Prop
  | read {rx tx out}
      (recv_read : ring.Ring.capacity bR bM row.recv_buffer = ok rx)
      (send_read : ring.Ring.capacity bR bM row.send_buffer = ok tx)
      (result : out = true ↔ rx ≤ maxHalf ∧ tx ≤ maxHalf) :
      RowFitsRun bR bM row out

theorem row_fits_effect {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (out : Bool) :
    memory.row_fits bR bM eR eM row = ok out ↔ RowFitsRun bR bM row out := by
  unfold memory.row_fits
  constructor
  · intro run
    obtain ⟨rx, recvRead, run⟩ := Library.bind_ok_inv run
    obtain ⟨tx, sendRead, run⟩ := Library.bind_ok_inv run
    exact .read recvRead sendRead (lengths_fit_effect.mp run)
  · rintro ⟨recvRead, sendRead, result⟩
    rw [recvRead, bind_ok, sendRead, bind_ok]
    exact lengths_fit_effect.mpr result

end TcpEffect
