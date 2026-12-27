import TcpLayer.Lemmas.Handshake.Arrive.Base.SynMtuFree
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Effect.Tcp.ArriveRowWithMtu

/-! # A row arrival that reads no device MTU

`arrive_row_with_mtu` reads the device MTU only when the row it works on
(`rowTick`: its clock stepped, its timers run when one is due) is in LISTEN.
So when that row is not LISTEN, the arrival answers alike at every MTU
(`arriveFree_of_rowTick`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerArriveSynMtu

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- **A row whose ticked form is not LISTEN arrives alike at every MTU.** -/
theorem arriveFree_of_rowTick {row row1 : conn.Conn Bf Rn} {now : U64}
    (tick : TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok row1)
    (nl : row1.incarnation.state ≠ .Listen) : ArriveFree mem row now := by
  intro key micros decoded sg bytes network sp dp ce twOffers mtu mtu'
  rw [TcpEffect.arrive_row_with_mtu_eq, TcpEffect.arrive_row_with_mtu_eq]
  have hi : (if now > row.now then ok now else ok row.now) =
      (ok (if now > row.now then now else row.now) : Result U64) := by
    by_cases h : now > row.now <;> simp only [h, ↓reduceIte]
  rw [hi, bind_ok, bind_ok, TcpLayerTier1.reached_eq_le_lt, bind_ok, bind_ok]
  unfold TcpLayerTopDataGeneralRowWith.rowTick at tick
  dsimp only at tick
  rw [tick, bind_ok, bind_ok]
  cases hs : row1.incarnation.state
  case Listen => exact absurd hs nl
  all_goals simp only []

end TcpLayerArriveSynMtu
