import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Rto.Rfc.SndStateWnd
import TcpLayer.Effect.Seq.Constants

/-! # The closed window in the log and in the row

Past the SYN, outside TIME-WAIT, the log's adopted window is zero exactly when the row's SND.WND
is (`adoptedZero_iff_window`, from `snd_sync`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopStreamProbeRto

/-- With our SYN acknowledged, the log's adopted window is zero exactly when `window` is, the
effective width of the last window update being `window`. -/
theorem adoptedZero_iff_of_wnd {a : Agreed} {p : List Event} {window : U64}
    (acked : (sndState a p).synAcked = true)
    (width : ∀ wl1 wl2 wnd, (sndState a p).wnd = some (wl1, wl2, wnd) →
      (sndState a p).effWnd = window.val) :
    adoptedZero a p = true ↔ window = 0#u64 := by
  have updated := TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked a p acked
  cases hw : (sndState a p).wnd with
  | none => rw [hw] at updated; cases updated
  | some w =>
    have zero : adoptedZero a p = (window.val == 0) := by
      unfold adoptedZero effectiveWindow
      dsimp only
      rw [hw]
      simp only [Option.map_some, Option.any_some]
      rw [width w.1 w.2.1 w.2.2 hw]
    rw [zero]
    constructor
    · intro hz
      exact UScalar.eq_of_val_eq (by simpa using hz)
    · intro hz
      rw [hz]; rfl

/-- Past the SYN, outside TIME-WAIT, the log's adopted window is zero exactly when the row's
SND.WND is (`snd_sync`: the effective width is SND.WND). -/
theorem _root_.TcpLayerTopRowEmitRecords.adoptedZero_iff_window {Bf Rn : Type}
    {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait) (hiu : row.send.iss.val < row.send.una.val)
    (hum : row.send.una.val ≤ row.send.max.val) :
    adoptedZero inc.agreed inc.proto = true ↔ row.send.window = 0#u64 := by
  have hss := hm.snd_sync hft (Nat.lt_of_lt_of_le hiu hum)
  exact adoptedZero_iff_of_wnd (by rw [hss.2.2.2.1]; exact decide_eq_true hiu)
    fun wl1 wl2 wnd hw => (hss.2.2.2.2.2.1 hntw wl1 wl2 wnd hw).2.2

end TcpLayerTopStreamProbeRto
