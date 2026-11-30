import TcpLayerTopCloseArriveAckSyncSpec
import TcpLayerTopDataRunsMem
import TcpLayerTopCloseArriveTextSpecTextSteps

/-! # TcpLayerTopCloseArriveTextSpec: the FIN hold mask -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveUnaSpec TcpLayerTopCloseArriveAckSyncSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopDataRunsMem (inBoard)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTextSpec

section ConnText
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

export TcpLayerTier1 (hold_fin_cases)

/-- `hold_fin` keeps the cold summary sound and its deferred bit: a kept FIN
leaves at least one held run; dropping runs refreshes the summary. -/
theorem hold_fin_mask (c c' : conn.Conn B E) (at_ : U64)
    (run : arrive.Conn.hold_fin iR iM eR eM c at_ = ok c') :
    (ColdMaskSound c → ColdMaskSound c') ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  rcases hold_fin_cases iR iM eR eM c c' at_ run with rfl | ⟨tbl, n, rfl, positive, within⟩ |
    ⟨n, mask, refreshed, -, -⟩
  · exact ⟨id, rfl⟩
  · have cPositive : 0 < c.early.len.val := Nat.lt_of_lt_of_le positive within
    exact ⟨fun sound => by simpa [ColdMaskSound, coldTx, coldRx, positive, cPositive] using sound,
      rfl⟩
  · obtain ⟨cm, again, deferred, sound'⟩ := refresh_cold_mask_spec iR iM eR eM
      { c with incarnation.recv_cold.early_fin := seq.FAR, early.len := n }
    rw [again] at refreshed
    obtain rfl := TcpLayerArrive.ok_inj refreshed
    exact ⟨fun _ => sound', deferred⟩

end ConnText

end TcpLayerTopCloseArriveTextSpec
