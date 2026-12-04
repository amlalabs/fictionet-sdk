import TcpProtoSpec.SendStream
import TcpProtoSpec.ZeroWindow
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpProtoSpec.SackRecovery (Board Apart)

set_option autoImplicit false

namespace TcpLayerTopRowSackMerge

/-- **The native edge against the SACK history.** A native loss edge above
`U` on a scoreboard in order within `[U, M]`, read with the SMSS of the
log's congestion record, against a SACK history with the three properties of
`lost_of_history`: SACK is agreed on the log and `IsLost (U)` holds there. -/
theorem sack_lost_of_edge {Message : Type} {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) {mss edge : U64}
    (hedge : assemble.Runs.lost_edge eR eM r mss = ok edge)
    (a : Agreed) (tr : List (Entry Message)) {U M : Nat} {pc : CongestionVars}
    (hlt : U < edge.val)
    (hinv : TcpLayerSackInv.RunsInv lw r U M)
    (hol : outstanding (sndState a (proj tr)) (UInt32.ofNat U) = true)
    (hnxt : (sndState a (proj tr)).nxt = UInt32.ofNat M)
    (hcong : congestionNow tr = some pc) (hsmss : pc.smss = mss.val)
    (hUM : U ≤ M) (hspan : M - U < 2147483648)
    (hright : ∀ blk ∈ sackedBlocksSinceRto a tr,
      0 < seqOff U blk.right ∧ seqOff U blk.right ≤ M - U)
    (habove : ∀ q ∈ TcpLayerSackInv.boardOf (lw.view r.rows) r.len, U < q.1 →
      ∀ p, q.1 ≤ p → p < q.2 →
      ∃ blk ∈ sackedBlocksSinceRto a tr, q.1 ≤ U + seqOff U blk.left ∧
        U + seqOff U blk.left ≤ p ∧ p < U + seqOff U blk.right)
    (hhist : ∀ blk ∈ sackedBlocksSinceRto a tr, 0 < seqOff U blk.left →
      seqOff U blk.left < seqOff U blk.right →
      (∀ p, U + seqOff U blk.left ≤ p → p < U + seqOff U blk.right →
        ∃ q ∈ TcpLayerSackInv.boardOf (lw.view r.rows) r.len, q.1 ≤ p ∧ p < q.2) ∨
        U + seqOff U blk.right ≤ r.dropped.val) :
    sackAgreed (proj tr) = true ∧ sackIsLost a tr (UInt32.ofNat U) = true := by
  rw [TcpLayerScoreboard.runs_lost_edge_eq eR eM lw r mss] at hedge
  obtain ⟨k, hk, he, hev⟩ :=
    TcpLayerScoreboard.lost_edge_suffix (lw.view r.rows) r.len mss r.dropped edge hedge
      (by omega)
  have hap := hinv.apart
  have hUk : U < ((TcpLayerSackInv.boardOf (lw.view r.rows) r.len)[k]'hk).1 := by
    have : ((TcpLayerSackInv.boardOf (lw.view r.rows) r.len)[k]'hk).1 = edge.val := he.symm
    omega
  have hwk := ((TcpLayerScoreboard.apart_iff _).1 hap).1 _ (List.getElem_mem hk)
  obtain ⟨blk, hblk, -⟩ := habove _ (List.getElem_mem hk) hUk _ (Nat.le_refl _) hwk
  refine ⟨sackAgreed_of_mem_history a tr blk hblk, ?_⟩
  exact sackIsLost_of_history a tr hol hnxt hcong hUM hspan hap hright habove hhist
    hk hUk (by rw [hsmss]; exact hev)

end TcpLayerTopRowSackMerge

#print axioms TcpLayerTopRowSackMerge.sack_lost_of_edge
