import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRunsMem

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec)
open TcpLayerSackInv (boardOf RunsInv SliceRunsOk runsInv_to_sliceRunsOk sliceRunsOk_to_runsInv)

theorem boardSeqs_nil : boardSeqs [] = [] := rfl

theorem sliceRunsOk_end_mono {l : List assemble.Run} {n lo hi : Nat}
    (hok : SliceRunsOk l n lo hi) {i j : Nat} (hij : i ≤ j) (hj : j < n) :
    (l[i]'(Nat.lt_of_lt_of_le (by omega) hok.le_len)).«end».val ≤
      (l[j]'(Nat.lt_of_lt_of_le hj hok.le_len)).«end».val := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Nat.le_refl _
  · have h1 := TcpLayerSackInv.sliceRunsOk_lt_of_lt hok hlt hj
    have h2 := (hok.bounds j hj).2.1
    omega

/-- After the native FIN store changes a row: either the FIN is kept at `at_`
and the run it cut is the last active entry of the resulting board, ending
at `at_`; or no FIN is kept (`FAR`) and held runs were dropped from the end
of the table. -/
theorem hold_fin_changes_backed_board {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) {c final : conn.Conn B E} {at_ : U64}
    (fits : c.early.len.val ≤ (lwE.view c.early.rows).length)
    (run : arrive.Conn.hold_fin bR bM eR eM c at_ = ok final) (changed : final ≠ c) :
    (final.recv_cold.early_fin = at_ ∧
      ∃ i : Nat, ∃ valid : i < (boardOf (lwE.view final.early.rows) final.early.len).length,
        i + 1 = (boardOf (lwE.view final.early.rows) final.early.len).length ∧
        ((boardOf (lwE.view final.early.rows) final.early.len)[i]'valid).2 = at_.val) ∨
    (final.recv_cold.early_fin = seq.FAR ∧ final.early.rows = c.early.rows ∧
      final.early.len.val < c.early.len.val) := by
  obtain ⟨final', run', cases⟩ := TcpLayerTier1.hold_fin_exact bR bM lwE c at_ fits
  rw [run] at run'
  obtain rfl := ok_inj run'
  rcases cases with ⟨same, -⟩ |
    ⟨-, -, -, index, held, hidx, -, -, -, ⟨-, tbl, n, hn, hview, rfl⟩ | ⟨-, _, -, rfl⟩⟩
  · exact (changed same).elim
  · left
    have hlen : index.val < (lwE.view c.early.rows).length := by omega
    have short : n.val ≤ (lwE.view tbl).length := by
      have fits' : c.early.len.val ≤ (lwE.view c.early.rows).val.length := fits
      show n.val ≤ (lwE.view tbl).val.length
      rw [hview, List.length_set]
      omega
    have length : (boardOf (lwE.view tbl) n).length = n.val := by
      simp [boardOf, Nat.min_eq_left short]
    have valid : index.val < (boardOf (lwE.view tbl) n).length := by rw [length]; omega
    have entry : (lwE.view tbl).val[index.val]? = some { held with «end» := at_ } := by
      rw [hview]
      exact List.getElem?_set_self hlen
    obtain ⟨_, entry'⟩ := List.getElem?_eq_some_iff.mp entry
    refine ⟨rfl, index.val, valid, by rw [length, hn], ?_⟩
    change ((boardOf (lwE.view tbl) n)[index.val]'valid).2 = at_.val
    simp only [boardOf, List.getElem_map, List.getElem_take]
    rw [entry']
  · exact Or.inr ⟨rfl, rfl, hidx⟩

#print axioms hold_fin_changes_backed_board

end TcpLayerTopDataRunsMem
