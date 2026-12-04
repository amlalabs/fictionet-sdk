import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Runs.RunsInvDropLen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Inv.RunsAddAtInv

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRuns

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerSackInv (RunsInv SliceRunsOk runsInv_to_sliceRunsOk sliceRunsOk_to_runsInv)

/-! ## `assemble.prune_below` & `assemble.Runs.prune_below` totality + `RunsInv` -/

theorem assemble_prune_below_total (rows : Slice assemble.Run) (len : Usize) (ack : U64)
    (hlen : len.val ≤ rows.length) :
    ∃ left cut rows', assemble.prune_below rows len ack = ok ((left, cut), rows') ∧
      left.val ≤ len.val ∧ rows'.length = rows.length := by
  unfold assemble.prune_below
  have storageBound : rows.length ≤ Usize.max := Slice.length_ineq rows
  have h1v : (1#usize).val = 1 := rfl
  have hloop : ∀ (fuel : Nat) (d : Usize) (c : U64),
      d.val ≤ len.val → len.val - d.val ≤ fuel →
      ∃ d' c', assemble.prune_below_loop rows len ack d c = ok (d', c') ∧ d'.val ≤ len.val := by
    intro fuel
    induction fuel with
    | zero =>
      intro d c hd hfuel
      unfold assemble.prune_below_loop
      have hge : ¬ (d < len) := fun hlt => by have : d.val < len.val := hlt; omega
      simp only [hge, ↓reduceIte]
      exact ⟨d, c, rfl, hd⟩
    | succ fuel ih =>
      intro d c hd hfuel
      unfold assemble.prune_below_loop
      by_cases hlt : d < len
      · have hltv : d.val < len.val := hlt
        simp only [hlt, ↓reduceIte]
        obtain ⟨r, hr, -⟩ := ok_of_spec (Slice.index_usize_spec rows d (by omega))
        rw [hr, bind_ok]
        by_cases hle : r.start <= ack
        · obtain ⟨d1, hd1, hd1v⟩ := ok_of_spec
            (UScalar.add_spec (x := d) (y := 1#usize) (by rw [usize_max_eq]; omega))
          by_cases hgt : r.«end» > ack
          · simp only [hle, hgt, ↓reduceIte, bind_ok, hd1]
            exact ih d1 r.«end» (by omega) (by omega)
          · simp only [hle, hgt, ↓reduceIte, bind_ok, hd1]
            exact ih d1 c (by omega) (by omega)
        · simp only [hle, ↓reduceIte]
          exact ⟨d, c, rfl, hd⟩
      · simp only [hlt, ↓reduceIte]
        exact ⟨d, c, rfl, hd⟩
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨drop, cut, hdrop, hdrop_le⟩ := hloop len.val 0#usize 0#u64 (by omega) (by omega)
  obtain ⟨left, rows1, hrem, hleftv, hlen1⟩ :=
    assemble_remove_total rows len 0#usize drop hlen (by omega)
  refine ⟨left, cut, rows1, ?_, by omega, hlen1⟩
  simp only [hdrop, bind_ok, hrem, uncurry_apply_pair]

theorem runs_prune_below_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (ack : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi) :
    ∃ r', assemble.Runs.prune_below eR eM r ack = ok r' ∧
      RunsInv lw r' (max lo ack.val) hi ∧
      (lw.view r'.rows).length = (lw.view r.rows).length := by
  obtain ⟨back, hmut, hback⟩ := lw.as_mut r.rows
  obtain ⟨left, cut, rows1, hpb, -, hlen1⟩ :=
    assemble_prune_below_total (lw.view r.rows) r.len ack hinv.len_le
  have hok : ∃ r', assemble.Runs.prune_below eR eM r ack = ok r' := by
    unfold assemble.Runs.prune_below
    simp only [hmut, hpb, bind_ok, uncurry_apply_pair]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨r', hok⟩ := hok
  obtain ⟨hinv', hcap'⟩ := TcpLayerSackInv.runs_prune_below_inv lw r r' ack lo hi hinv hok
  exact ⟨r', hok, hinv', hcap'⟩

theorem assemble_add_at_total (rows : Slice assemble.Run) (len : Usize) (start stop : U64)
    (hlen : len.val ≤ rows.length) (hcap : rows.length < Usize.max) :
    ∃ at_ left rows', assemble.add_at rows len start stop = ok ((at_, left), rows') ∧
      rows'.length = rows.length := by
  have _ := hcap
  obtain ⟨at_, left, rows', h, hlen', -, -⟩ := assemble_add_at_total_idx rows len start stop hlen
  exact ⟨at_, left, rows', h, hlen'⟩

theorem runs_add_at_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (start stop : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi)
    (hcap : (lw.view r.rows).length < Usize.max)
    (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi) :
    ∃ at_ r', assemble.Runs.add_at eR eM r start stop = ok (at_, r') ∧
      RunsInv lw r' lo hi ∧
      (lw.view r'.rows).length = (lw.view r.rows).length := by
  have _ := hcap
  obtain ⟨at_, r', h, hi', hc', -, -⟩ := runs_add_at_idx_spec lw r start stop lo hi hinv hlo hhi
  exact ⟨at_, r', h, hi', hc'⟩

#print axioms assemble_prune_below_total
#print axioms runs_prune_below_spec
#print axioms assemble_add_at_total
#print axioms runs_add_at_spec

end TcpLayerTopDataRuns
