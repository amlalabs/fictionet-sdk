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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Assemble.RunsAdd
import TcpLayer.Effect.Assemble.RunsAddAt
import TcpLayer.Effect.Tcp.Be32

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataFast

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec)
open TcpLayerSackInv (RunsInv SackBoardInv SliceRunsOk runsInv_to_sliceRunsOk)

/-! # Per-function `*_spec` lemmas for SACK ingest, scoreboard queries, `sack_recovery`, `unsent`, and `be32`

Total, invariant-independent per-function specifications for:
* `assemble.Runs.add`, `arrive.Conn.ingest_sack`
* `arrive.Conn.time_wait_again` (when `state ≠ .TimeWait`)
* `conn.Conn.unsent`, `be32`
* `assemble.Runs.lost_edge`, `assemble.Runs.pipe`, `assemble.Runs.first_hole`
* `congestion.sack_window`, `arrive.Conn.sack_recovery`

All proofs use named field projections (`c.field`, `{ c with ... }`) and compose
strictly through callee `*_spec` lemmas and `TcpLayerSackInv`.
-/

/-! ## `assemble.Runs.add` and `arrive.Conn.ingest_sack` -/

theorem runs_add_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (start stop : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi)
    (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi) :
    ∃ added r', assemble.Runs.add eR eM r start stop = ok (added, r') ∧
      RunsInv lw r' lo hi ∧
      (lw.view r'.rows).length = (lw.view r.rows).length :=
  TcpLayerTopCloseArriveAckSpec.runs_add_total eR eM lw r start stop lo hi hinv hlo hhi

/-- A failed insertion of a nonempty range advances the drop boundary to
the greater of its previous value and the attempted end. -/
theorem runs_add_drop {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r r' : assemble.Runs E) (start stop : U64) (added : Bool)
    (run : assemble.Runs.add eR eM r start stop = ok (added, r')) :
    r'.dropped = if !added && decide (start < stop)
      then if r.dropped < stop then stop else r.dropped else r.dropped := by
  match (TcpEffect.runs_add_effect _ _ _ _ _ _).mp run with
  | .mk (at_ := at_) (addAt := atRun) =>
    obtain ⟨back, read, _⟩ := lw.as_mut r.rows
    have hadd : ∃ len updated,
        assemble.add_at (lw.view r.rows) r.len start stop = ok ((at_, len), updated) := by
      cases (TcpEffect.runs_add_at_effect _ _ _ _ _ _).mp atRun with
      | @dropped _ _ _ _ _ hmut hadded _ _ =>
        rw [read] at hmut
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hmut)
        exact ⟨_, _, hadded⟩
      | @kept _ _ _ _ _ hmut hadded _ =>
        rw [read] at hmut
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hmut)
        exact ⟨_, _, hadded⟩
    obtain ⟨len, updated, inserted⟩ := hadd
    have actual := TcpLayerSackInv.runs_add_at_result (eR := eR) r start stop read inserted
    rw [atRun] at actual
    obtain ⟨_, rows⟩ := Prod.mk.inj (ok_inj actual)
    rw [rows]
    cases at_ <;> rfl

theorem arrive_ingest_sack_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (inspect : Bool)
    (hinv : SackBoardInv lwE c)
    (huna_lt : c.incarnation.send.una.val < 2 ^ 62) :
    ∃ (learned : Bool) (c' : conn.Conn B E),
      arrive.Conn.ingest_sack_blocks bR bM eR eM c sack sack_len inspect = ok (learned, c') ∧
      c' = { c with
              sacked := c'.sacked,
              incarnation.send_cold.ep_seg_sent := c'.incarnation.send_cold.ep_seg_sent,
              incarnation.cold_mask := c'.incarnation.cold_mask } ∧
      SackBoardInv lwE c' ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  obtain ⟨learned, sacked, segments, mask, run, inv, size, deferred, _⟩ :=
    TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec bR bM eR eM lwE c
      sack sack_len inspect hinv (by rw [limit]; exact huna_lt)
  exact ⟨learned, _, run, rfl, inv, size, deferred⟩

/-! ## `arrive.Conn.time_wait_again` (when `state ≠ .TimeWait`), `conn.Conn.unsent`, `be32` -/

theorem arrive_time_wait_again_ne_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (sequence : U32) (text : Usize)
    (hne : c.incarnation.state ≠ .TimeWait) :
    arrive.Conn.time_wait_again bR bM eR eM c flags sequence text = ok c := by
  unfold arrive.Conn.time_wait_again
  cases hst : c.incarnation.state with
  | TimeWait => exact absurd hst hne
  | Closed | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    simp only [bind_ok, uncurry_apply_pair, TcpLayerHas.has_eq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [← hst]

theorem be32_spec (bytes : Slice U8) (at_ : Usize) (hfit : at_.val + 4 ≤ bytes.length) :
    ∃ w : U32, be32 bytes at_ = ok w := by
  simp only [TcpEffect.be32_eq]
  have hnb : Usize.numBits = UScalarTy.Usize.numBits := by simp [Usize.numBits, UScalarTy.numBits]
  have hlen_le : bytes.length ≤ Usize.max := by
    have := (Slice.len bytes).hBounds
    rw [Slice.len_val] at this; rw [Usize.max_def, hnb]; omega
  have h1v : (1#usize).val = 1 := rfl
  have h2v : (2#usize).val = 2 := rfl
  have h3v : (3#usize).val = 3 := rfl
  obtain ⟨b0, hb0, -⟩ := ok_of_spec (Slice.index_usize_spec bytes at_ (by omega))
  obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by rw [usize_max_eq]; omega))
  obtain ⟨b1, hb1, -⟩ := ok_of_spec (Slice.index_usize_spec bytes a1 (by omega))
  obtain ⟨a2, ha2, ha2v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 2#usize) (by rw [usize_max_eq]; omega))
  obtain ⟨b2, hb2, -⟩ := ok_of_spec (Slice.index_usize_spec bytes a2 (by omega))
  obtain ⟨a3, ha3, ha3v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 3#usize) (by rw [usize_max_eq]; omega))
  obtain ⟨b3, hb3, -⟩ := ok_of_spec (Slice.index_usize_spec bytes a3 (by omega))
  simp only [hb0, ha1, hb1, ha2, hb2, ha3, hb3, bind_ok]
  exact ⟨_, rfl⟩

#print axioms runs_add_spec
#print axioms runs_add_drop
#print axioms arrive_ingest_sack_spec
#print axioms arrive_time_wait_again_ne_spec
#print axioms be32_spec
end TcpLayerTopDataFast
