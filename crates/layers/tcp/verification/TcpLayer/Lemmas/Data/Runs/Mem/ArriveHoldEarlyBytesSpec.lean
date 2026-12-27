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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveNoteUrgentExactSpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Data.Runs.Mem.RunsAddAtMemSpec
import TcpLayer.Lemmas.Data.Runs.RunsInvDropLen
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Data.Runs.FitsTotal
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveHoldEarlyBytesSpec.Count
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveHoldEarlyBytesSpec.Empty
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveHoldEarlyBytesSpec.Finish
import TcpLayer.Effect.Arrive.HoldEarly
import TcpLayer.Effect.Seq.Min64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataRuns
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataUserHelpers

set_option autoImplicit false

namespace TcpLayerTopDataRunsMem

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec)
open TcpLayerSackInv (boardOf RunsInv SliceRunsOk runsInv_to_sliceRunsOk sliceRunsOk_to_runsInv)

theorem arrive_hold_early_bytes_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (position : U64) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early lo hi)
    (hpos_ge : c.recv.next.val ≤ position.val)
    (hlo_ge : c.recv.next.val ≤ lo)
    (hlo : lo ≤ position.val)
    (hseg : at_.val + text.val ≤ bytes.length)
    (hwin_le_rm : c.recv.edge.val - c.recv.next.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hhi_eq : hi = c.recv.edge.val)
    (hhi_u64 : hi ≤ U64.max) :
    ∃ c', arrive.Conn.hold_early bR bM eR eM c at_ text bytes position = ok c' ∧
      c' = { c with
        incarnation.ack_owed := true, incarnation.cold_mask := c'.cold_mask,
        incarnation.recv_cold := { c.recv_cold with
          early_last := c'.recv_cold.early_last
          sack_recent := c'.recv_cold.sack_recent
          sack_recent_len := c'.recv_cold.sack_recent_len
          early_fin := c'.recv_cold.early_fin },
        recv_buffer := c'.recv_buffer, early := c'.early } ∧
      (c'.recv_cold.early_fin = c.recv_cold.early_fin ∨ c'.recv_cold.early_fin = seq.FAR) ∧
      -- The FIN's backing run keeps its octets while the FIN stays kept.
      (∀ held ∈ boardOf (lwE.view c.early.rows) c.early.len, held.2 = c.recv_cold.early_fin.val →
        c'.recv_cold.early_fin ≠ seq.FAR → ∀ p, held.1 ≤ p → p < held.2 →
          inBoard (boardOf (lwE.view c'.early.rows) c'.early.len) p) ∧
      RingWf lwB c'.recv_buffer ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      c'.recv_buffer.start = c.recv_buffer.start ∧
      c'.recv_buffer.len = c.recv_buffer.len ∧
      ringBytes lwB c'.recv_buffer = ringBytes lwB c.recv_buffer ∧
      RunsInv lwE c'.early lo hi ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      (let b0 := boardOf (lwE.view c.early.rows) c.early.len
       let b1 := boardOf (lwE.view c'.early.rows) c'.early.len
       let cnt := min text.val (c.recv.edge.val - position.val)
       (∀ p, inBoard b1 p → inBoard b0 p ∨ (position.val ≤ p ∧ p < position.val + cnt ∧
         (c.recv.next.val ≤ c.recv_cold.early_fin.val → p < c.recv_cold.early_fin.val))) ∧
       (∀ p, inBoard b1 p →
         let k := c.recv_buffer.len.val + (p - c.recv.next.val)
         ringByteAt lwB c'.recv_buffer k =
           if inBoard b0 p then ringByteAt lwB c.recv_buffer k
           else UInt8.ofNat (bytes.val.getD (at_.val + (p - position.val)) 0#u8).val)) := by
  classical
  obtain ⟨offset, hoff, hoffv, -⟩ := ok_of_spec (UScalar.sub_spec (x := position) (y := c.recv.next) hpos_ge)
  obtain ⟨win, hwin, hwinv⟩ := receive_window_spec bR bM eR eM (TcpEffect.owing c)
  obtain ⟨rm, hrm, hrmv⟩ := conn_room_spec eR eM lwB (TcpEffect.owing c) hwf_buf
  obtain ⟨room, hroom, hroomVal⟩ := TcpEffect.min64_exists win rm
  obtain ⟨finCap, hfin, hfinCapV⟩ := fin_room_spec bR bM eR eM (TcpEffect.owing c)
  obtain ⟨lim, hlim, hlimv⟩ := TcpEffect.min64_exists room finCap
  have hlimit : TcpEffect.HoldLimit bR bM eR eM c position offset lim :=
    .mk hoff hwin hrm hroom hfin hlim
  change finCap.val = (if c.recv.next.val ≤ c.recv_cold.early_fin.val then
    c.recv_cold.early_fin.val - c.recv.next.val else 18446744073709551615) at hfinCapV
  change win.val = c.recv.edge.val - c.recv.next.val at hwinv
  change rm.val = (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val at hrmv
  have limitWindow : lim.val ≤ c.recv.edge.val - c.recv.next.val := by
    rw [hlimv, hroomVal, hwinv]
    exact (Nat.min_le_left _ _).trans (Nat.min_le_left _ _)
  have limitRoom : lim.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
    rw [hlimv, hroomVal, hrmv]
    exact (Nat.min_le_left _ _).trans (Nat.min_le_right _ _)
  have limitFin : c.recv.next.val ≤ c.recv_cold.early_fin.val →
      lim.val ≤ c.recv_cold.early_fin.val - c.recv.next.val := by
    intro kept
    have capVal : finCap.val = c.recv_cold.early_fin.val - c.recv.next.val := by
      rw [hfinCapV, ite_eq_left_of_eq_true _ _ (eq_true kept)]
    rw [hlimv, ← capVal]
    exact Nat.min_le_right _ _
  have unchangedPost : arrive_hold_early_bytes_spec_Post lwB lwE c (TcpEffect.owing c)
      at_ text bytes position lo hi := by
    refine ⟨rfl, Or.inl rfl, fun held hm _ _ p h1 h2 => ⟨held, hm, h1, h2⟩,
      hwf_buf, rfl, rfl, rfl, rfl, hinv_early, rfl, fun _ hp => Or.inl hp, fun p hp => ?_⟩
    dsimp only at hp ⊢
    rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
  by_cases hge : offset >= lim
  · exact ⟨TcpEffect.owing c,
      (TcpEffect.hold_early_effect bR bM eR eM c at_ text bytes position _).mpr (.past hlimit hge),
      unchangedPost⟩
  · have hlt : offset.val < lim.val := by have : ¬ lim.val ≤ offset.val := hge; omega
    obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := lim) (y := offset) (Nat.le_of_lt hlt))
    obtain ⟨cnt, hcnt, hcntv⟩ := TcpEffect.min64_exists (UScalar.cast .U64 text) i1
    have hcount : TcpEffect.HoldCount text offset lim cnt := .mk hi1 hcnt
    have count := arrive_hold_early_bytes_spec_count c (lwB.view c.recv_buffer.storage).length
      at_ text bytes position offset lim cnt hoffv hlt limitWindow limitRoom limitFin
      (by rw [hcntv, cast_usize_u64 text, hi1v]) hseg hpos_ge (by rw [← hhi_eq]; exact hhi_u64)
      hwf_buf.1
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
      (UScalar.add_spec (x := position) (y := cnt) (by rw [u64_max_eq]; have := count.end_u64; omega))
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := UScalar.cast .Usize cnt)
      (by rw [usize_max_eq, count.count_usize]; have := count.at_usize; omega))
    have stopVal : i4.val = at_.val + cnt.val := by rw [hi4v, count.count_usize]
    obtain ⟨s, hs, hsv, hsl⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := at_, «end» := i4 } bytes (by change at_.val ≤ i4.val; rw [stopVal]; exact Nat.le_add_right _ _)
        (by dsimp only; rw [stopVal]; exact count.bytes_fit))
    dsimp only at hsv hsl
    obtain ⟨sliceLen, sliceRead⟩ :=
      arrive_hold_early_bytes_spec_slice bytes s at_ i4 cnt.val stopVal count.bytes_fit hsv hsl
    have stopHigh : i2.val ≤ hi := by rw [hi2v, hhi_eq]; exact count.edge
    by_cases hz : c.early.len = 0#usize
    · exact arrive_hold_early_bytes_spec_empty lwB lwE c at_ text bytes position lo hi offset lim
        cnt i2 i4 s hlimit hge hcount count hpos_ge hwf_buf hinv_early hlo hhi_eq hi2 hi2v hi4 hs
        sliceLen sliceRead hz
    · obtain ⟨fit, hfit⟩ := TcpLayerTopDataRunsFits.fits_total lwE c.early position i2 hinv_early.len_le
      cases fit with
      | false =>
        exact ⟨TcpEffect.owing c,
          (TcpEffect.hold_early_effect bR bM eR eM c at_ text bytes position _).mpr
            (.refused hlimit hge hcount hz hi2 hfit),
          unchangedPost⟩
      | true =>
        obtain ⟨c1, hc1, hc1eq, -⟩ :=
          arrive_write_uncovered_bytes_spec lwB lwE (TcpEffect.owing c) position s lo hi
            hwf_buf hinv_early hpos_ge
            (by
              change (position.val - c.recv.next.val) + s.length ≤
                (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val
              rw [sliceLen, ← count.offset_val]
              exact count.room)
            (by rw [sliceLen]; exact count.end_u64)
        have hc1_early : c1.early = c.early := by rw [hc1eq]
        have hinv_c1 : RunsInv lwE c1.early lo hi := by rw [hc1_early]; exact hinv_early
        obtain ⟨o, r, hadd, hinv_r, hcap_r, hnone, hsome⟩ :=
          runs_add_at_mem_spec lwE c1.early position i2 lo hi hinv_c1 hlo stopHigh
        obtain ⟨o', r', hadd', -, -, hidx_r, -⟩ :=
          runs_add_at_idx_spec lwE c1.early position i2 lo hi hinv_c1 hlo stopHigh
        rw [hadd'] at hadd; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hadd)
        have hslice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
            bytes { start := at_, «end» := i4 } = ok s := by
          simpa only [Slice.index_SliceIndexRangeUsizeSliceInst] using hs
        refine arrive_hold_early_bytes_spec_finish lwB lwE c c1 at_ text bytes position lo hi
          offset lim cnt i2 i4 s hlimit hge hcount hz hi2 hfit hi4 hslice count hpos_ge hlo_ge
          hwin_le_rm hwf_buf hinv_early hhi_eq sliceLen sliceRead hc1 r' o' hadd' hinv_r
          (by rw [hcap_r, hc1_early]) hidx_r ?_ ?_
        · cases o' with
          | none =>
            intro p hp
            exact Or.inl (by rw [← hc1_early, ← hnone rfl]; exact hp)
          | some idx =>
            intro p hp
            have hm := (hsome idx rfl p).mp hp
            rw [hc1_early, hi2v] at hm
            exact hm
        · cases o' with
          | none =>
            intro held hm _ _ p h1 h2
            rw [hnone rfl, hc1_early]
            exact ⟨held, hm, h1, h2⟩
          | some idx =>
            intro held hm _ _ p h1 h2
            exact (hsome idx rfl p).mpr (Or.inl (by rw [hc1_early]; exact ⟨held, hm, h1, h2⟩))

end TcpLayerTopDataRunsMem
