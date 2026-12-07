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
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Helpers
import TcpLayer.Lemmas.Close.Arrive.TextSpec.RingWrite
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.WriteUncovered

/-! # TcpLayerTopCloseArriveTextSpec: write_uncovered total spec -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveUnaSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTextSpec

section ConnText
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## 3. `write_uncovered`, `hold_early`, `take_text`, and `arrive_text` -/

private theorem write_uncovered_loop_total (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (t : E) (start_pos : U64) (data : Slice U8) (base end_pos : U64) (len : Usize)
    (hlen : len.val ≤ (lwE.view t).length)
    (hbase_st : base.val ≤ start_pos.val) (hend_eq : end_pos.val = start_pos.val + data.length) :
    ∀ fuel (r : ring.Ring B) (cur : U64) (i : Usize),
      len.val - i.val ≤ fuel → i.val ≤ len.val →
      RingWf lwB r →
      start_pos.val ≤ cur.val → cur.val ≤ end_pos.val →
      end_pos.val - base.val ≤ (lwB.view r.storage).length - r.len.val →
      ∃ (r' : ring.Ring B) (cur' : U64),
        TcpEffect.WriteUncoveredLoopRun iR iM eR t start_pos data base end_pos len ⟨r, cur, i⟩
          (r', cur') ∧
        r'.start = r.start ∧ r'.len = r.len ∧
        (lwB.view r'.storage).length = (lwB.view r.storage).length ∧
        RingWf lwB r' ∧ start_pos.val ≤ cur'.val ∧
        (∀ k, k < r.len.val → ringByteAt lwB r' k = ringByteAt lwB r k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r cur i hfuel hile hwf hsc hce hfit
    exact ⟨r, cur, .done (.done (Or.inl (show len.val ≤ i.val by omega))), rfl, rfl, rfl, hwf, hsc, fun _ _ => rfl⟩
  | succ m ih =>
    intro r cur i hfuel hile hwf hsc hce hfit
    by_cases hcond : (i < len) && (cur < end_pos)
    · have hc := hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hilt : i.val < len.val := hc.1
      have hclt : cur.val < end_pos.val := hc.2
      obtain ⟨run, hrun, _⟩ := slice_index_total (lwE.view t) i (by omega)
      have hmaxE := usize_max_ge_slice_len (lwE.view t)
      have h1u := one_usize_val
      obtain ⟨i1, hi1, hi1v⟩ := add_ok i 1#usize (by omega)
      by_cases h1 : run.«end» <= cur
      · obtain ⟨r', cur', hrec, hst, hln, hcp, hwf', hsc', hby⟩ :=
          ih r cur i1 (by omega) (by omega) hwf hsc hce hfit
        exact ⟨r', cur',
          .step (.skip hilt hclt (lwE.as_ref t) hrun h1 hi1) hrec,
          hst, hln, hcp, hwf', hsc', hby⟩
      · have hextends : cur < run.«end» := Nat.lt_of_not_le h1
        by_cases h2 : run.start >= end_pos
        · exact ⟨r, cur,
            .done (.past_end hilt hclt (lwE.as_ref t) hrun hextends h2),
            rfl, rfl, rfl, hwf, hsc, fun _ _ => rfl⟩
        · have hrun_lt_end : run.start.val < end_pos.val := by
            have : ¬ (end_pos.val ≤ run.start.val) := h2; omega
          have hr1 : ∃ r1 : ring.Ring B,
              TcpEffect.WriteUncoveredStep iR iM eR t start_pos data base end_pos len
                ⟨r, cur, i⟩ ⟨r1, run.«end», i1⟩ ∧
              r1.start = r.start ∧ r1.len = r.len ∧
              (lwB.view r1.storage).length = (lwB.view r.storage).length ∧
              RingWf lwB r1 ∧
              (∀ k, k < r.len.val → ringByteAt lwB r1 k = ringByteAt lwB r k) := by
            by_cases h3 : cur < run.start
            · have h3v : cur.val < run.start.val := h3
              obtain ⟨j1, hj1, hj1v⟩ := sub_ok cur base (by omega)
              obtain ⟨j2, hj2, hj2v⟩ := sub_ok cur start_pos hsc
              obtain ⟨j3, hj3, hj3v⟩ := sub_ok run.start start_pos (by omega)
              have hcap_lt : (lwB.view r.storage).length < 2 ^ UScalarTy.Usize.numBits := slice_len_lt_usize_bits _
              have hdata_lt : data.length < 2 ^ UScalarTy.Usize.numBits := slice_len_lt_usize_bits _
              have hoff_v : (UScalar.cast .Usize j1).val = j1.val := by
                rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
              have hdf_v : (UScalar.cast .Usize j2).val = j2.val := by
                rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
              have hdt_v : (UScalar.cast .Usize j3).val = j3.val := by
                rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
              obtain ⟨s1, hs1, _, hs1_len⟩ := ok_of_spec
                (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
                  { start := UScalar.cast .Usize j2, «end» := UScalar.cast .Usize j3 }
                  data (by change (UScalar.cast .Usize j2).val ≤ (UScalar.cast .Usize j3).val; omega)
                  (by change (UScalar.cast .Usize j3).val ≤ data.length; omega))
              dsimp only at hs1_len
              obtain ⟨r1, hwa, hst1, hln1, hcp1, hwf1, hout1, _⟩ :=
                ring_write_at_total_spec iR iM lwB r (UScalar.cast .Usize j1) s1 hwf (by omega)
              have hs1' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data
                  { start := UScalar.cast .Usize j2, «end» := UScalar.cast .Usize j3 } = ok s1 := by
                simpa only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice] using hs1
              exact ⟨r1,
                .write hilt hclt (lwE.as_ref t) hrun hextends hrun_lt_end h3 hj1 hj2 hj3 hs1' hwa hi1,
                hst1, hln1, hcp1, hwf1,
                fun k hk => hout1 k (by have := hwf.2.1; omega) (Or.inl (by omega))⟩
            · exact ⟨r,
                .overlap hilt hclt (lwE.as_ref t) hrun hextends hrun_lt_end (Nat.le_of_not_lt h3) hi1,
                rfl, rfl, rfl, hwf, fun _ _ => rfl⟩
          obtain ⟨r1, hstep, hst1, hln1, hcp1, hwf1, hby1⟩ := hr1
          have hcur1_ge : start_pos.val ≤ run.«end».val := by
            have : cur.val < run.«end».val := hextends; omega
          by_cases hcur1_le : run.«end».val ≤ end_pos.val
          · obtain ⟨r', cur', hrec, hst', hln', hcp', hwf', hsc', hby'⟩ :=
              ih r1 run.«end» i1 (by omega) (by omega) hwf1 hcur1_ge hcur1_le (by rw [hcp1, hln1]; exact hfit)
            exact ⟨r', cur', .step hstep hrec,
              hst'.trans hst1, hln'.trans hln1, hcp'.trans hcp1, hwf', hsc',
              fun k hk => (hby' k (by rw [hln1]; exact hk)).trans (hby1 k hk)⟩
          · have hdone : end_pos ≤ run.«end» := Nat.le_of_not_le hcur1_le
            exact ⟨r1, run.«end», .step hstep (.done (.done (Or.inr hdone))),
              hst1, hln1, hcp1, hwf1, hcur1_ge, hby1⟩
    · have hstop : len ≤ i ∨ end_pos ≤ cur := by
        by_cases hlt : i < len
        · exact Or.inr (Nat.le_of_not_lt fun h => hcond (by simp [hlt, h]))
        · exact Or.inl (Nat.le_of_not_lt hlt)
      exact ⟨r, cur, .done (.done hstop), rfl, rfl, rfl, hwf, hsc, fun _ _ => rfl⟩

theorem write_uncovered_total_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (start_pos : U64) (data : Slice U8)
    (hwfB : RingWf lwB c.recv_buffer)
    (hlenE : c.early.len.val ≤ (lwE.view c.early.rows).length)
    (hbase_st : c.recv.next.val ≤ start_pos.val)
    (hfit : start_pos.val + data.length ≤ c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
    (hlim : start_pos.val + data.length ≤ seq.LIMIT.val) :
    ∃ r' : ring.Ring B,
      arrive.Conn.write_uncovered iR iM eR eM c start_pos data =
        ok { c with recv_buffer := r' } ∧
      r'.start = c.recv_buffer.start ∧ r'.len = c.recv_buffer.len ∧
      (lwB.view r'.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      RingWf lwB r' ∧
      (∀ k, k < c.recv_buffer.len.val → ringByteAt lwB r' k = ringByteAt lwB c.recv_buffer k) := by
  have hcast_d : (UScalar.cast .U64 data.len).val = data.length := by
    rw [cast_u64_usize, Slice.len_val]
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  obtain ⟨end_pos, hend, hendv⟩ := add_ok start_pos (UScalar.cast .U64 (Slice.len data)) (by rw [u64_max_eq, hcast_d]; omega)
  have h0u := zero_usize_val
  obtain ⟨r1, cur1, hloop, hst1, hln1, hcp1, hwf1, hsc1, hby1⟩ :=
    write_uncovered_loop_total iR iM eR eM lwB lwE c.early.rows start_pos data c.recv.next end_pos
      c.early.len hlenE hbase_st (by omega) c.early.len.val c.recv_buffer start_pos 0#usize
      (by omega) (Nat.zero_le _) hwfB (Nat.le_refl _) (by omega) (by omega)
  by_cases hlt : cur1 < end_pos
  · have hltv : cur1.val < end_pos.val := hlt
    obtain ⟨j2, hj2, hj2v⟩ := sub_ok cur1 c.recv.next (by omega)
    obtain ⟨j3, hj3, hj3v⟩ := sub_ok cur1 start_pos hsc1
    have hcap_lt : (lwB.view r1.storage).length < 2 ^ UScalarTy.Usize.numBits := slice_len_lt_usize_bits _
    have hdata_lt : data.length < 2 ^ UScalarTy.Usize.numBits := slice_len_lt_usize_bits _
    have hoff_v : (UScalar.cast .Usize j2).val = j2.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    have hdf_v : (UScalar.cast .Usize j3).val = j3.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨s, hs, _, hs_len⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := UScalar.cast .Usize j3 }
        data (by change (UScalar.cast .Usize j3).val ≤ data.length; omega))
    dsimp only at hs_len
    obtain ⟨r2, hwa, hst2, hln2, hcp2, hwf2, hout2, _⟩ :=
      ring_write_at_total_spec iR iM lwB r1 (UScalar.cast .Usize j2) s hwf1 (by rw [hcp1, hln1]; omega)
    have hs' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) data
        { start := UScalar.cast .Usize j3 } = ok s := by
      simpa only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice] using hs
    refine ⟨r2,
      (TcpEffect.write_uncovered_effect iR iM eR eM c start_pos data { c with recv_buffer := r2 }).mpr
        (.tail hend hloop hlt hj2 hj3 hs' hwa),
      hst2.trans hst1, hln2.trans hln1, hcp2.trans hcp1, hwf2,
      fun k hk => (hout2 k (by rw [hcp1]; have := hwfB.2.1; omega) (Or.inl (by rw [hln1]; omega))).trans (hby1 k hk)⟩
  · exact ⟨r1,
      (TcpEffect.write_uncovered_effect iR iM eR eM c start_pos data { c with recv_buffer := r1 }).mpr
        (.covered hend hloop (Nat.le_of_not_lt hlt)),
      hst1, hln1, hcp1, hwf1, hby1⟩

end ConnText

end TcpLayerTopCloseArriveTextSpec
