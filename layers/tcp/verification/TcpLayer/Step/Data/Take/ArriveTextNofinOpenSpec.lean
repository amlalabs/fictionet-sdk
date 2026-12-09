import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Data.Arrive.Core.ArriveNoteUrgentSpec
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveHoldEarlySpec
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Cong.EpisodeSpanOfSavedFlight
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Take.OpenRowWfOfSlot
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Seq.Min64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataRuns
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataArriveAck
open TcpLayerTopDataTick TcpLayerTopDataCong TcpLayerTopAssembly

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataTake

/-- `omega` after reading the row-field abbreviations of `TcpLayerScoreboard`
(`c.recv` for `c.incarnation.recv`, ...) as the fields they name. -/
local macro "omega_c" : tactic =>
  `(tactic| ((try simp only [conn.Conn.state, conn.Conn.ack_owed, conn.Conn.idle, conn.Conn.resend, conn.Conn.keep_alive_owed, conn.Conn.ts_recent, conn.Conn.cold_mask, conn.Conn.has_rx_ack_window, conn.Conn.last_rx_ack_window, conn.Conn.last_ack_sent, conn.Conn.last_send, conn.Conn.ends, conn.Conn.tx_base_sum, conn.Conn.tx_max_len, conn.Conn.agreed, conn.Conn.timers, conn.Conn.send, conn.Conn.recv, conn.Conn.congestion, conn.Conn.rtt, conn.Conn.rtt_config, conn.Conn.opened, conn.Conn.isn, conn.Conn.probes_unanswered, conn.Conn.probe_answered, conn.Conn.last_heard, conn.Conn.keep_alive_from, conn.Conn.outstanding_since, conn.Conn.keep_alive_at, conn.Conn.user_timeout_at, conn.Conn.soft_error, conn.Conn.retrans, conn.Conn.karn, conn.Conn.challenge, conn.Conn.ecn, conn.Conn.send_cold, conn.Conn.recv_cold, conn.Conn.cc, conn.Conn.tw_at_far, conn.Conn.nagle, conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.tos, conn.Conn.hop_limit, conn.Conn.offer_timestamps, conn.Conn.ack_delay_ms] at *) <;> omega))

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec acceptable_spec)
open TcpLayerSackInv (RunsInv SackBoardInv)

private theorem arrive_hold_early_min_sync_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (position : U64) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early lo hi)
    (hsync : SackColdSync c)
    (hpos_ge : c.incarnation.recv.next.val ≤ position.val)
    (hlo : lo ≤ position.val)
    (hseg : at_.val + text.val ≤ bytes.length)
    (hhi_fit : min c.incarnation.recv.edge.val
      (c.incarnation.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) ≤ hi)
    (hhi_u64 : hi ≤ U64.max) :
    ∃ c', arrive.Conn.hold_early bR bM eR eM c at_ text bytes position = ok c' ∧
      c' = { c with
        incarnation.ack_owed := true
        incarnation.cold_mask := c'.incarnation.cold_mask
        incarnation.recv_cold := c'.incarnation.recv_cold
        recv_buffer := c'.recv_buffer, early := c'.early } ∧
      RingWf lwB c'.recv_buffer ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      c'.recv_buffer.len = c.recv_buffer.len ∧
      RunsInv lwE c'.early lo hi ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      SackColdSync c' := by
  obtain ⟨c', hc', hc'eq, hwf', hcap', -, hlen', -, hinv', hcapE', hdef', hsync'⟩ :=
    arrive_hold_early_min_spec lwB lwE c at_ text bytes position lo hi hwf_buf hinv_early
      hpos_ge hlo hseg hhi_fit hhi_u64
  exact ⟨c', hc', hc'eq, hwf', hcap', hlen', hinv', hcapE', hdef', hsync' hsync⟩

/-- Tight `arrive_text` specification for open rows with `hasFin = false`: preserves the
exact `RowsInv` `RunsInv` bound `[recv.next, min recv.edge (recv.next + room)]`,
`recv.next ≤ recv.edge`, and `SackColdSync`. -/
private theorem take_text_in_order_min_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c1 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (from_ count offered : Usize)
    (hwf1 : OpenRowWf lwB lwE c1)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hcnt_le_rm : count.val ≤ (lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val)
    (hcnt_le_win : count.val ≤ c1.incarnation.recv.edge.val - c1.incarnation.recv.next.val)
    (hfit : from_.val + count.val ≤ bytes.length)
    (hnk : ¬ TcpLayerArrive.KeptFin c1) :
    ∃ (c_m : conn.Conn B E) (taken : Usize),
      (if c1.early.len = 0#usize then do
         let i5' ← from_ + count
         let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := from_, «end» := i5' }
         let (n, r) ← ring.Ring.write bR bM c1.recv_buffer s
         let i6 ← lift (UScalar.cast .U64 n)
         let i7 ← c1.incarnation.recv.next + i6
         ok ({ c1 with incarnation.recv := { c1.incarnation.recv with next := i7}, recv_buffer := r }, n)
       else do
         let i5 ← lift (UScalar.cast .U64 count)
         let i6 ← arrive.Conn.fin_room bR bM eR eM c1
         let i7 ← seq.min64 i5 i6
         let count1 ← lift (UScalar.cast .Usize i7)
         let i8 ← from_ + count1
         let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := from_, «end» := i8 }
         let self2 ← arrive.Conn.write_uncovered bR bM eR eM c1 c1.incarnation.recv.next s
         let r ← ring.Ring.extend bR bM self2.recv_buffer count1
         let i9 ← lift (UScalar.cast .U64 count1)
         let i10 ← self2.incarnation.recv.next + i9
         let b ← arrive.has seg.flags arrive.FIN
         let self3 ←
           if (b && (count1 = offered)) && (i10 < self2.incarnation.recv.edge) then
             ok { self2 with incarnation.recv := { self2.incarnation.recv with next := i10}, recv_buffer := r }
           else
             arrive.Conn.join_early_held bR bM eR eM
               { self2 with incarnation.recv := { self2.incarnation.recv with next := i10}, recv_buffer := r }
         ok (self3, count1)) = ok (c_m, taken) ∧
      c_m = { c1 with
        incarnation.ack_owed := c_m.incarnation.ack_owed, incarnation.cold_mask := c_m.incarnation.cold_mask,
        incarnation.recv := { c1.incarnation.recv with next := c_m.incarnation.recv.next}, recv_buffer := c_m.recv_buffer, early := c_m.early } ∧
      RingWf lwB c_m.recv_buffer ∧
      (lwB.view c_m.recv_buffer.storage).length = (lwB.view c1.recv_buffer.storage).length ∧
      (lwE.view c_m.early.rows).length = (lwE.view c1.early.rows).length ∧
      c1.incarnation.recv.next.val ≤ c_m.incarnation.recv.next.val ∧
      c_m.incarnation.recv.next.val ≤ c1.incarnation.recv.edge.val ∧
      RunsInv lwE c_m.early c_m.incarnation.recv.next.val
        (min c_m.incarnation.recv.edge.val (c_m.incarnation.recv.next.val + ((lwB.view c_m.recv_buffer.storage).length - c_m.recv_buffer.len.val))) ∧
      (c_m.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      SackColdSync c_m ∧
      (c1.incarnation.ack_owed = true → c_m.incarnation.ack_owed = true) := by
  let hi1 := min c1.incarnation.recv.edge.val
    (c1.incarnation.recv.next.val + ((lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val))
  have hhi_le_edge : hi1 ≤ c1.incarnation.recv.edge.val := Nat.min_le_left _ _
  have hlen_le_us : bytes.length ≤ Usize.max := by
    have := (Slice.len bytes).hBounds; rw [Slice.len_val] at this
    rw [Usize.max_def]; simp only [Usize.numBits] at *; omega
  obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec
    (UScalar.add_spec (x := from_) (y := count) (by rw [usize_max_eq]; omega))
  obtain ⟨sl, hsl, -, hsl_len⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := from_, «end» := i5 } bytes
      (by change from_.val ≤ i5.val; omega)
      (by change i5.val ≤ bytes.length; omega))
  dsimp only at hsl_len
  have hsl_len' : sl.length = count.val := by rw [hsl_len]; omega
  by_cases he0 : c1.early.len = 0#usize
  · simp only [he0, ↓reduceIte, hi5, Slice.index_SliceIndexRangeUsizeSliceInst, hsl, bind_ok]
    obtain ⟨n, r, hwr, hwf_r, hcap_r, hnv, -, hlen_r, -⟩ := ring_write_spec lwB c1.recv_buffer sl hwf1.wf_rx
    have hnv_eq : n.val = count.val := by rw [hnv, hsl_len']; omega
    obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
      (UScalar.add_spec (x := c1.incarnation.recv.next) (y := UScalar.cast .U64 n)
        (by rw [u64_scalar_max_val, cast_usize_u64]; have := open_hi_u64 hwf1; rw [u64_max_val] at this; omega))
    simp only [hwr, lift, hi7, bind_ok, uncurry_apply_pair]
    have hinv_e : RunsInv lwE c1.early i7.val
        (min c1.incarnation.recv.edge.val (i7.val + ((lwB.view r.storage).length - r.len.val))) := by
      have hclr := runsInv_clear lwE c1.early i7.val
        (min c1.incarnation.recv.edge.val (i7.val + ((lwB.view r.storage).length - r.len.val)))
      have heq_e : ({ c1.early with len := 0#usize } : assemble.Runs E) = c1.early := by rw [← he0]
      rwa [heq_e] at hclr
    exact ⟨_, n, rfl, rfl, hwf_r, hcap_r, rfl, by rw [hi7v, cast_usize_u64]; omega,
      by rw [hi7v, cast_usize_u64]; have := hwf1.recv_nxt_edge; omega,
      hinv_e, rfl, hwf1.sack_sync, fun h => h⟩
  · obtain ⟨fr, hfr, hfrv⟩ := TcpLayerArrive.fin_room_spec bR bM eR eM c1
    have hfr_ge : count.val ≤ fr.val := by
      have := TcpLayerArrive.usize_lt count
      rw [hfrv]; unfold TcpLayerArrive.KeptFin at hnk; split <;> omega
    obtain ⟨m, hm⟩ : ∃ m, seq.min64 (UScalar.cast .U64 count) fr = ok m := by
      exact ⟨_, TcpEffect.min64_eq _ _⟩
    have hmv := TcpEffect.min64_val hm
    have hmc : UScalar.cast .Usize m = count := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq, hmv, cast_usize_u64, Nat.min_eq_left hfr_ge]
      exact Nat.mod_eq_of_lt (by simpa using count.hBounds)
    simp only [he0, ↓reduceIte, lift, bind_ok, hfr, hm, hmc, hi5, Slice.index_SliceIndexRangeUsizeSliceInst, hsl]
    obtain ⟨s2, hs2, hs2eq, hwf_s2, hcap_s2, -, hlen_s2, -⟩ :=
      arrive_write_uncovered_spec lwB lwE c1 c1.incarnation.recv.next sl c1.incarnation.recv.next.val hi1
        hwf1.wf_rx hwf1.early_inv (Nat.le_refl _) (by omega_c)
        (by have := open_hi_u64 hwf1; omega_c)
    have hs2_nxt : s2.incarnation.recv.next = c1.incarnation.recv.next := by rw [hs2eq]
    have hs2_edge : s2.incarnation.recv.edge = c1.incarnation.recv.edge := by rw [hs2eq]
    have hs2_early : s2.early = c1.early := by rw [hs2eq]
    have hs2_cm : s2.incarnation.cold_mask = c1.incarnation.cold_mask := by rw [hs2eq]
    have hs2_sack : s2.sacked = c1.sacked := by rw [hs2eq]
    obtain ⟨r, hr, hr_st, -, hr_wf, hr_len⟩ := ring_extend_spec lwB s2.recv_buffer count hwf_s2
    obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
      (UScalar.add_spec (x := s2.incarnation.recv.next) (y := UScalar.cast .U64 count)
        (by rw [u64_scalar_max_val, cast_usize_u64, hs2_nxt]; have := open_hi_u64 hwf1; rw [u64_max_val] at this; omega))
    have hi7v' : i7.val = c1.incarnation.recv.next.val + count.val := by rw [hi7v, cast_usize_u64, hs2_nxt]
    have hcap_r : (lwB.view r.storage).length = (lwB.view c1.recv_buffer.storage).length := by
      rw [hr_st, hcap_s2]
    have hlen_r' : r.len.val = c1.recv_buffer.len.val + count.val := by
      rw [hr_len, hlen_s2]; omega
    have hs2'_hi : i7.val + ((lwB.view r.storage).length - r.len.val) =
        c1.incarnation.recv.next.val + ((lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val) := by
      have := hwf1.wf_rx.2.1; omega
    have hs2'_le_hi : i7.val ≤ hi1 := by
      dsimp only [hi1]; have := hwf1.recv_nxt_edge; omega
    have hhi_rm' : hi1 - i7.val ≤ (lwB.view r.storage).length - r.len.val := by omega
    let s2' : conn.Conn B E := { s2 with incarnation.recv := { s2.incarnation.recv with next := i7}, recv_buffer := r }
    obtain ⟨s3, hs3, hs3eq, hwf_s3, hst_s3, hinv_s3, hcapE_s3, hge_s3, hle_s3, hlen_s3, hdef_s3, hsync_s3⟩ :=
      arrive_join_early_held_tight_spec lwB lwE s2' c1.incarnation.recv.next.val hi1
        hr_wf (by show RunsInv lwE s2.early _ _; rw [hs2_early]; exact hwf1.early_inv)
        hs2'_le_hi hhi_rm'
        (by
          intro hk; apply hnk
          unfold TcpLayerArrive.KeptFin at hk ⊢
          have he : s2'.incarnation.recv.edge = c1.incarnation.recv.edge := hs2_edge
          have hf : s2'.incarnation.recv_cold.early_fin = c1.incarnation.recv_cold.early_fin := by
            show s2.incarnation.recv_cold.early_fin = _; rw [hs2eq]
          have hn : s2'.incarnation.recv.next.val = c1.incarnation.recv.next.val + count.val := hi7v'
          rw [he, hf, hn] at hk; omega)
    rw [hs2, bind_ok, hr, bind_ok, hi7, bind_ok, TcpLayerHas.has_eq, bind_ok]
    simp only [hno_fin, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hs3, bind_ok]
    have hs3_cap : (lwB.view s3.recv_buffer.storage).length = (lwB.view c1.recv_buffer.storage).length := by
      rw [hst_s3, hcap_r]
    have hs3_edge : s3.incarnation.recv.edge = c1.incarnation.recv.edge := by rw [hs3eq]; exact hs2_edge
    have hs3_hi : min s3.incarnation.recv.edge.val (s3.incarnation.recv.next.val + ((lwB.view s3.recv_buffer.storage).length - s3.recv_buffer.len.val)) = hi1 := by
      have hs3_len_le : s3.recv_buffer.len.val ≤ (lwB.view s3.recv_buffer.storage).length := hwf_s3.2.1
      have hr_le : r.len.val ≤ (lwB.view r.storage).length := hr_wf.2.1
      have hge' : i7.val ≤ s3.incarnation.recv.next.val := hge_s3
      have hlen' : s3.recv_buffer.len.val = r.len.val + (s3.incarnation.recv.next.val - i7.val) := hlen_s3
      rw [hs3_cap] at hs3_len_le ⊢
      rw [hs3_edge]
      have h2 : s3.incarnation.recv.next.val + ((lwB.view c1.recv_buffer.storage).length - s3.recv_buffer.len.val) =
          i7.val + ((lwB.view r.storage).length - r.len.val) := by omega
      rw [h2, hs2'_hi]
    refine ⟨s3, count, rfl, ?_, hwf_s3, hs3_cap, by rw [hcapE_s3]; show (lwE.view s2.early.rows).length = _; rw [hs2_early],
      by have : i7.val ≤ s3.incarnation.recv.next.val := hge_s3; omega,
      Nat.le_trans hle_s3 hhi_le_edge, by rw [hs3_hi]; exact hinv_s3,
      by rw [hdef_s3]; show (s2.incarnation.cold_mask.val &&& _) = _; rw [hs2_cm],
      hsync_s3 (by intro hz; show s2.sacked.len = 0#usize; rw [hs2_sack]; exact hwf1.sack_sync (by rw [← hs2_cm]; exact hz)),
      fun _ => by rw [hs3eq]⟩
    rw [hs3eq]; dsimp only [s2']; rw [hs2eq]

theorem arrive_text_nofin_open_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hwf : OpenRowWf lwB lwE c)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (hnk : ¬ TcpLayerArrive.KeptFin c) :
    ∃ c', arrive.Conn.arrive_text bR bM eR eM c seg bytes = ok c' ∧
      OpenArrivePost lwB lwE c c' ∧
      c'.now = c.now := by
  unfold arrive.Conn.arrive_text
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hnext_lt : c.incarnation.recv.next.val < 2 ^ 62 := by have := hwf.recv_nxt_lim; omega
  obtain ⟨pos, hpos, hposv⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next seg.seq hnext_lt)
  have hskip_bound : c.incarnation.recv.next.val - pos.val ≤ Usize.max := by
    have h231 : 2 ^ 31 ≤ Usize.max := by have := usize_max_ge; omega
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at hposv
    split at hposv <;> omega
  have hpos_lt : pos.val < 2 ^ 63 := by
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at hposv
    split at hposv <;> omega
  set syn_inc : U64 := core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)
  have hsyn_le : syn_inc.val ≤ 1 := by
    dsimp only [syn_inc]; cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  obtain ⟨text_pos, htext_pos, htext_posv⟩ := ok_of_spec
    (UScalar.add_spec (x := pos) (y := syn_inc) (by rw [u64_scalar_max_val]; omega))
  have hskip_bound' : c.incarnation.recv.next.val - text_pos.val ≤ Usize.max := by omega
  have hbody : ∀ (s : conn.State) (takes : Bool), s = c.incarnation.state →
      ∃ c' : conn.Conn B E,
        (do
          let position ← seq.lift_seq c.incarnation.recv.next seg.seq
          let b_syn ← arrive.has seg.flags arrive.SYN
          let i_syn ← lift (core.convert.num.FromU64Bool.from b_syn)
          let text_pos_ ← position + i_syn
          let b ← arrive.has seg.flags arrive.URG
          let self1 ←
            if (b && takes) && (¬ c.incarnation.recv.fin) then
              arrive.Conn.note_urgent bR bM eR eM { c with incarnation.state := s } seg c.incarnation.recv.next
            else ok { c with incarnation.state := s }
          let (self2, whole) ←
            if takes && (seg.text > 0#usize) then do
              let i1 ← conn.Conn.receive_window bR bM eR eM self1
              if i1 > 0#u64 then do
                let (whole1, self3) ← arrive.Conn.take_text bR bM eR eM self1 seg bytes text_pos_
                ok (self3, whole1)
              else ok (self1, false)
            else if takes then do
              let (b1, b2) ←
                if text_pos_ = self1.incarnation.recv.next then ok (self1.incarnation.ack_owed, true)
                else do
                  let b3 ← arrive.has seg.flags arrive.FIN
                  let b4 ← if b3 && (text_pos_ > self1.incarnation.recv.next) then ok true else ok self1.incarnation.ack_owed
                  ok (b4, false)
              ok ({ self1 with incarnation.ack_owed := b1 }, b2)
            else ok (self1, true)
          let b1 ← arrive.has seg.flags arrive.FIN
          let self3 ←
            if b1 && whole then
              if self2.incarnation.recv.fin || (self2.incarnation.recv.next < self2.incarnation.recv.edge) then
                arrive.Conn.arrive_fin bR bM eR eM self2
              else ok { self2 with incarnation.ack_owed := true }
            else if b1 && takes then do
              let i1 ← lift (UScalar.cast .U64 seg.text)
              let i2 ← text_pos_ + i1
              arrive.Conn.hold_fin bR bM eR eM self2 i2
            else ok self2
          if self3.incarnation.recv.next >= seq.LIMIT then arrive.Conn.reset bR bM eR eM self3
          else ok self3) = ok c' ∧
        OpenArrivePost lwB lwE c c' ∧
        c'.now = c.now := by
    intro s takes hs
    have heta : ({ c with incarnation.state := s } : conn.Conn B E) = c := by rw [hs]
    rw [heta, hpos, bind_ok, TcpLayerHas.has_eq, bind_ok, lift, bind_ok, htext_pos, bind_ok, TcpLayerHas.has_eq, bind_ok]
    have hurg : ∃ c1,
        (if (((seg.flags &&& arrive.URG) != 0#u8) && takes) && decide (¬ c.incarnation.recv.fin = true) then
           arrive.Conn.note_urgent bR bM eR eM c seg c.incarnation.recv.next
         else ok c) = ok c1 ∧
        c1 = { c with incarnation.recv := { c.incarnation.recv with urgent := c1.incarnation.recv.urgent },
                      reports := c1.reports, incarnation.recv_cold := c1.incarnation.recv_cold, incarnation.cold_mask := c1.incarnation.cold_mask } ∧
        (c1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        SackColdSync c1 ∧
        (c.reports.pending = true → c1.reports.pending = true) ∧
        c1.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := by
      by_cases hu : ((((seg.flags &&& arrive.URG) != 0#u8) && takes) && decide (¬ c.incarnation.recv.fin = true)) = true
      · simp only [hu, ↓reduceIte]
        obtain ⟨c1, hc1, hc1eq, hdef1, hsync1, hrep1, hfin1⟩ :=
          arrive_note_urgent_sync_spec bR bM eR eM c seg c.incarnation.recv.next
            (by have := hwf.wf_rx.1; have := hwf.wf_rx.2.1; omega) hnext_lt
        exact ⟨c1, hc1, hc1eq, hdef1, hsync1 hwf.sack_sync, hrep1, hfin1⟩
      · simp only [hu, Bool.false_eq_true, ↓reduceIte]
        exact ⟨c, rfl, rfl, rfl, hwf.sack_sync, fun h => h, rfl⟩
    obtain ⟨c1, hc1, hc1eq, hdef1, hsync1, hrep1, hfin1⟩ := hurg
    rw [hc1, bind_ok]
    have hwf1 : OpenRowWf lwB lwE c1 :=
      { hwf with
        open_state := by rw [hc1eq]; exact hwf.open_state
        wf_tx := by rw [hc1eq]; exact hwf.wf_tx
        flight := by rw [hc1eq]; exact hwf.flight
        wf_rx := by rw [hc1eq]; exact hwf.wf_rx
        sack_inv := by unfold SackBoardInv; rw [hc1eq]; exact hwf.sack_inv
        sack_sync := hsync1
        early_inv := by rw [hc1eq]; exact hwf.early_inv
        send_cycle := by rw [hc1eq]; exact hwf.send_cycle
        send_iss_una := by rw [hc1eq]; exact hwf.send_iss_una
        send_una_nxt := by rw [hc1eq]; exact hwf.send_una_nxt
        send_nxt_max := by rw [hc1eq]; exact hwf.send_nxt_max
        send_max_lim := by rw [hc1eq]; exact hwf.send_max_lim
        send_span := by rw [hc1eq]; exact hwf.send_span
        send_win := by rw [hc1eq]; exact hwf.send_win
        send_max_win := by rw [hc1eq]; exact hwf.send_max_win
        send_shift := by rw [hc1eq]; exact hwf.send_shift
        recv_shift := by rw [hc1eq]; exact hwf.recv_shift
        recv_cycle := by rw [hc1eq]; exact hwf.recv_cycle
        recv_irs_nxt := by rw [hc1eq]; exact hwf.recv_irs_nxt
        recv_nxt_edge := by rw [hc1eq]; exact hwf.recv_nxt_edge
        recv_win := by rw [hc1eq]; exact hwf.recv_win
        recv_nxt_lim := by rw [hc1eq]; exact hwf.recv_nxt_lim
        rtt_cfg := by rw [hc1eq]; exact hwf.rtt_cfg
        rtt_b := by rw [hc1eq]; exact hwf.rtt_b
        cong_wf := by rw [hc1eq]; exact hwf.cong_wf
        tx_cache := by rw [hc1eq]; exact hwf.tx_cache }
    set hi1 := min c1.incarnation.recv.edge.val
      (c1.incarnation.recv.next.val + ((lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val))
    have hhi_le_edge : hi1 ≤ c1.incarnation.recv.edge.val := Nat.min_le_left _ _
    have hhi_le_rm : hi1 ≤ c1.incarnation.recv.next.val + ((lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val) :=
      Nat.min_le_right _ _
    have hhi_u64' : hi1 ≤ U64.max := Nat.le_trans hhi_le_rm (open_hi_u64 hwf1)
    have htxt_step : ∃ c2 whole,
        (if takes && (seg.text > 0#usize) then do
           let i1 ← conn.Conn.receive_window bR bM eR eM c1
           if i1 > 0#u64 then do
             let (whole1, self3) ← arrive.Conn.take_text bR bM eR eM c1 seg bytes text_pos
             ok (self3, whole1)
           else ok (c1, false)
         else if takes then do
           let (b1, b2) ←
             if text_pos = c1.incarnation.recv.next then ok (c1.incarnation.ack_owed, true)
             else do
               let b3 ← arrive.has seg.flags arrive.FIN
               let b4 ← if b3 && (text_pos > c1.incarnation.recv.next) then ok true else ok c1.incarnation.ack_owed
               ok (b4, false)
           ok ({ c1 with incarnation.ack_owed := b1 }, b2)
         else ok (c1, true)) = ok (c2, whole) ∧
        c2 = { c1 with
          incarnation.ack_owed := c2.incarnation.ack_owed, changed := c2.changed, incarnation.cold_mask := c2.incarnation.cold_mask,
          incarnation.timers := c2.incarnation.timers, incarnation.recv_cold := c2.incarnation.recv_cold,
          incarnation.recv := { c1.incarnation.recv with next := c2.incarnation.recv.next, unacknowledged := c2.incarnation.recv.unacknowledged }, recv_buffer := c2.recv_buffer, early := c2.early } ∧
        RingWf lwB c2.recv_buffer ∧
        (lwB.view c2.recv_buffer.storage).length = (lwB.view c1.recv_buffer.storage).length ∧
        (lwE.view c2.early.rows).length = (lwE.view c1.early.rows).length ∧
        c1.incarnation.recv.next.val ≤ c2.incarnation.recv.next.val ∧
        c2.incarnation.recv.next.val ≤ c1.incarnation.recv.edge.val ∧
        RunsInv lwE c2.early c2.incarnation.recv.next.val
          (min c2.incarnation.recv.edge.val (c2.incarnation.recv.next.val + ((lwB.view c2.recv_buffer.storage).length - c2.recv_buffer.len.val))) ∧
        (c2.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        SackColdSync c2 ∧
        (c1.incarnation.ack_owed = true → c2.incarnation.ack_owed = true) ∧
        (c2.incarnation.timers.wake.val =
          min c2.incarnation.timers.retransmit.val
            (min c2.incarnation.timers.ack.val (min c2.incarnation.timers.time_wait.val (min c2.incarnation.timers.persist.val c2.incarnation.timers.idle.val))) ∨
         c2.incarnation.timers = c1.incarnation.timers) := by
      by_cases ht : (takes && (seg.text > 0#usize)) = true
      · simp only [ht, ↓reduceIte]
        obtain ⟨rw0, hrw0, -⟩ := receive_window_spec bR bM eR eM c1
        rw [hrw0, bind_ok]
        by_cases hrw_pos : rw0 > 0#u64
        · simp only [hrw_pos, ↓reduceIte]
          unfold arrive.Conn.take_text
          by_cases hgt : text_pos > c1.incarnation.recv.next
          · have hgtv : c1.incarnation.recv.next.val < text_pos.val := hgt
            simp only [hgt, ↓reduceIte]
            obtain ⟨c2, hc2, hc2eq, hwf2, hcap2, hlen2, hinv2, hcapE2, hdef2, hsync2⟩ :=
              arrive_hold_early_min_sync_spec lwB lwE c1 seg.at seg.text bytes text_pos c1.incarnation.recv.next.val hi1
                hwf1.wf_rx hwf1.early_inv hsync1 (Nat.le_of_lt hgtv) (Nat.le_of_lt hgtv)
                hseg (Nat.le_refl _) hhi_u64'
            simp only [hc2, bind_ok]
            have hhi2 : min c2.incarnation.recv.edge.val (c2.incarnation.recv.next.val + ((lwB.view c2.recv_buffer.storage).length - c2.recv_buffer.len.val)) = hi1 := by
              rw [hc2eq]; dsimp only; rw [hcap2, hlen2]
            refine ⟨c2, false, rfl, ?_, hwf2, hcap2, hcapE2, by rw [hc2eq], by rw [hc2eq]; exact hwf1.recv_nxt_edge,
              by rw [hhi2, hc2eq]; exact hinv2, hdef2, hsync2, fun _ => by rw [hc2eq], Or.inr (by rw [hc2eq])⟩
            rw [hc2eq]
          · have hle : text_pos.val ≤ c1.incarnation.recv.next.val := by have : ¬ c1.incarnation.recv.next.val < text_pos.val := hgt; omega
            simp only [hgt, ↓reduceIte]
            obtain ⟨diff, hdiff, hdiffv, -⟩ := ok_of_spec (UScalar.sub_spec (x := c1.incarnation.recv.next) (y := text_pos) hle)
            rw [hdiff, bind_ok, lift, bind_ok]
            set skip := UScalar.cast .Usize diff
            have hskipv : skip.val = c1.incarnation.recv.next.val - text_pos.val := by
              rw [cast_u64_usize diff (by rw [hdiffv, hc1eq]; exact hskip_bound'), hdiffv]
            by_cases hsk : skip >= seg.text
            · simp only [hsk, ↓reduceIte, bind_ok]
              exact ⟨{ c1 with incarnation.ack_owed := true }, decide (skip = seg.text), rfl, rfl,
                hwf1.wf_rx, rfl, rfl, Nat.le_refl _, hwf1.recv_nxt_edge, hwf1.early_inv,
                rfl, hsync1, fun _ => rfl, Or.inr rfl⟩
            · have hsk_lt : skip.val < seg.text.val := by have : ¬ seg.text.val ≤ skip.val := hsk; omega
              simp only [hsk, ↓reduceIte]
              obtain ⟨rwin, hrwin, hrwinv⟩ := receive_window_spec bR bM eR eM c1
              obtain ⟨off, hoff, hoffv, -⟩ := ok_of_spec (UScalar.sub_spec (x := seg.text) (y := skip) (by omega))
              obtain ⟨i2, hi2, hi2v⟩ := TcpEffect.min64_exists (UScalar.cast .U64 off) rwin
              obtain ⟨rm, hrm, hrmv⟩ := conn_room_spec eR eM lwB c1 hwf1.wf_rx
              obtain ⟨i4, hi4, hi4v⟩ := TcpEffect.min64_exists i2 rm
              have hcnt_le_rm : i4.val ≤ (lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val := by
                rw [hi4v, hrmv]; exact Nat.min_le_right _ _
              have hcnt_le_win : i4.val ≤ c1.incarnation.recv.edge.val - c1.incarnation.recv.next.val := by
                rw [hi4v, hi2v, hrwinv]; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
              have hcnt_le_off : i4.val ≤ off.val := by
                rw [hi4v, hi2v, cast_usize_u64]; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
              have hcnt_us : i4.val ≤ Usize.max := by have := hwf1.wf_rx.1; omega
              set count := UScalar.cast .Usize i4
              have hcntv : count.val = i4.val := cast_u64_usize i4 hcnt_us
              have hlen_le_us : bytes.length ≤ Usize.max := by
                have := (Slice.len bytes).hBounds; rw [Slice.len_val] at this
                rw [Usize.max_def]; simp only [Usize.numBits] at *; omega
              obtain ⟨from_, hfrom, hfromv⟩ := ok_of_spec
                (UScalar.add_spec (x := seg.at) (y := skip) (by rw [usize_max_eq]; omega))
              rw [hrwin, bind_ok, hoff, bind_ok, lift, bind_ok, hi2, bind_ok, hrm, bind_ok,
                hi4, bind_ok, lift, bind_ok, hfrom, bind_ok]
              obtain ⟨c_m, taken, hcm, hcmeq, hwf_m, hcap_m, hcapE_m, hge_m, hle_m, hinv_m, hdef_m, hsync_m, hack_m⟩ :=
                take_text_in_order_min_spec lwB lwE c1 seg bytes from_ count off hwf1 hno_fin
                  (by omega) (by omega) (by omega)
                  (fun hk => hnk (by
                    unfold TcpLayerArrive.KeptFin at hk ⊢
                    have hn : c1.incarnation.recv.next = c.incarnation.recv.next := by rw [hc1eq]
                    have he : c1.incarnation.recv.edge = c.incarnation.recv.edge := by rw [hc1eq]
                    rw [hn, he, hfin1] at hk; exact hk))
              dsimp only [count] at hcm
              simp only [hcm, bind_ok, uncurry_apply_pair]
              obtain ⟨c2, hc2, hc2eq, hack2, hrt2, htw2, hper2, hidle2, hwake2, -⟩ :=
                arrive_text_taken_spec bR bM eR eM { c_m with changed := true }
              simp only [hc2, bind_ok, uncurry_apply_pair]
              refine ⟨c2, decide (taken = off), rfl, ?_, by rw [hc2eq]; exact hwf_m, by rw [hc2eq]; exact hcap_m,
                by rw [hc2eq]; exact hcapE_m, by rw [hc2eq]; exact hge_m, by rw [hc2eq]; exact hle_m,
                by rw [hc2eq]; exact hinv_m, by rw [hc2eq]; exact hdef_m,
                fun hz => by rw [hc2eq] at hz ⊢; exact hsync_m hz,
                fun h => hack2 (hack_m h), ?_⟩
              · rw [hc2eq]; dsimp only; rw [hcmeq]
              · rcases hwake2 with hw | hw
                · exact Or.inl hw
                · right; rw [show c2.incarnation.timers = _ from hw, hcmeq]
        · simp only [hrw_pos, ↓reduceIte]
          exact ⟨c1, false, rfl, rfl, hwf1.wf_rx, rfl, rfl, Nat.le_refl _, hwf1.recv_nxt_edge,
            hwf1.early_inv, rfl, hsync1, fun h => h, Or.inr rfl⟩
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
        by_cases htk : takes = true
        · simp only [htk, ↓reduceIte]
          by_cases hpeq : text_pos = c1.incarnation.recv.next
          · simp only [hpeq, ↓reduceIte, bind_ok, uncurry_apply_pair]
            exact ⟨c1, true, rfl, rfl, hwf1.wf_rx, rfl, rfl, Nat.le_refl _, hwf1.recv_nxt_edge,
              hwf1.early_inv, rfl, hsync1, fun h => h, Or.inr rfl⟩
          · simp only [hpeq, ↓reduceIte, TcpLayerHas.has_eq, hno_fin, bne_self_eq_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
            exact ⟨c1, false, rfl, rfl, hwf1.wf_rx, rfl, rfl, Nat.le_refl _, hwf1.recv_nxt_edge,
              hwf1.early_inv, rfl, hsync1, fun h => h, Or.inr rfl⟩
        · simp only [htk, Bool.false_eq_true, ↓reduceIte]
          exact ⟨c1, true, rfl, rfl, hwf1.wf_rx, rfl, rfl, Nat.le_refl _, hwf1.recv_nxt_edge,
            hwf1.early_inv, rfl, hsync1, fun h => h, Or.inr rfl⟩
    obtain ⟨c2, whole, hc2, hc2eq, hwf2, hcap2, hcapE2, hge2, hle2, hinv2, hdef2, hsync2, hack2, hwake2⟩ := htxt_step
    rw [hc2, bind_ok, uncurry_apply_pair, TcpLayerHas.has_eq, bind_ok]
    simp only [hno_fin, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hc2_st : c2.incarnation.state = c.incarnation.state := by rw [hc2eq, hc1eq]
    have hc2_tx : c2.send_buffer = c.send_buffer := by rw [hc2eq, hc1eq]
    have hc2_sacked : c2.sacked = c.sacked := by rw [hc2eq, hc1eq]
    have hc2_rtt : c2.incarnation.rtt_config = c.incarnation.rtt_config ∧ c2.incarnation.rtt = c.incarnation.rtt := by rw [hc2eq, hc1eq]; exact ⟨rfl, rfl⟩
    have hc2_gen : c2.generation = c.generation ∧ c2.incarnation.ends = c.incarnation.ends ∧ c2.now = c.now := by
      rw [hc2eq, hc1eq]; exact ⟨rfl, rfl, rfl⟩
    by_cases hlim_c : c2.incarnation.recv.next >= seq.LIMIT
    · simp only [hlim_c, ↓reduceIte]
      obtain ⟨c3, hc3, hst3, -, hsack3, hrep3, hwf_tx3, hwf_rx3, htx3, hrx3, he3, hs3,
        hrtt_c3, hrtt_b3, hgen3, hends3, hnow3⟩ :=
        arrive_reset_sync_full_spec lwB lwE c2 (by rw [hc2_st]; exact open_ne_synr hwf.open_state)
          (by rw [hc2_tx]; exact hwf.wf_tx) hwf2
      exact ⟨c3, hc3, ⟨hwf_tx3, hwf_rx3, by rw [htx3, hc2_tx], by rw [hrx3, hcap2, hc1eq],
        by rw [he3, hcapE2, hc1eq], by rw [hs3, hc2_sacked], fun _ => hsack3,
        by rw [hrtt_c3, hc2_rtt.1]; exact hwf.rtt_cfg, by rw [hrtt_b3, hc2_rtt.2]; exact hwf.rtt_b,
        by rw [hgen3, hc2_gen.1], by rw [hends3, hc2_gen.2.1], fun _ => hrep3, Or.inl hst3⟩,
        by rw [hnow3, hc2_gen.2.2]⟩
    · have hlt_lim : c2.incarnation.recv.next.val < seq.LIMIT.val := by have : ¬ seq.LIMIT.val ≤ c2.incarnation.recv.next.val := hlim_c; omega
      simp only [hlim_c, ↓reduceIte]
      have hopen2 : OpenRowWf lwB lwE c2 :=
        { hwf1 with
          open_state := by rw [hc2eq]; exact hwf1.open_state
          wf_tx := by rw [hc2eq]; exact hwf1.wf_tx
          flight := by rw [hc2eq]; exact hwf1.flight
          wf_rx := hwf2
          sack_inv := by unfold SackBoardInv; rw [hc2eq]; exact hwf1.sack_inv
          sack_sync := hsync2
          early_inv := hinv2
          send_cycle := by rw [hc2eq]; exact hwf1.send_cycle
          send_iss_una := by rw [hc2eq]; exact hwf1.send_iss_una
          send_una_nxt := by rw [hc2eq]; exact hwf1.send_una_nxt
          send_nxt_max := by rw [hc2eq]; exact hwf1.send_nxt_max
          send_max_lim := by rw [hc2eq]; exact hwf1.send_max_lim
          send_span := by rw [hc2eq]; exact hwf1.send_span
          send_win := by rw [hc2eq]; exact hwf1.send_win
          send_max_win := by rw [hc2eq]; exact hwf1.send_max_win
          send_shift := by rw [hc2eq]; exact hwf1.send_shift
          recv_shift := by rw [hc2eq]; exact hwf1.recv_shift
          recv_cycle := by rw [hc2eq]; exact hwf1.recv_cycle
          recv_irs_nxt := by rw [hc2eq]; dsimp only; have := hwf1.recv_irs_nxt; omega
          recv_nxt_edge := by rw [hc2eq]; exact hle2
          recv_win := by rw [hc2eq]; dsimp only; have := hwf1.recv_win; omega
          recv_nxt_lim := hlt_lim
          rtt_cfg := by rw [hc2eq]; exact hwf1.rtt_cfg
          rtt_b := by rw [hc2eq]; exact hwf1.rtt_b
          cong_wf := by rw [hc2eq]; exact hwf1.cong_wf
          tx_cache := by rw [hc2eq]; exact hwf1.tx_cache }
      refine ⟨c2, rfl, ⟨by rw [hc2_tx]; exact hwf.wf_tx, hwf2, by rw [hc2_tx], by rw [hcap2, hc1eq],
        by rw [hcapE2, hc1eq], by rw [hc2_sacked], hsync2, hopen2.rtt_cfg, hopen2.rtt_b,
        hc2_gen.1, hc2_gen.2.1, fun h => by rw [hc2eq]; exact hrep1 h,
        Or.inr ⟨hopen2, by rw [hdef2, hdef1], fun h => hack2 (by rw [hc1eq]; exact h), ?_⟩⟩,
        hc2_gen.2.2⟩
      rcases hwake2 with hw | hw
      · exact Or.inl hw
      · exact Or.inr (by rw [hw, hc1eq])
  cases hst : c.incarnation.state with
  | Established | FinWait1 | FinWait2 | CloseWait =>
    rw [bind_ok, uncurry_apply_pair]; exact hbody _ _ hst.symm
  | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait =>
    exact absurd hwf.open_state (by simp [IsOpenDataState, hst])

#print axioms arrive_text_nofin_open_spec
end TcpLayerTopDataTake
