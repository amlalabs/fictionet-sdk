import FictionetLayerTcp.Groups.arrive_Conn_evict_highest_run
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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Core.ArriveNoteUrgentSpec
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveHoldEarlySpec
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Seq.Min64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataRuns
open TcpLayerTopDataArriveCore

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveText

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec)
open TcpLayerSackInv (RunsInv SliceRunsOk runsInv_to_sliceRunsOk sliceRunsOk_to_runsInv)

/-- The branch of `take_text` after the counts: the text is appended (no
early text held), or written over the held runs up to the kept FIN and joined
with the held text it reaches. `pre` is the row before a kept FIN is taken;
`fin` says whether the join took it (RCV.NXT then ends at the kept FIN inside
the window). -/
private theorem take_text_branch_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (from_ cnt offered : Usize) (lo : Nat)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early lo
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)))
    (hfrom_fit : from_.val + cnt.val ≤ bytes.length)
    (hcnt_rm : cnt.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hhi_u64 : c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) ≤ U64.max) :
    let hi := c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    ∃ (pre : conn.Conn B E) (taken : Usize) (fin : Bool),
      (fin = false →
        (if c.early.len = 0#usize then do
          let i5 ← from_ + cnt
          let s ← core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := from_, «end» := i5 }
          let (n, r) ← ring.Ring.write bR bM c.recv_buffer s
          let i6 ← lift (UScalar.cast .U64 n)
          let i7 ← c.recv.next + i6
          ok ({ c with incarnation.recv := { c.recv with next := i7 }, recv_buffer := r }, n)
        else do
          let i5 ← lift (UScalar.cast .U64 cnt)
          let i6 ← arrive.Conn.fin_room bR bM eR eM c
          let i7 ← seq.min64 i5 i6
          let count1 ← lift (UScalar.cast .Usize i7)
          let i8 ← from_ + count1
          let s ← core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := from_, «end» := i8 }
          let self2 ← arrive.Conn.write_uncovered bR bM eR eM c c.recv.next s
          let r ← ring.Ring.extend bR bM self2.recv_buffer count1
          let i9 ← lift (UScalar.cast .U64 count1)
          let i10 ← self2.recv.next + i9
          let b ← arrive.has seg.flags arrive.FIN
          let c' ←
            if (b && (count1 = offered)) && (i10 < self2.recv.edge)
            then ok { self2 with incarnation.recv := { self2.recv with next := i10 }, recv_buffer := r }
            else (arrive.Conn.join_early_held bR bM eR eM { self2 with incarnation.recv := { self2.recv with next := i10 }, recv_buffer := r })
          ok (c', count1)) = ok (pre, taken)) ∧
      (fin = true →
        (if c.early.len = 0#usize then do
          let i5 ← from_ + cnt
          let s ← core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := from_, «end» := i5 }
          let (n, r) ← ring.Ring.write bR bM c.recv_buffer s
          let i6 ← lift (UScalar.cast .U64 n)
          let i7 ← c.recv.next + i6
          ok ({ c with incarnation.recv := { c.recv with next := i7 }, recv_buffer := r }, n)
        else do
          let i5 ← lift (UScalar.cast .U64 cnt)
          let i6 ← arrive.Conn.fin_room bR bM eR eM c
          let i7 ← seq.min64 i5 i6
          let count1 ← lift (UScalar.cast .Usize i7)
          let i8 ← from_ + count1
          let s ← core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := from_, «end» := i8 }
          let self2 ← arrive.Conn.write_uncovered bR bM eR eM c c.recv.next s
          let r ← ring.Ring.extend bR bM self2.recv_buffer count1
          let i9 ← lift (UScalar.cast .U64 count1)
          let i10 ← self2.recv.next + i9
          let b ← arrive.has seg.flags arrive.FIN
          let c' ←
            if (b && (count1 = offered)) && (i10 < self2.recv.edge)
            then ok { self2 with incarnation.recv := { self2.recv with next := i10 }, recv_buffer := r }
            else (arrive.Conn.join_early_held bR bM eR eM { self2 with incarnation.recv := { self2.recv with next := i10 }, recv_buffer := r })
          ok (c', count1)) =
        (do
          let c2 ← arrive.Conn.arrive_fin bR bM eR eM pre
          ok (c2, taken))) ∧
      (fin = true → pre.recv.next = c.recv_cold.early_fin ∧ pre.recv.next < c.recv.edge) ∧
      (fin = true → ¬ c.early.len = 0#usize) ∧
      taken.val ≤ cnt.val ∧
      pre = { c with
        incarnation.ack_owed := pre.ack_owed
        incarnation.cold_mask := pre.cold_mask
        incarnation.recv := { c.recv with next := pre.recv.next }, recv_buffer := pre.recv_buffer, early := pre.early } ∧
      (c.ack_owed = true → pre.ack_owed = true) ∧
      RingWf lwB pre.recv_buffer ∧
      (lwB.view pre.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      pre.recv_buffer.start = c.recv_buffer.start ∧
      c.recv.next.val ≤ pre.recv.next.val ∧
      pre.recv.next.val + ((lwB.view pre.recv_buffer.storage).length - pre.recv_buffer.len.val) = hi ∧
      RunsInv lwE pre.early lo hi ∧
      (lwE.view pre.early.rows).length = (lwE.view c.early.rows).length ∧
      (pre.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  intro hi
  have hnb : Usize.numBits = UScalarTy.Usize.numBits := by simp [Usize.numBits, UScalarTy.numBits]
  have hbytes_le : bytes.length ≤ Usize.max := by
    have := (Slice.len bytes).hBounds
    rw [Slice.len_val] at this; rw [Usize.max_def, hnb]; omega
  by_cases hz : c.early.len = 0#usize
  · simp only [hz, ↓reduceIte]
    obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec
      (UScalar.add_spec (x := from_) (y := cnt) (by rw [usize_max_eq]; omega))
    obtain ⟨s, hs, hsv, hsl⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := from_, «end» := i5 } bytes
        (by change from_.val ≤ i5.val; rw [hi5v]; exact Nat.le_add_right _ _)
        (by dsimp only; omega))
    dsimp only at hsv hsl
    obtain ⟨taken, r1, hwr, hr1_wf, hr1_cap, htakv, hr1_st, hr1_len, -, -⟩ :=
      ring_write_spec lwB c.recv_buffer s hwf_buf
    have htak_eq : taken.val = cnt.val := by omega
    have htak64 : (UScalar.cast .U64 taken).val = taken.val := cast_usize_u64 taken
    obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
      (UScalar.add_spec (x := c.recv.next) (y := UScalar.cast .U64 taken) (by rw [u64_max_eq]; omega))
    simp only [hi5, Slice.index_SliceIndexRangeUsizeSliceInst, hs, hwr, hi7, lift, bind_ok, uncurry_apply_pair]
    have hhi_new : i7.val + ((lwB.view r1.storage).length - r1.len.val) = hi := by
      rw [hi7v, hr1_cap, hr1_len, htak64]; dsimp only [hi]; omega
    exact ⟨{ c with incarnation.recv := { c.recv with next := i7 }, recv_buffer := r1 }, taken, false, fun _ => rfl,
      fun hf => absurd hf (by simp), fun hf => absurd hf (by simp), fun hf => absurd hf (by simp), by omega, rfl,
      fun h => h, hr1_wf, hr1_cap, hr1_st, by show c.recv.next.val ≤ i7.val; omega, hhi_new, hinv_early, rfl, rfl⟩
  · simp only [hz, ↓reduceIte]
    obtain ⟨fr, hfr, hfrv⟩ := fin_room_spec bR bM eR eM c
    obtain ⟨m, hm⟩ : ∃ m, seq.min64 (UScalar.cast .U64 cnt) fr = ok m := by
      exact ⟨_, TcpEffect.min64_eq _ _⟩
    have hmv := TcpEffect.min64_val hm
    have hcnt64 : (UScalar.cast .U64 cnt).val = cnt.val := cast_usize_u64 cnt
    rw [hcnt64] at hmv
    have hm_le : m.val ≤ cnt.val := by rw [hmv]; exact Nat.min_le_left _ _
    have hm_us : m.val ≤ Usize.max := by have := cnt.hBounds; rw [Usize.max_def, hnb]; omega
    simp only [lift, bind_ok, hfr, hm]
    set act := UScalar.cast .Usize m with hact_def
    have hactv : act.val = m.val := cast_u64_usize m hm_us
    have hact_le : act.val ≤ cnt.val := by omega
    obtain ⟨i8, hi8, hi8v⟩ := ok_of_spec
      (UScalar.add_spec (x := from_) (y := act) (by rw [usize_max_eq]; omega))
    obtain ⟨s, hs, hsv, hsl⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := from_, «end» := i8 } bytes
        (by change from_.val ≤ i8.val; rw [hi8v]; exact Nat.le_add_right _ _)
        (by dsimp only; omega))
    dsimp only at hsv hsl
    obtain ⟨c1, hc1, hc1eq, hwf1, hcap1, hst1, hlen1, -⟩ :=
      arrive_write_uncovered_spec lwB lwE c c.recv.next s lo hi
        hwf_buf hinv_early (Nat.le_refl _) (by omega) (by omega)
    have hc1_nxt : c1.recv.next = c.recv.next := by rw [hc1eq]
    have hc1_early : c1.early = c.early := by rw [hc1eq]
    obtain ⟨r1, hr1, hr1_st_s, hr1_start, hr1_wf, hr1_len⟩ :=
      ring_extend_spec lwB c1.recv_buffer act hwf1
    have hact64 : (UScalar.cast .U64 act).val = act.val := cast_usize_u64 act
    obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
      (UScalar.add_spec (x := c1.recv.next) (y := UScalar.cast .U64 act) (by rw [u64_max_eq, hc1_nxt]; omega))
    set c1b := { c1 with incarnation.recv := { c1.recv with next := i7 }, recv_buffer := r1 }
    have hr1_cap : (lwB.view r1.storage).length = (lwB.view c.recv_buffer.storage).length := by
      rw [hr1_st_s]; exact hcap1
    have hi7_le_hi : i7.val ≤ hi := by
      dsimp only [hi]; rw [hi7v, hc1_nxt, hact64]; omega
    have hi7_room : hi - c1b.recv.next.val ≤ (lwB.view c1b.recv_buffer.storage).length - c1b.recv_buffer.len.val := by
      show hi - i7.val ≤ (lwB.view r1.storage).length - r1.len.val
      dsimp only [hi]; rw [hr1_cap, hr1_len, hlen1, hi7v, hc1_nxt, hact64]; omega
    obtain ⟨c2, hc2, hc2eq, hwf2, hst2_eq, hstart2, hinv2, hcapE2, hge2, hle2, hlen2, hdef2, -⟩ :=
      arrive_join_early_held_spec lwB lwE c1b lo hi hr1_wf
        (by show RunsInv lwE c1.early lo hi; rw [hc1_early]; exact hinv_early)
        (by show i7.val ≤ hi; exact hi7_le_hi) hi7_room
    have hc1b_cold : c1b.recv_cold.early_fin = c.recv_cold.early_fin := by
      show c1.recv_cold.early_fin = _; rw [hc1eq]
    have hc1b_edge : c1b.recv.edge = c.recv.edge := by show c1.recv.edge = _; rw [hc1eq]
    rw [hc1b_cold, hc1b_edge] at hc2
    simp only [hi8, Slice.index_SliceIndexRangeUsizeSliceInst, hs, hc1, hr1, hi7, TcpLayerHas.has_eq, lift, bind_ok]
    by_cases hfh : ((((seg.flags &&& arrive.FIN) != 0#u8) && decide (act = offered)) && decide (i7 < c1.recv.edge)) = true
    · simp only [hfh, ↓reduceIte, bind_ok]
      have hc1b_hi : i7.val + ((lwB.view r1.storage).length - r1.len.val) = hi := by
        dsimp only [hi]; rw [hr1_cap, hr1_len, hlen1, hi7v, hc1_nxt, hact64]; omega
      have hc1b_eq : c1b = { c with
          incarnation.ack_owed := c1b.ack_owed
          incarnation.cold_mask := c1b.cold_mask
          incarnation.recv := { c.recv with next := c1b.recv.next }, recv_buffer := c1b.recv_buffer, early := c1b.early } := by
        dsimp only [c1b]; rw [hc1eq]
      refine ⟨c1b, act, false, fun _ => rfl, fun hf => absurd hf (by simp),
        fun hf => absurd hf (by simp), fun hf => absurd hf (by simp), hact_le, hc1b_eq,
        fun h => by dsimp only [c1b]; rw [hc1eq]; exact h, hr1_wf, hr1_cap,
        hr1_start.trans hst1, by show c.recv.next.val ≤ i7.val; rw [hi7v, hc1_nxt]; omega,
        hc1b_hi, by show RunsInv lwE c1.early lo hi; rw [hc1_early]; exact hinv_early,
        by show (lwE.view c1.early.rows).length = _; rw [hc1_early],
        by show (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = _; rw [hc1eq]⟩
    · simp only [hfh, Bool.false_eq_true, ↓reduceIte, hc2]
      have hc2_cap : (lwB.view c2.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length := by
        rw [hst2_eq]; exact hr1_cap
      have hc2_hi : c2.recv.next.val + ((lwB.view c2.recv_buffer.storage).length - c2.recv_buffer.len.val) = hi := by
        have hwf2_len : c2.recv_buffer.len.val ≤ (lwB.view c2.recv_buffer.storage).length := hwf2.2.1
        have hc1b_len : c1b.recv_buffer.len = r1.len := rfl
        have hc1b_nxt : c1b.recv.next = i7 := rfl
        rw [hc2_cap] at hwf2_len ⊢
        rw [hlen2, hc1b_len, hc1b_nxt] at hwf2_len ⊢
        rw [hc1b_nxt] at hge2
        have hbase : i7.val + ((lwB.view c.recv_buffer.storage).length - r1.len.val) = hi := by
          dsimp only [hi]; rw [hi7v, hc1_nxt, hr1_len, hlen1, hact64]; omega
        omega
      have hc2_eq_c : c2 = { c with
          incarnation.ack_owed := c2.ack_owed
          incarnation.cold_mask := c2.cold_mask
          incarnation.recv := { c.recv with next := c2.recv.next }, recv_buffer := c2.recv_buffer, early := c2.early } := by
        have hc2_from_c1 : c2 = { c1 with
            incarnation.ack_owed := true
            incarnation.cold_mask := c2.cold_mask
            incarnation.recv := { c1.recv with next := c2.recv.next }, recv_buffer := c2.recv_buffer, early := c2.early } := by
          rw [hc2eq]
        exact conn_eq_compose_write_join c c1 c2 hc1eq hc2_from_c1
      by_cases hcond : c2.recv.next = c.recv_cold.early_fin ∧ c2.recv.next < c.recv.edge
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hc2
        refine ⟨c2, act, true, fun hf => absurd hf (by simp), fun _ => ?_,
          fun _ => hcond, fun _ => not_false, hact_le, hc2_eq_c, fun _ => by rw [hc2eq], hwf2, hc2_cap,
          by rw [hstart2]; exact hr1_start.trans hst1,
          by have : i7.val ≤ c2.recv.next.val := hge2; rw [hi7v, hc1_nxt] at this; omega,
          hc2_hi, hinv2, by rw [hcapE2]; show (lwE.view c1.early.rows).length = _; rw [hc1_early],
          by rw [hdef2]; show (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = _; rw [hc1eq]⟩
        show (do let c' ← arrive.Conn.join_early_held bR bM eR eM c1b; ok (c', act)) = _
        rw [hc2]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)] at hc2
        refine ⟨c2, act, false, fun _ => ?_, fun hf => absurd hf (by simp),
          fun hf => absurd hf (by simp), fun hf => absurd hf (by simp), hact_le, hc2_eq_c, fun _ => by rw [hc2eq], hwf2, hc2_cap,
          by rw [hstart2]; exact hr1_start.trans hst1,
          by have : i7.val ≤ c2.recv.next.val := hge2; rw [hi7v, hc1_nxt] at this; omega,
          hc2_hi, hinv2, by rw [hcapE2]; show (lwE.view c1.early.rows).length = _; rw [hc1_early],
          by rw [hdef2]; show (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = _; rw [hc1eq]⟩
        show (do let c' ← arrive.Conn.join_early_held bR bM eR eM c1b; ok (c', act)) = _
        rw [hc2, bind_tc_ok]

theorem arrive_take_text_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position : U64) (lo : Nat)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early lo
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)))
    (hlo : lo ≤ c.recv.next.val)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (hskip_bound : c.recv.next.val - position.val ≤ Usize.max)
    (hhi_u64 : c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) ≤ U64.max) :
    ∃ (whole : Bool) (fin : Bool) (pre : conn.Conn B E),
      (fin = false → ∃ c', arrive.Conn.take_text bR bM eR eM c seg bytes position = ok (whole, c') ∧
      c' = { c with
        incarnation.ack_owed := c'.ack_owed
        changed := c'.changed
        incarnation.cold_mask := c'.cold_mask
        incarnation.timers := c'.timers
        incarnation.recv_cold := c'.recv_cold
        incarnation.recv := { c.recv with next := c'.recv.next, unacknowledged := c'.recv.unacknowledged }, recv_buffer := c'.recv_buffer, early := c'.early } ∧
      RingWf lwB c'.recv_buffer ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      c'.recv_buffer.start = c.recv_buffer.start ∧
      c.recv.next.val ≤ c'.recv.next.val ∧
      c'.recv.next.val + ((lwB.view c'.recv_buffer.storage).length - c'.recv_buffer.len.val) =
        c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) ∧
      RunsInv lwE c'.early lo
        (c'.recv.next.val + ((lwB.view c'.recv_buffer.storage).length - c'.recv_buffer.len.val)) ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (c.ack_owed = true → c'.ack_owed = true) ∧
      c'.timers.retransmit = c.timers.retransmit ∧
      c'.timers.time_wait = c.timers.time_wait ∧
      c'.timers.persist = c.timers.persist ∧
      c'.timers.idle = c.timers.idle ∧
      (c'.timers.wake.val =
        min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))) ∨
       c'.timers = c.timers)) ∧
      (fin = true →
        pre.recv.next = c.recv_cold.early_fin ∧ pre.recv.next < c.recv.edge ∧ KeptFin c ∧
        pre = { c with
          incarnation.ack_owed := pre.ack_owed
          incarnation.cold_mask := pre.cold_mask
          incarnation.recv := { c.recv with next := pre.recv.next }, recv_buffer := pre.recv_buffer, early := pre.early } ∧
        RingWf lwB pre.recv_buffer ∧
        (lwB.view pre.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
        pre.recv_buffer.start = c.recv_buffer.start ∧
        pre.recv.next.val + ((lwB.view pre.recv_buffer.storage).length - pre.recv_buffer.len.val) =
          c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) ∧
        RunsInv lwE pre.early lo
          (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) ∧
        (lwE.view pre.early.rows).length = (lwE.view c.early.rows).length ∧
        (pre.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        arrive.Conn.take_text bR bM eR eM c seg bytes position =
          (do
            let f ← arrive.Conn.arrive_fin bR bM eR eM pre
            let c3 ← arrive.Conn.text_taken bR bM eR eM { f with changed := true }
            ok (whole, c3))) := by
  unfold arrive.Conn.take_text
  set hi := c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) with hhi_def
  by_cases hgt : position > c.recv.next
  · have hgtv : c.recv.next.val < position.val := hgt
    simp only [hgt, ↓reduceIte]
    obtain ⟨c1, hc1, hc1eq, hwf1, hcap1, hst1, hlen1, -, hinv1, hcapE1, hdef1⟩ :=
      arrive_hold_early_spec lwB lwE c seg.at seg.text bytes position lo hi
        hwf_buf hinv_early (by omega) (by omega) hseg (Nat.le_refl _) hhi_u64
    rw [hc1, bind_ok]
    have hhi_eq : c1.recv.next.val + ((lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val) = hi := by
      rw [hc1eq]; dsimp only; rw [hcap1, hlen1]
    refine ⟨false, false, c, fun _ => ⟨c1, rfl, ?_, hwf1, hcap1, hst1, ?_, hhi_eq, ?_, hcapE1, hdef1,
      fun _ => by rw [hc1eq], ?_, ?_, ?_, ?_, Or.inr (by rw [hc1eq])⟩, fun hf => absurd hf (by simp)⟩
    · rw [hc1eq]
    · rw [hc1eq]
    · rw [hhi_eq]; exact hinv1
    · rw [hc1eq]
    · rw [hc1eq]
    · rw [hc1eq]
    · rw [hc1eq]
  · have hle : position.val ≤ c.recv.next.val := by
      have : ¬ c.recv.next.val < position.val := hgt; omega
    simp only [hgt, ↓reduceIte]
    obtain ⟨diff, hdiff, hdiffv, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := c.recv.next) (y := position) hle)
    rw [hdiff, bind_ok]
    simp only [lift, bind_ok]
    set skip := UScalar.cast .Usize diff
    have hskipv : skip.val = c.recv.next.val - position.val := by
      rw [cast_u64_usize diff (by omega), hdiffv]
    by_cases hsk : skip >= seg.text
    · simp only [hsk, ↓reduceIte]
      exact ⟨decide (skip = seg.text), false, c, fun _ => ⟨{ c with incarnation.ack_owed := true }, rfl, rfl,
        hwf_buf, rfl, rfl, Nat.le_refl _, rfl, hinv_early, rfl, rfl, fun _ => rfl,
        rfl, rfl, rfl, rfl, Or.inr rfl⟩, fun hf => absurd hf (by simp)⟩
    · have hsk_lt : skip.val < seg.text.val := by
        have : ¬ seg.text.val ≤ skip.val := hsk; omega
      simp only [hsk, ↓reduceIte]
      obtain ⟨win, hwin, hwinv⟩ := receive_window_spec bR bM eR eM c
      obtain ⟨off, hoff, hoffv, -⟩ := ok_of_spec
        (UScalar.sub_spec (x := seg.text) (y := skip) (by omega))
      obtain ⟨i2, hi2, hi2v⟩ := TcpEffect.min64_exists (UScalar.cast .U64 off) win
      obtain ⟨rm, hrm, hrmv⟩ := conn_room_spec eR eM lwB c hwf_buf
      obtain ⟨i4, hi4, hi4v⟩ := TcpEffect.min64_exists i2 rm
      have hoff64 : (UScalar.cast .U64 off).val = off.val := cast_usize_u64 off
      have hi4_le_off : i4.val ≤ off.val := by
        calc i4.val = min i2.val rm.val := hi4v
          _ ≤ i2.val := Nat.min_le_left _ _
          _ = min (UScalar.cast .U64 off).val win.val := hi2v
          _ ≤ off.val := by rw [hoff64]; exact Nat.min_le_left _ _
      have hi4_le_rm : i4.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
        rw [hi4v, hrmv]; exact Nat.min_le_right _ _
      have hi4_us : i4.val ≤ Usize.max := by have := hwf_buf.1; omega
      set cnt := UScalar.cast .Usize i4
      have hcntv : cnt.val = i4.val := cast_u64_usize i4 hi4_us
      have hnb : Usize.numBits = UScalarTy.Usize.numBits := by simp [Usize.numBits, UScalarTy.numBits]
      have hbytes_le : bytes.length ≤ Usize.max := by
        have := (Slice.len bytes).hBounds
        rw [Slice.len_val] at this; rw [Usize.max_def, hnb]; omega
      obtain ⟨from_, hfrom, hfromv⟩ := ok_of_spec
        (UScalar.add_spec (x := seg.at) (y := skip) (by rw [usize_max_eq]; omega))
      obtain ⟨c2, taken, fin, hbr_f, hbr_t, hfinc, hfinz, -, hc2eq, hack2, hwf2, hcap2, hstart2, hge2, hhi2, hinv2, hcapE2, hdef2⟩ :=
        take_text_branch_spec lwB lwE c seg bytes from_ cnt off lo hwf_buf hinv_early
          (by omega) (by omega) hhi_u64
      simp only [hwin, hoff, hi2, hrm, hi4, hfrom, lift, bind_ok]
      cases fin
      case true =>
        have hbr := hbr_t rfl
        have hz := hfinz rfl
        dsimp only [cnt] at hbr
        simp only [hz, ↓reduceIte, lift, bind_ok, bind_tc_ok] at hbr ⊢
        obtain ⟨hpre_fin, hpre_edge⟩ := hfinc rfl
        refine ⟨decide (taken = off), true, c2, fun hf => absurd hf (by simp), fun _ =>
          ⟨hpre_fin, hpre_edge, ?_, hc2eq, hwf2, hcap2, hstart2, hhi2, hinv2, hcapE2, hdef2, ?_⟩⟩
        · have h1 : c.recv.next.val ≤ c.recv_cold.early_fin.val := by
            rw [← hpre_fin]; exact hge2
          have h2 : c.recv_cold.early_fin.val < c.recv.edge.val := by
            have : c2.recv.next.val < c.recv.edge.val := hpre_edge
            rw [hpre_fin] at this; exact this
          exact ⟨h1, h2⟩
        · simp only [hbr, bind_tc_eq, Std.bind_assoc, bind_ok]
          rfl
      have hbr := hbr_f rfl
      dsimp only [cnt] at hbr
      try simp only [lift, bind_ok, bind_tc_ok] at hbr
      obtain ⟨c3, hc3, hc3eq, hack3, hrt3, htw3, hper3, hidle3, hwake3, -⟩ :=
        arrive_text_taken_spec bR bM eR eM { c2 with changed := true }
      refine ⟨decide (taken = off), false, c2, fun _ => ?_, fun hf => absurd hf (by simp)⟩
      simp only [hbr, hc3, bind_ok, uncurry_apply_pair]
      have hc3_cap : (lwB.view c3.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length := by
        rw [hc3eq]; exact hcap2
      have hc3_hi : c3.recv.next.val + ((lwB.view c3.recv_buffer.storage).length - c3.recv_buffer.len.val) = hi := by
        have hlen3 : c3.recv_buffer.len = c2.recv_buffer.len := by rw [hc3eq]
        have hnxt3 : c3.recv.next = c2.recv.next := by rw [hc3eq]
        rw [hcap2] at hhi2
        rw [hc3_cap, hlen3, hnxt3, hhi_def]; exact hhi2
      have hc3_conn : c3 = { c with
          incarnation.ack_owed := c3.ack_owed
          changed := c3.changed
          incarnation.cold_mask := c3.cold_mask
          incarnation.timers := c3.timers
          incarnation.recv_cold := c3.recv_cold
          incarnation.recv := { c.recv with next := c3.recv.next, unacknowledged := c3.recv.unacknowledged }, recv_buffer := c3.recv_buffer, early := c3.early } := by
        have h1 : ∀ (x y z : conn.Conn B E),
            z = { y with
              incarnation.ack_owed := z.ack_owed
              changed := z.changed
              incarnation.timers := z.timers
              incarnation.recv := { y.recv with unacknowledged := z.recv.unacknowledged } } →
            y = { x with
              incarnation.ack_owed := y.ack_owed
              incarnation.cold_mask := y.cold_mask
              incarnation.recv := { x.recv with next := y.recv.next }, recv_buffer := y.recv_buffer, early := y.early } →
            z = { x with
              incarnation.ack_owed := z.ack_owed
              changed := z.changed
              incarnation.cold_mask := z.cold_mask
              incarnation.timers := z.timers
              incarnation.recv_cold := z.recv_cold
              incarnation.recv := { x.recv with next := z.recv.next, unacknowledged := z.recv.unacknowledged }, recv_buffer := z.recv_buffer, early := z.early } := by
          intro x y z hz hy
          rw [hz, hy]
        have hz : c3 = { c2 with
            incarnation.ack_owed := c3.ack_owed
            changed := c3.changed
            incarnation.timers := c3.timers
            incarnation.recv := { c2.recv with unacknowledged := c3.recv.unacknowledged } } := by
          rw [hc3eq]
        have hy : c2 = { c with
            incarnation.ack_owed := c2.ack_owed
            incarnation.cold_mask := c2.cold_mask
            incarnation.recv := { c.recv with next := c2.recv.next }, recv_buffer := c2.recv_buffer, early := c2.early } := by
          rw [hc2eq]
        exact h1 c c2 c3 hz hy
      refine ⟨c3, rfl, hc3_conn, ?_, hc3_cap, ?_, ?_, hc3_hi, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [hc3eq]; exact hwf2
      · rw [hc3eq]; exact hstart2
      · rw [hc3eq]; exact hge2
      · rw [hc3_hi, hc3eq]; exact hinv2
      · rw [hc3eq]; exact hcapE2
      · rw [hc3eq]; exact hdef2
      · intro ha; exact hack3 (hack2 ha)
      · rw [hrt3, hc2eq]
      · rw [htw3, hc2eq]
      · rw [hper3, hc2eq]
      · rw [hidle3, hc2eq]
      · rcases hwake3 with hw | hw
        · exact Or.inl hw
        · right; rw [hw, hc2eq]

/-- In-order text may finish a FIN retained by a previous receive. This
completes the exact native continuation in both cases of the assembly spec. -/
theorem take_text_returns_with_held_fin {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position : U64)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (edge : c.recv.edge.val < seq.LIMIT.val)
    (ring : RingWf lwB c.recv_buffer)
    (early : RunsInv lwE c.early c.recv.next.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)))
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (skip : c.recv.next.val - position.val ≤ Usize.max)
    (capacity : c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) ≤ U64.max) :
    ∃ whole next, arrive.Conn.take_text bR bM eR eM c seg bytes position = ok (whole, next) ∧
      next.state ≠ .SynReceived ∧ next.recv.edge = c.recv.edge ∧
      next.early.len.val ≤ (lwE.view next.early.rows).length := by
  obtain ⟨whole, fin, pre, plain, kept⟩ :=
    arrive_take_text_spec lwB lwE c seg bytes position c.recv.next.val ring early
      (Nat.le_refl _) fit skip capacity
  have hnstate : c.state ≠ .SynReceived := by rcases state with h | h | h <;> simp [h]
  cases fin
  · obtain ⟨next, run, frame, _, _, _, _, _, runs, _⟩ := plain rfl
    exact ⟨whole, next, run, by rw [frame]; exact hnstate, by rw [frame], runs.len_le⟩
  · obtain ⟨_, inside, _, frame, _, _, _, _, runs, _, _, run⟩ := kept rfl
    have preState : pre.state = c.state := by rw [frame]
    have preEdge : pre.recv.edge = c.recv.edge := by rw [frame]
    have preNotTw : pre.state ≠ .TimeWait := by
      rw [preState]
      rcases state with h | h | h <;> simp [h]
    have before : pre.recv.next.val < seq.LIMIT.val := Nat.lt_trans inside edge
    obtain ⟨after, afterRun, duplicate, finShape⟩ :=
      TcpLayerTopCloseArriveSpec.arrive_fin_spec bR bM eR eM pre before
    obtain ⟨next, textRun, textShape, _⟩ :=
      TcpLayerTopDataArriveCore.arrive_text_taken_spec bR bM eR eM { after with changed := true }
    have ⟨_, afterEdge⟩ := TcpLayerArrive.arrive_fin_fin_edge bR bM eR eM pre after afterRun
    have ⟨_, afterState⟩ := TcpLayerArrive.arrive_fin_next bR bM eR eM pre after afterRun
    refine ⟨whole, next, by rw [run, afterRun, bind_ok, textRun, bind_ok], ?_, ?_, ?_⟩
    · rw [textShape]
      exact afterState (show pre.state ≠ .SynReceived by rwa [preState])
    · rw [textShape]
      exact afterEdge.trans preEdge
    · rw [textShape]
      change after.early.len.val ≤ (lwE.view after.early.rows).length
      cases already : pre.recv.fin with
      | true =>
        rw [(duplicate already).2 preNotTw]
        exact runs.len_le
      | false =>
        have empty : after.early.len = 0#usize := by
          obtain ⟨_, _, _, _, _, established, first, second, _⟩ := finShape already
          rcases state with h | h | h
          · have shape := established (preState.trans h)
            cases idle : pre.idle
            · rw [shape.1 idle]
            · obtain ⟨_, _, same, _⟩ := shape.2 idle
              rw [same]
          · have shape := first (preState.trans h)
            cases sent : pre.send.fin
            · have shape := shape.1 (Or.inl sent)
              cases idle : pre.idle
              · rw [shape.1 idle]
              · obtain ⟨_, _, same, _⟩ := shape.2 idle
                rw [same]
            · have shape := shape.1 (Or.inr sent)
              cases idle : pre.idle
              · rw [shape.1 idle]
              · obtain ⟨_, _, same, _⟩ := shape.2 idle
                rw [same]
            · rename_i at_
              by_cases acked : pre.send.una.val > at_.val
              · obtain ⟨_, same, _⟩ := (shape.2 at_ sent).1 acked
                rw [same]
              · have shape := (shape.2 at_ sent).2 acked
                cases idle : pre.idle
                · rw [shape.1 idle]
                · obtain ⟨_, _, same, _⟩ := shape.2 idle
                  rw [same]
          · obtain ⟨_, same, _⟩ := second (preState.trans h)
            rw [same]
        rw [empty]
        exact Nat.zero_le _

/-- The native text handler returns on an open receive row, including when
the current segment fills the gap before an already queued FIN. -/
theorem arrive_text_returns_with_held_fin {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (notSyn : c.state ≠ .SynReceived) (edge : c.recv.edge.val < seq.LIMIT.val)
    (ring : RingWf lwB c.recv_buffer)
    (early : RunsInv lwE c.early c.recv.next.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)))
    (nextLe : c.recv.next.val ≤ c.recv.edge.val)
    (fit : seg.at.val + seg.text.val ≤ bytes.length) (text : seg.text.val < 65536) :
    ∃ final, arrive.Conn.arrive_text bR bM eR eM c seg bytes = ok final := by
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have nextBounded : c.recv.next.val < 2 ^ 62 := by rw [← limit]; exact nextLe.trans_lt edge
  let takes : Bool := match c.incarnation.state with
    | .Established | .FinWait1 | .FinWait2 => true
    | _ => false
  have receiving : takes = true → c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 := by
    unfold takes
    cases h : c.incarnation.state <;> simp [show c.state = _ from h]
  have sizeBound := ring.1
  have countBound := ring.2.1
  have size64 := usize_max_le_u64_max
  have max64 : UScalar.max .U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have max64' : U64.max = 18446744073709551615 := u64_max_eq ▸ max64
  obtain ⟨pos, liftRun, posValue⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq nextBounded)
  have posHigh : pos.val ≤ c.recv.next.val + 2 ^ 31 := by
    rw [posValue]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  let syn := core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)
  have synBound : syn.val ≤ 1 := by
    dsimp only [syn]
    cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  obtain ⟨position, positionRun, positionValue⟩ := ok_of_spec
    (UScalar.add_spec (x := pos) (y := syn) (by rw [max64]; omega))
  have skip : c.recv.next.val - position.val ≤ Usize.max := by
    rw [positionValue, posValue, Usize.max_def]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    rcases System.Platform.numBits_eq with h | h <;>
      simp only [Usize.numBits, UScalarTy.Usize_numBits_eq, h] <;> split <;> omega
  obtain ⟨urgent, urgentRun, urgentFrame⟩ :
      ∃ urgent,
        (if (((seg.flags &&& arrive.URG) != 0#u8) && takes) && !c.recv.fin then
          arrive.Conn.note_urgent bR bM eR eM c seg c.recv.next else ok c) = ok urgent ∧
        urgent = { c with
          incarnation.recv := { c.recv with urgent := urgent.recv.urgent }
          reports := urgent.reports
          incarnation.recv_cold := urgent.recv_cold
          incarnation.cold_mask := urgent.cold_mask } := by
    split
    · obtain ⟨urgent, run, frame, _⟩ := arrive_note_urgent_spec bR bM eR eM c seg c.recv.next
        (countBound.trans sizeBound) nextBounded
      exact ⟨urgent, run, frame⟩
    · exact ⟨c, rfl, rfl⟩
  have urgentState : urgent.state = c.state := by rw [urgentFrame]
  have urgentBase : urgent.recv.next = c.recv.next := by rw [urgentFrame]
  have urgentEdge : urgent.recv.edge = c.recv.edge := by rw [urgentFrame]
  have urgentRuns : urgent.early = c.early := by rw [urgentFrame]
  have urgentBuffer : urgent.recv_buffer = c.recv_buffer := by rw [urgentFrame]
  obtain ⟨next, whole, textRun, postState, postEdge, postRuns⟩ :
      ∃ next whole,
        (if takes && (seg.text > 0#usize) then do
          let window ← conn.Conn.receive_window bR bM eR eM urgent
          if window > 0#u64 then do
            let (whole, next) ← arrive.Conn.take_text bR bM eR eM urgent seg bytes position
            ok (next, whole)
          else ok (urgent, false)
        else if takes then do
          let (owed, whole) ← if position = urgent.recv.next then ok (urgent.ack_owed, true)
            else do
              let hasFin ← arrive.has seg.flags arrive.FIN
              let owed ← if hasFin && (position > urgent.recv.next) then ok true else ok urgent.ack_owed
              ok (owed, false)
          ok ({ urgent with incarnation.ack_owed := owed }, whole)
        else ok (urgent, true)) = ok (next, whole) ∧
        next.state ≠ .SynReceived ∧ next.recv.edge = c.recv.edge ∧
        next.early.len.val ≤ (lwE.view next.early.rows).length := by
    have quiet : urgent.state ≠ .SynReceived := by rwa [urgentState]
    have runsLen : urgent.early.len.val ≤ (lwE.view urgent.early.rows).length := by
      rw [urgentRuns]; exact early.len_le
    by_cases haveText : takes && (seg.text > 0#usize)
    · have haveReceive := haveText
      simp only [Bool.and_eq_true] at haveReceive
      have receive := receiving haveReceive.1
      obtain ⟨window, windowRun, _⟩ := TcpLayerArrive.receive_window_eq bR bM eR eM urgent
      by_cases room : window > 0#u64
      · obtain ⟨whole, next, run, postState, postEdge, postRuns⟩ :=
          take_text_returns_with_held_fin lwB lwE urgent seg bytes position
            (by rwa [urgentState]) (by rwa [urgentEdge])
            (by rwa [urgentBuffer]) (by rwa [urgentRuns, urgentBase, urgentBuffer]) fit
            (by rwa [urgentBase]) (by rw [urgentBase, urgentBuffer, max64']; omega)
        exact ⟨next, whole, by simp only [haveText, ↓reduceIte, windowRun, bind_ok, room, run,
          uncurry_apply_pair], postState, postEdge.trans urgentEdge, postRuns⟩
      · exact ⟨urgent, false, by simp only [haveText, ↓reduceIte, windowRun, bind_ok, room],
          quiet, urgentEdge, runsLen⟩
    · simp only [haveText, ↓reduceIte]
      by_cases receives : takes = true
      · by_cases same : position = urgent.recv.next
        · exact ⟨{ urgent with incarnation.ack_owed := urgent.ack_owed }, true,
            by simp only [receives, Bool.false_eq_true, ↓reduceIte, same, bind_ok, uncurry_apply_pair],
            quiet, urgentEdge, runsLen⟩
        · by_cases owes : ((seg.flags &&& arrive.FIN) != 0#u8) && (position > urgent.recv.next)
          · exact ⟨{ urgent with incarnation.ack_owed := true }, false,
              by simp only [receives, Bool.false_eq_true, ↓reduceIte, same, TcpLayerHas.has_eq,
                bind_ok, uncurry_apply_pair, owes], quiet, urgentEdge, runsLen⟩
          · exact ⟨{ urgent with incarnation.ack_owed := urgent.ack_owed }, false,
              by simp only [receives, Bool.false_eq_true, ↓reduceIte, same, TcpLayerHas.has_eq,
                bind_ok, uncurry_apply_pair, owes], quiet, urgentEdge, runsLen⟩
      · exact ⟨urgent, true, by simp only [receives, Bool.false_eq_true, ↓reduceIte],
          quiet, urgentEdge, runsLen⟩
  obtain ⟨after, finRun, afterState⟩ :
      ∃ after,
        (if ((seg.flags &&& arrive.FIN) != 0#u8) && whole then
          if next.recv.fin || (next.recv.next < next.recv.edge) then
            arrive.Conn.arrive_fin bR bM eR eM next
          else ok { next with incarnation.ack_owed := true }
        else if ((seg.flags &&& arrive.FIN) != 0#u8) && takes then do
          let end_ ← position + UScalar.cast .U64 seg.text
          arrive.Conn.hold_fin bR bM eR eM next end_
        else ok next) = ok after ∧ after.state ≠ .SynReceived := by
    by_cases incoming : ((seg.flags &&& arrive.FIN) != 0#u8) && whole
    · by_cases room : next.recv.fin || (next.recv.next < next.recv.edge)
      · obtain ⟨after, run⟩ : ∃ after, arrive.Conn.arrive_fin bR bM eR eM next = ok after := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at room
          rcases room with repeatFin | inside
          · exact arrive_fin_already_received bR bM eR eM next repeatFin
          · have bounded : next.recv.next.val < seq.LIMIT.val :=
              (show next.recv.next.val < next.recv.edge.val from inside).trans (by rwa [postEdge])
            obtain ⟨after, run, _⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec bR bM eR eM next bounded
            exact ⟨after, run⟩
        exact ⟨after, by simp only [incoming, room, ↓reduceIte, run],
          (TcpLayerArrive.arrive_fin_next bR bM eR eM next after run).2 postState⟩
      · exact ⟨{ next with incarnation.ack_owed := true },
          by simp only [incoming, room, Bool.false_eq_true, ↓reduceIte], postState⟩
    · by_cases hasFin : ((seg.flags &&& arrive.FIN) != 0#u8) && takes
      · have castText : (UScalar.cast .U64 seg.text).val = seg.text.val := cast_usize_u64 _
        obtain ⟨end_, endRun, _⟩ := ok_of_spec
          (UScalar.add_spec (x := position) (y := UScalar.cast .U64 seg.text) (by rw [max64, castText]; omega))
        obtain ⟨after, run, same⟩ := hold_fin_returns bR bM lwE next end_ postRuns
        exact ⟨after, by simp only [incoming, hasFin, Bool.false_eq_true, ↓reduceIte, endRun, bind_ok, run],
          by rwa [same]⟩
      · exact ⟨next, by simp only [incoming, hasFin, Bool.false_eq_true, ↓reduceIte], postState⟩
  have run : arrive.Conn.arrive_text bR bM eR eM c seg bytes =
      (if after.recv.next >= seq.LIMIT then arrive.Conn.reset bR bM eR eM after else ok after) := by
    unfold arrive.Conn.arrive_text
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.incarnation.state, takes))).trans ?_
    · dsimp only [takes]
      cases c.incarnation.state <;> rfl
    have eta : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := by cases c; rfl
    dsimp only [syn] at positionRun
    simp only [bind_ok, uncurry_apply_pair, liftRun, TcpLayerHas.has_eq, lift, positionRun, eta]
    refine (congrArg (fun x => Std.bind x _) urgentRun).trans ?_
    simp only [bind_ok]
    refine (congrArg (fun x => Std.bind x _) (by simpa only [TcpLayerHas.has_eq, bind_ok] using textRun)).trans ?_
    simp only [bind_ok, uncurry_apply_pair]
    refine (congrArg (fun x => Std.bind x _) (by simpa only [lift, bind_ok] using finRun)).trans ?_
    rw [bind_ok]
  rw [run]
  split
  · obtain ⟨mask, resetRun, _⟩ := TcpLayerTopCloseArriveSyncSpec.reset_sync_spec bR bM eR eM after afterState
    exact ⟨_, resetRun⟩
  · exact ⟨_, rfl⟩

#print axioms arrive_text_returns_with_held_fin
#print axioms take_text_returns_with_held_fin

#print axioms arrive_take_text_spec

end TcpLayerTopDataArriveText
