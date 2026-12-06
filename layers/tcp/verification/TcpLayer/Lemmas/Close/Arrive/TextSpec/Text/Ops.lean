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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Helpers
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Assemble.Reached
import TcpLayer.Effect.Assemble.Remove
import TcpLayer.Effect.Assemble.RunsReached

/-! # TcpLayerTopCloseArriveTextSpec: note_urgent, record_sack_recent, text_taken and runs_reached total specs -/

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

/-! ## 2. `note_urgent`, `record_sack_recent`, `text_taken`, `runs_reached`, `join_early_held` -/

section ConnText

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem note_urgent_total_spec (c : conn.Conn B E) (seg : arrive.Seg) (base : U64)
    (hbase_lim : base.val < seq.LIMIT.val) (hbuf_lt : c.recv_buffer.len.val < 2 ^ 64 - 1)
    (hcms : ColdMaskSound c) :
    ∃ (cm : U8) (up_new : U64) (reps : conn.Reports) (rcold : conn.RecvCold),
      arrive.Conn.note_urgent iR iM eR eM c seg base =
        ok { c with
          incarnation.cold_mask := cm, incarnation.recv := { c.recv with urgent := up_new },
          reports := reps, incarnation.recv_cold := rcold } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
          incarnation.cold_mask := cm, incarnation.recv := { c.recv with urgent := up_new },
          reports := reps, incarnation.recv_cold := rcold } ∧
      reps.close = c.reports.close ∧ reps.icmp = c.reports.icmp ∧
      reps.r1 = c.reports.r1 ∧
      rcold.consumed.val = c.recv.next.val - (c.recv_buffer.len.val + if c.recv.fin then 1 else 0) ∧
      rcold.ts_recent_at = c.recv_cold.ts_recent_at ∧
      rcold.sack_recent = c.recv_cold.sack_recent ∧
      rcold.sack_recent_len = c.recv_cold.sack_recent_len ∧
      rcold.early_last = c.recv_cold.early_last := by
  unfold arrive.Conn.note_urgent
  have hlen_u64 : (UScalar.cast .U64 c.recv_buffer.len).val = c.recv_buffer.len.val := cast_u64_usize _
  have hfin_u64 : (UScalar.cast_fromBool .U64 c.recv.fin).val = if c.recv.fin then 1 else 0 := by
    cases c.recv.fin <;> rfl
  obtain ⟨held, hheld, hheldv⟩ := add_ok (UScalar.cast .U64 c.recv_buffer.len) (UScalar.cast_fromBool .U64 c.recv.fin)
    (by rw [u64_max_eq, hlen_u64, hfin_u64]; split <;> omega)
  obtain ⟨i2, hi2, hi2v⟩ := seq_sub0_spec c.recv.next held
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  obtain ⟨up, hup, _⟩ := ok_of_spec
    (lift_seq_spec base (core.num.U32.wrapping_add seg.seq (UScalar.cast .U32 seg.urgent)) (by omega))
  set i5 : U64 := if up > c.recv.urgent then up else c.recv.urgent
  have hi5_ok : (if up > c.recv.urgent then ok up else ok c.recv.urgent) = ok i5 := by
    dsimp only [i5]; split <;> rfl
  have hi5_ge : up.val ≤ i5.val := by
    dsimp only [i5]; split
    · exact Nat.le_refl _
    · rename_i h; have : ¬ (c.recv.urgent.val < up.val) := h; omega
  have hcons_eq : i2.val = c.recv.next.val - (c.recv_buffer.len.val + if c.recv.fin then 1 else 0) := by omega
  by_cases hgt : up > i2
  · have hgtv : i2.val < up.val := hgt
    by_cases hsig : (¬ c.recv_cold.urgent_signaled) || (up > c.recv.urgent)
    · obtain ⟨i6, hi6, _⟩ := sub_ok i5 i2 (by omega)
      let c1 : conn.Conn B E := { c with
        incarnation.recv := { c.recv with urgent := i5 },
        reports := { c.reports with urgent := true, urgent_remaining := i6, pending := true },
        incarnation.recv_cold := { c.recv_cold with consumed := i2, urgent_signaled := true } }
      obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM c1
      refine ⟨cm, i5, c1.reports, c1.recv_cold, ?_, hdef, hsound, rfl, rfl, rfl,
        hcons_eq, rfl, rfl, rfl, rfl⟩
      simp only [lift, bind_ok, hheld, hi2, hup, hi5_ok, hgt, ↓reduceIte, hsig, hi6, hcm, c1]
    · have hcms' : ColdMaskSound { c with
          incarnation.recv := { c.recv with urgent := i5 },
          incarnation.recv_cold := { c.recv_cold with consumed := i2 } } := by
        constructor
        · intro htx; exact hcms.1 (by unfold coldTx at htx ⊢; exact htx)
        · intro hrx; exact hcms.2 (by unfold coldRx at hrx ⊢; exact hrx)
      refine ⟨c.cold_mask, i5, c.reports, { c.recv_cold with consumed := i2 }, ?_, rfl, hcms',
        rfl, rfl, rfl, hcons_eq, rfl, rfl, rfl, rfl⟩
      simp only [lift, bind_ok, hheld, hi2, hup, hi5_ok, hgt, ↓reduceIte, hsig, Bool.false_eq_true]
  · have hcms' : ColdMaskSound { c with
        incarnation.recv := { c.recv with urgent := i5 },
        incarnation.recv_cold := { c.recv_cold with consumed := i2 } } := by
      constructor
      · intro htx; exact hcms.1 (by unfold coldTx at htx ⊢; exact htx)
      · intro hrx; exact hcms.2 (by unfold coldRx at hrx ⊢; exact hrx)
    refine ⟨c.cold_mask, i5, c.reports, { c.recv_cold with consumed := i2 }, ?_, rfl, hcms',
      rfl, rfl, rfl, hcons_eq, rfl, rfl, rfl, rfl⟩
    simp only [lift, bind_ok, hheld, hi2, hup, hi5_ok, hgt, Bool.false_eq_true, ↓reduceIte]

private theorem record_sack_recent_loop_total (a : Array U64 4#usize) (start end_ : U64) (len : Usize) :
    ∀ fuel (next : Array U64 4#usize) (out i : Usize),
      4 - i.val ≤ fuel → out.val ≤ 4 →
      ∃ (next' : Array U64 4#usize) (out' : Usize),
        arrive.Conn.record_sack_recent_loop a start end_ next out i len = ok (next', out') ∧
        out'.val ≤ 4 := by
  intro fuel
  induction fuel with
  | zero =>
    intro next out i hfuel hout
    rw [arrive.Conn.record_sack_recent_loop]
    have hnot : ¬ (((i < len) && (i < 4#usize)) && (out < 4#usize)) := by
      intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have : i.val < 4 := h.1.2; omega
    exact ⟨next, out, by simp only [hnot, Bool.false_eq_true, ↓reduceIte], hout⟩
  | succ k ih =>
    intro next out i hfuel hout
    rw [arrive.Conn.record_sack_recent_loop]
    by_cases hcond : ((i < len) && (i < 4#usize)) && (out < 4#usize)
    · have hc := hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hi4 : i.val < 4 := hc.1.2
      have ho4 : out.val < 4 := hc.2
      have h1u := one_usize_val
      have husize : 4 ≤ UScalar.max UScalarTy.Usize := by
        rw [UScalar.max_def]; rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      obtain ⟨old, hidx, _⟩ := ok_of_spec (Array.index_usize_spec a i (by simp; omega))
      obtain ⟨i1, hi1, hi1v⟩ := add_ok i 1#usize (by omega)
      simp only [hcond, ↓reduceIte, hidx, bind_ok]
      by_cases hin : (start <= old) && (old < end_)
      · obtain ⟨n', o', hrec, ho'⟩ := ih next out i1 (by omega) hout
        exact ⟨n', o', by simp only [hin, ↓reduceIte, bind_ok, uncurry_apply_pair, hi1, hrec], ho'⟩
      · obtain ⟨a1, ha1, _⟩ := ok_of_spec (Array.update_spec next out old (by simp; omega))
        obtain ⟨out2, hout2, hout2v⟩ := add_ok out 1#usize (by omega)
        obtain ⟨n', o', hrec, ho'⟩ := ih a1 out2 i1 (by omega) (by omega)
        exact ⟨n', o', by simp only [hin, Bool.false_eq_true, ↓reduceIte, ha1, bind_ok, hout2, uncurry_apply_pair, hi1, hrec], ho'⟩
    · exact ⟨next, out, by simp only [hcond, Bool.false_eq_true, ↓reduceIte], hout⟩

theorem record_sack_recent_total_spec (c : conn.Conn B E) (start end_ : U64) :
    ∃ (sr : Array U64 4#usize) (srl : Usize),
      arrive.Conn.record_sack_recent iR iM eR eM c start end_ =
        ok { c with incarnation.recv_cold := { c.recv_cold with sack_recent := sr, sack_recent_len := srl } } ∧
      srl.val ≤ 4 := by
  unfold arrive.Conn.record_sack_recent
  obtain ⟨a, ha, _⟩ := ok_of_spec (Array.update_spec (Array.repeat 4#usize 0#u64) 0#usize start (by simp))
  obtain ⟨sr, srl, hloop, hsrl⟩ :=
    record_sack_recent_loop_total c.recv_cold.sack_recent start end_ c.recv_cold.sack_recent_len
      4 a 1#usize 0#usize (by decide) (by decide)
  exact ⟨sr, srl, by simp only [ha, bind_ok, hloop, uncurry_apply_pair], hsrl⟩

theorem text_taken_total_spec (c : conn.Conn B E) :
    ∃ (ao : Bool) (tm : conn.Timers),
      arrive.Conn.text_taken iR iM eR eM c =
        ok { c with
          incarnation.ack_owed := ao, incarnation.timers := tm,
          incarnation.recv := { c.recv with unacknowledged := core.num.U8.saturating_add c.recv.unacknowledged 1#u8 } } ∧
      tm.retransmit = c.timers.retransmit ∧ tm.time_wait = c.timers.time_wait ∧
      tm.persist = c.timers.persist ∧ tm.idle = c.timers.idle ∧
      (tm.wake.val = min tm.retransmit.val
        (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨
       tm = c.timers) ∧
      (c.ack_owed = true → ao = true) := by
  unfold arrive.Conn.text_taken
  simp only [lift, bind_ok]
  set u1 := core.num.U8.saturating_add c.recv.unacknowledged 1#u8
  by_cases hnow : (c.ack_delay_ms = 0#u64) || (u1 >= 2#u8)
  · refine ⟨true, c.timers, ?_, rfl, rfl, rfl, rfl, Or.inr rfl, fun _ => rfl⟩
    change (if (c.ack_delay_ms = 0#u64) || (u1 >= 2#u8) then _ else _) = _
    simp only [hnow, ↓reduceIte]
  · change ∃ ao tm, (if (c.ack_delay_ms = 0#u64) || (u1 >= 2#u8) then _ else _) = _ ∧ _
    simp only [hnow, Bool.false_eq_true, ↓reduceIte]
    unfold arrive.Conn.text_taken_delayed
    have hfar_pos : 1 ≤ seq.FAR.val := by rewrite [seq.FAR_eq]; decide
    obtain ⟨fm1, hfm1, _⟩ := sub_ok seq.FAR 1#u64 hfar_pos
    rw [hfm1, bind_ok]
    by_cases hge : c.now >= fm1
    · exact ⟨true, c.timers, by simp only [hge, ↓reduceIte], rfl, rfl, rfl, rfl, Or.inr rfl, fun _ => rfl⟩
    · by_cases hfar : c.timers.ack = seq.FAR
      · set at_ := if core.num.U64.saturating_add c.now c.ack_delay_ms = seq.FAR then fm1 else core.num.U64.saturating_add c.now c.ack_delay_ms
        have harm : seq.arm c.now c.ack_delay_ms = ok at_ := by
          unfold seq.arm; simp only [lift, bind_ok]; dsimp only [at_]; split
          · exact hfm1
          · rfl
        obtain ⟨w, hw, hwv⟩ := TcpEffect.settle_exists { c.timers with ack := at_ }
        refine ⟨c.ack_owed, { c.timers with ack := at_, wake := w },
          ?_, rfl, rfl, rfl, rfl, Or.inl hwv, id⟩
        simp only [hge, ↓reduceIte, hfar, harm, bind_ok, conn.Conn.set_ack, hw]
      · exact ⟨c.ack_owed, c.timers, by simp only [hge, hfar, ↓reduceIte], rfl, rfl, rfl, rfl, Or.inr rfl, id⟩

private theorem reached_loop_total (rows : Slice assemble.Run) (len : Usize) (lo hi : Nat)
    (hok : TcpLayerSackInv.SliceRunsOk rows.val len.val lo hi) (_hlo_hi : lo ≤ hi) :
    ∀ fuel (cur : U64) (gone : Usize),
      len.val - gone.val ≤ fuel → gone.val ≤ len.val →
      lo ≤ cur.val → cur.val ≤ hi →
      ∃ (end_ : U64) (gone' : Usize),
        TcpEffect.ReachedLoopRun rows len (cur, gone) (end_, gone') ∧
        cur.val ≤ end_.val ∧ end_.val ≤ hi ∧ gone'.val ≤ len.val ∧
        (∀ j (_hj : gone'.val ≤ j) (hjlt : j < len.val),
          end_.val < (rows.val[j]'(Nat.lt_of_lt_of_le hjlt hok.le_len)).start.val) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur gone hfuel hgle hclo hchi
    have hnot : ¬ (gone < len) := by change ¬ (gone.val < len.val); omega
    exact ⟨cur, gone, .done (.past hnot), Nat.le_refl _, hchi, hgle, fun j hj hjlt => by omega⟩
  | succ k ih =>
    intro cur gone hfuel hgle hclo hchi
    by_cases hlt : gone < len
    · have hltv : gone.val < len.val := hlt
      have hlen_le : len.val ≤ rows.length := hok.le_len
      obtain ⟨run, hrun, hrun_eq⟩ := slice_index_total rows gone (by omega)
      have hb := hok.bounds gone.val hltv
      have hrun_hi : run.«end».val ≤ hi := by simpa [hrun_eq] using hb.2.2
      by_cases hgt : run.start > cur
      · have hgtv : cur.val < run.start.val := hgt
        refine ⟨cur, gone, .done (.gap hlt hrun hgt), Nat.le_refl _, hchi, hgle, ?_⟩
        intro j hj hjlt
        by_cases heq : j = gone.val
        · subst heq; simpa [hrun_eq] using hgtv
        · have hmono : ∀ a b (ha : a < len.val) (hb' : b < len.val), a < b →
              (rows.val[a]'(Nat.lt_of_lt_of_le ha hok.le_len)).start.val <
              (rows.val[b]'(Nat.lt_of_lt_of_le hb' hok.le_len)).start.val := by
            intro a b ha hb' hab
            induction b with
            | zero => omega
            | succ m ihm =>
              by_cases ham : a = m
              · subst ham
                have h1 := (hok.bounds a ha).2.1
                have h2 := hok.apart a hb'
                omega
              · have h1 := ihm (by omega) (by omega)
                have h2 := (hok.bounds m (by omega)).2.1
                have h3 := hok.apart m hb'
                omega
          have hlt_s := hmono gone.val j hltv hjlt (by omega)
          have hr_s : run.start.val = (rows.val[gone.val]'(by change gone.val < rows.length; omega)).start.val := by simp [hrun_eq]
          omega
      · set cur1 : U64 := if run.«end» > cur then run.«end» else cur
        have hcur1_ge : cur.val ≤ cur1.val := by
          dsimp only [cur1]; split
          · rename_i h; have : cur.val < run.«end».val := h; omega
          · exact Nat.le_refl _
        have hcur1_hi : cur1.val ≤ hi := by dsimp only [cur1]; split <;> omega
        have hmax := usize_max_ge_slice_len rows
        have h1u := one_usize_val
        obtain ⟨g1, hg1, hg1v⟩ := add_ok gone 1#usize (by omega)
        obtain ⟨end_, gone', hrec, h1, h2, h3, h4⟩ :=
          ih cur1 g1 (by omega) (by omega) (by omega) hcur1_hi
        exact ⟨end_, gone', .step (.mk hlt hrun hgt hg1) hrec, by omega, h2, h3, h4⟩
    · exact ⟨cur, gone, .done (.past hlt), Nat.le_refl _, hchi, hgle, fun j hj hjlt => by
        have : ¬ (gone.val < len.val) := hlt; omega⟩

private theorem remove_loop_shift (len count : Usize) (hcount : 0 < count.val) :
    ∀ fuel (rows : Slice assemble.Run) (k : Usize),
      len.val - (k.val + count.val) ≤ fuel → len.val ≤ rows.length →
      k.val + count.val ≤ len.val →
      ∃ rows', TcpEffect.RemoveShiftRun len count rows k rows' ∧
        rows'.length = rows.length ∧
        (∀ j, j < k.val → rows'.val[j]? = rows.val[j]?) ∧
        (∀ j, k.val ≤ j → j < len.val - count.val → rows'.val[j]? = rows.val[j + count.val]?) := by
  intro fuel
  induction fuel with
  | zero =>
    intro rows k hfuel hlen hk
    have hnot : ¬ (k.val + count.val < len.val) := by omega
    have hmax := usize_max_ge_slice_len rows
    obtain ⟨kc, hkc, hkcv⟩ := add_ok k count (by omega)
    have hltf : ¬ (kc < len) := by change ¬ (kc.val < len.val); omega
    exact ⟨rows, .done (.mk hkc hltf), rfl, fun _ _ => rfl, fun j hj1 hj2 => by omega⟩
  | succ m ih =>
    intro rows k hfuel hlen hk
    have hmax := usize_max_ge_slice_len rows
    have h1u := one_usize_val
    obtain ⟨kc, hkc, hkcv⟩ := add_ok k count (by omega)
    by_cases hlt : kc < len
    · have hltv : kc.val < len.val := hlt
      obtain ⟨v, hv, hveq⟩ := slice_index_total rows kc (by omega)
      obtain ⟨rows1, hrows1, hr1_eq⟩ := ok_of_spec (Slice.update_spec rows k v (by omega))
      have hr1v : rows1.val = rows.val.set k.val v := by rw [hr1_eq]; simp [Slice.set, Slice.setAtNat]
      have hr1len : rows1.length = rows.length := by change rows1.val.length = rows.val.length; rw [hr1v, List.length_set]
      obtain ⟨k1, hk1, hk1v⟩ := add_ok k 1#usize (by omega)
      obtain ⟨rows', hrec, hr'len, hpre, hsh⟩ := ih rows1 k1 (by omega) (by omega) (by omega)
      refine ⟨rows', .step (.mk hkc hlt hv hrows1 hk1) hrec, hr'len.trans hr1len, ?_, ?_⟩
      · intro j hj
        rw [hpre j (by omega), hr1v, List.getElem?_set_ne (by omega)]
      · intro j hj1 hj2
        by_cases hjk : j = k.val
        · subst hjk
          rw [hpre k.val (by omega), hr1v, List.getElem?_set_self (by change k.val < rows.length; omega), hveq,
              List.getElem?_eq_getElem (by change k.val + count.val < rows.length; omega)]
          have hget_eq : ∀ a b (ha : a < rows.val.length) (hb : b < rows.val.length), a = b →
              rows.val[a]'ha = rows.val[b]'hb := by intro a b _ _ hab; subst hab; rfl
          exact congrArg some (hget_eq _ _ _ _ hkcv)
        · rw [hsh j (by omega) hj2, hr1v, List.getElem?_set_ne (by omega)]
    · have hge : len.val ≤ kc.val := by have : ¬ (kc.val < len.val) := hlt; omega
      exact ⟨rows, .done (.mk hkc hlt), rfl, fun _ _ => rfl, fun j hj1 hj2 => by omega⟩

theorem runs_reached_total_spec (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E)
    (next : U64) (lo hi : Nat)
    (hinv : TcpLayerSackInv.RunsInv lwE r lo hi) (hlo_le : lo ≤ next.val) (hle : next.val ≤ hi) :
    ∃ (end_ : U64) (r' : assemble.Runs E),
      assemble.Runs.reached eR eM r next = ok (end_, r') ∧
      next.val ≤ end_.val ∧ end_.val ≤ hi ∧
      r'.len.val ≤ r.len.val ∧
      TcpLayerSackInv.RunsInv lwE r' end_.val hi ∧
      (lwE.view r'.rows).length = (lwE.view r.rows).length := by
  obtain ⟨back, hmut, hback⟩ := lwE.as_mut r.rows
  have hok := TcpLayerSackInv.runsInv_to_sliceRunsOk hinv
  have hok_len : r.len.val ≤ (lwE.view r.rows).length := hok.le_len
  obtain ⟨end_, gone, hloop, hend_ge, hend_hi, hgone_le, hrem_gt⟩ :=
    reached_loop_total (lwE.view r.rows) r.len lo hi hok (by omega)
      r.len.val next 0#usize (by omega) (Nat.zero_le _) hlo_le hle
  have hrem : ∃ left s1, assemble.remove (lwE.view r.rows) r.len 0#usize gone = ok (left, s1) ∧
      left.val = r.len.val - gone.val ∧ s1.length = (lwE.view r.rows).length ∧
      ∀ j, j < left.val → s1.val[j]? = (lwE.view r.rows).val[j + gone.val]? := by
    by_cases hg0 : gone = 0#usize
    · subst hg0
      exact ⟨r.len, lwE.view r.rows,
        (TcpEffect.remove_effect (lwE.view r.rows) r.len 0#usize 0#usize (r.len, lwE.view r.rows)).mpr
          (.zero rfl), by simp, rfl, fun j _ => by simp⟩
    · have hgpos : 0 < gone.val := by
        have : gone.val ≠ 0 := fun h => hg0 (UScalar.eq_of_val_eq h); omega
      have h0u := zero_usize_val
      obtain ⟨s1, hs1, hs1len, _, hsh⟩ := remove_loop_shift r.len gone hgpos r.len.val
        (lwE.view r.rows) 0#usize (by omega) hok_len (by omega)
      obtain ⟨left, hleft, hleftv⟩ := sub_ok r.len gone hgone_le
      exact ⟨left, s1,
        (TcpEffect.remove_effect (lwE.view r.rows) r.len 0#usize gone (left, s1)).mpr
          (.shifted hg0 hs1 hleft), hleftv, hs1len,
        fun j hj => hsh j (Nat.zero_le _) (by omega)⟩
  obtain ⟨left, s1, hrem_ok, hleftv, hs1len, hsh⟩ := hrem
  have hs1_view : lwE.view (back s1) = s1 := hback s1 hs1len
  have hsok' : TcpLayerSackInv.SliceRunsOk s1.val left.val end_.val hi := by
    have hs1_l : s1.val.length = (lwE.view r.rows).length := hs1len
    have hr_l : (lwE.view r.rows).val.length = (lwE.view r.rows).length := rfl
    refine ⟨by omega, ?_, ?_⟩
    · intro j hj
      have hsrc := hsh j hj
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hsrc
      have heq := Option.some.inj hsrc
      have hb := hok.bounds (j + gone.val) (by omega)
      have hgt := hrem_gt (j + gone.val) (by omega) (by omega)
      rw [heq]; exact ⟨by omega, hb.2.1, hb.2.2⟩
    · intro j hj
      have h1 := hsh j (by omega)
      have h2 := hsh (j + 1) hj
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h2
      have he1 := Option.some.inj h1
      have he2 := Option.some.inj h2
      have hap := hok.apart (j + gone.val) (by omega)
      have hidx : j + 1 + gone.val = j + gone.val + 1 := by omega
      rw [he1, he2]; simpa [hidx] using hap
  have hinv' : TcpLayerSackInv.RunsInv lwE { r with rows := back s1, len := left } end_.val hi := by
    apply TcpLayerSackInv.sliceRunsOk_to_runsInv
    simpa [hs1_view] using hsok'
  have hreached :=
    (TcpEffect.reached_effect (lwE.view r.rows) r.len next ((end_, left), s1)).mpr (.mk hloop hrem_ok)
  exact ⟨end_, { r with rows := back s1, len := left },
    (TcpEffect.runs_reached_effect eR eM r next (end_, { r with rows := back s1, len := left })).mpr
      (.mk hmut hreached),
    hend_ge, hend_hi, by dsimp only; omega, hinv', by dsimp only; rw [hs1_view]; exact hs1len⟩

end ConnText

end TcpLayerTopCloseArriveTextSpec
