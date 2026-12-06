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
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Runs.Cover
import TcpLayer.Lemmas.Data.Runs.RunsInvDropLen
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Seq.Constants

/-! # The run at `early_last` after text held ahead of RCV.NXT (`TcpLayerTopArriveEarlyLast`)

`hold_early` records the segment's text from `position` in the run table and names the run it
went into as `early_last` (RFC 2018 section 4: the first SACK block holds the segment that
triggered the ACK). It holds the octets below the window, the buffer's room and a kept FIN:
every such octet lies in the run at `early_last` (`hold_early_last`). `arrive_text` on a row
that takes text and a segment that starts past RCV.NXT runs `hold_early` and, for a FIN, cuts
the table at the FIN (`hold_fin`), which keeps the run at `early_last` and the octets below the
FIN in it (`arrive_text_early_last`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopArriveEarlyLast

open TcpLayerArrive (bind_ok_inv ok_inj cast_usize_u64)
open TcpLayerSackInv (RunsInv SliceRunsOk runsInv_to_sliceRunsOk)
open TcpLayerTopDataRunsCover (runs_add_at_cover)
open TcpLayerTopInv (RingWf)
open TcpLayerAcceptable (lifted)

section ConnText
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem sub_ok_val {ty : UScalarTy} {a b c : UScalar ty} (h : a - b = ok c) :
    b.val ≤ a.val ∧ c.val = a.val - b.val := by
  have e := UScalar.sub_equiv a b
  rw [h] at e
  simp only [Result.match.ok] at e
  exact ⟨e.1, by omega⟩

/-- `record_sack_recent` keeps the run table, `early_last` and RCV.NXT. -/
private theorem record_sack_recent_keeps {c c' : conn.Conn B E} {s e : U64}
    (h : arrive.Conn.record_sack_recent iR iM eR eM c s e = ok c') :
    c'.early = c.early ∧ c'.recv_cold.early_last = c.recv_cold.early_last ∧
      c'.recv.next = c.recv.next := by
  unfold arrive.Conn.record_sack_recent at h
  replace h := bind_ok_inv h
  obtain ⟨_, -, h⟩ := h
  replace h := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := h
  simp only [uncurry_apply_pair] at h
  rw [← ok_inj h]
  exact ⟨rfl, rfl, rfl⟩

/-- `note_urgent` keeps the run table, `early_last`, the kept FIN, RCV.NXT, RCV.EDGE, the
receive buffer and the state. -/
private theorem note_urgent_keeps {c c' : conn.Conn B E} {seg : arrive.Seg} {base : U64}
    (h : arrive.Conn.note_urgent iR iM eR eM c seg base = ok c') :
    c'.early = c.early ∧ c'.recv_cold.early_last = c.recv_cold.early_last ∧
      c'.recv_cold.early_fin = c.recv_cold.early_fin ∧ c'.recv.next = c.recv.next ∧
      c'.recv.edge = c.recv.edge ∧ c'.recv.fin = c.recv.fin ∧
      c'.recv_buffer = c.recv_buffer ∧ c'.state = c.state := by
  unfold arrive.Conn.note_urgent at h
  simp only [lift, bind_ok] at h
  replace h := bind_ok_inv h
  obtain ⟨_, -, h⟩ := h
  replace h := bind_ok_inv h
  obtain ⟨_, -, h⟩ := h
  replace h := bind_ok_inv h
  obtain ⟨_, -, h⟩ := h
  replace h := bind_ok_inv h
  obtain ⟨_, -, h⟩ := h
  split at h
  · split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨m, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`hold_early` names the run of the octets it holds.** It keeps RCV.NXT, and every octet
`q` of the text from `position` below RCV.EDGE and below a kept FIN lies in the run at
`early_last` once a run is held; the table keeps `RunsInv`. -/
theorem hold_early_last (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {at_ text : Usize} {bytes : Slice U8} {position : U64} {lo : Nat}
    (h : arrive.Conn.hold_early iR iM eR eM c at_ text bytes position = ok c')
    (hwfB : RingWf lwB c.recv_buffer)
    (hearly : RunsInv lwE c.early lo c.recv.edge.val) (hlo : lo ≤ position.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hedge : c.recv.edge.val < 18446744073709551615)
    (hpos : c.recv.next.val ≤ position.val)
    (q : Nat) (h1 : position.val ≤ q) (h2 : q < position.val + text.val)
    (h3 : q < c.recv.edge.val)
    (h4 : c.recv.next.val ≤ c.recv_cold.early_fin.val → q < c.recv_cold.early_fin.val) :
    c'.recv.next = c.recv.next ∧
      (0 < c'.early.len.val →
        c'.recv_cold.early_last.val < c'.early.len.val ∧
        (∃ run, (lwE.view c'.early.rows).val[c'.recv_cold.early_last.val]? = some run ∧
          run.start.val ≤ q ∧ q < run.«end».val) ∧
        RunsInv lwE c'.early lo c.recv.edge.val) := by
  unfold arrive.Conn.hold_early at h
  replace h := bind_ok_inv h
  obtain ⟨off, hoff, h⟩ := h
  replace h := bind_ok_inv h
  obtain ⟨win, hwin, h⟩ := h
  replace h := bind_ok_inv h
  obtain ⟨rm, hrm, h⟩ := h
  replace h := bind_ok_inv h
  obtain ⟨lim0, hlim0, h⟩ := h
  replace h := bind_ok_inv h
  obtain ⟨fr, hfr, h⟩ := h
  replace h := bind_ok_inv h
  obtain ⟨lim, hlim, h⟩ := h
  have hoffv : off.val = position.val - c.recv.next.val := (sub_ok_val hoff).2
  obtain ⟨w, hw, hwv0⟩ := TcpLayerTopDataUser.receive_window_spec iR iM eR eM
    { c with incarnation.ack_owed := true }
  obtain ⟨r0, hr0, hr0v0⟩ := TcpLayerTopDataUser.conn_room_spec eR eM lwB
    { c with incarnation.ack_owed := true } hwfB
  obtain ⟨f0, hf0, hf0v0⟩ := TcpLayerArrive.fin_room_spec iR iM eR eM
    { c with incarnation.ack_owed := true }
  have hwv : win.val = c.recv.edge.val - c.recv.next.val := by
    rw [← ok_inj (hw.symm.trans hwin)]; exact hwv0
  have hr0v : rm.val = (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
    rw [← ok_inj (hr0.symm.trans hrm)]; exact hr0v0
  have hf0v : fr.val = (if c.recv.next.val ≤ c.recv_cold.early_fin.val then
      c.recv_cold.early_fin.val - c.recv.next.val else 18446744073709551615) := by
    rw [← ok_inj (hf0.symm.trans hfr)]; exact hf0v0
  have hlim0v := TcpLayerCongestion.min64_val hlim0
  have hlimv := TcpLayerCongestion.min64_val hlim
  -- the octet lies below the limit
  have hq : q - c.recv.next.val < lim.val := by
    by_cases hk : c.recv.next.val ≤ c.recv_cold.early_fin.val
    · rw [ite_eq_left hk] at hf0v; have := h4 hk; omega
    · rw [ite_eq_right hk] at hf0v; omega
  by_cases hge : off >= lim
  · have : lim.val ≤ off.val := hge
    exfalso
    omega
  rw [ite_eq_right hge] at h
  have hlt : off.val < lim.val := by have : ¬ lim.val ≤ off.val := hge; omega
  simp only [lift, bind_ok] at h
  replace h := bind_ok_inv h
  obtain ⟨rem, hrem, h⟩ := h
  replace h := bind_ok_inv h
  obtain ⟨cnt, hcnt, h⟩ := h
  have hremv := (sub_ok_val hrem).2
  have hcntv := TcpLayerCongestion.min64_val hcnt
  rw [cast_usize_u64] at hcntv
  have hq_cnt : q < position.val + cnt.val := by omega
  have hstop : position.val + cnt.val ≤ c.recv.edge.val := by omega
  by_cases hz : c.early.len = 0#usize
  · -- an empty table: the range is the first run
    rw [ite_eq_left hz] at h
    replace h := bind_ok_inv h
    obtain ⟨i4, hi4, h⟩ := h
    have hi4v := TcpLayerCongestion.add_ok_val hi4
    replace h := bind_ok_inv h
    obtain ⟨⟨o, r⟩, hadd, h⟩ := h
    simp only [uncurry_apply_pair] at h
    obtain ⟨o', r', hadd', hcov, hnone⟩ := runs_add_at_cover lwE c.early position i4 lo
      c.recv.edge.val hearly hlo
    obtain ⟨o'', r'', hadd'', hinv'', -, -, -⟩ :=
      TcpLayerTopDataRuns.runs_add_at_idx_spec lwE c.early position i4 lo c.recv.edge.val hearly
        hlo (by omega)
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj (hadd.symm.trans hadd'))
    obtain ⟨e3, e4⟩ := Prod.mk.inj (ok_inj (hadd.symm.trans hadd''))
    subst e1 e2 e3 e4
    cases o with
    | none =>
      obtain rfl := ok_inj h
      refine ⟨rfl, fun hlen => ?_⟩
      change 0 < r.len.val at hlen
      rw [(hnone rfl).1, hz] at hlen
      exact absurd hlen (Nat.lt_irrefl 0)
    | some idx =>
      replace h := bind_ok_inv h
      obtain ⟨_, -, h⟩ := h
      replace h := bind_ok_inv h
      obtain ⟨_, -, h⟩ := h
      replace h := bind_ok_inv h
      obtain ⟨c1, hc1, h⟩ := h
      replace h := bind_ok_inv h
      obtain ⟨_, -, h⟩ := h
      replace h := bind_ok_inv h
      obtain ⟨_, -, h⟩ := h
      replace h := bind_ok_inv h
      obtain ⟨_, -, h⟩ := h
      obtain ⟨m, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
      obtain ⟨k1, k2, k3⟩ := record_sack_recent_keeps iR iM eR eM hc1
      have k1' : c1.early = r := k1
      have k2' : c1.recv_cold.early_last = idx := k2
      have k3' : c1.recv.next = c.recv.next := k3
      refine ⟨k3', fun _ => ?_⟩
      show c1.recv_cold.early_last.val < c1.early.len.val ∧
        (∃ run, (lwE.view c1.early.rows).val[c1.recv_cold.early_last.val]? = some run ∧
          run.start.val ≤ q ∧ q < run.«end».val) ∧ RunsInv lwE c1.early lo c.recv.edge.val
      rw [k1', k2']
      obtain ⟨hidx, run, hrun, hs, he⟩ := hcov idx rfl
      exact ⟨hidx, ⟨run, hrun, by omega, by omega⟩, hinv''⟩
  · -- held runs: written around them, added, or added after the highest run is evicted
    rw [ite_eq_right hz] at h
    have hlen0 : 0 < c.early.len.val := by
      have : c.early.len.val ≠ 0 := fun hv => hz (UScalar.eq_of_val_eq hv)
      omega
    replace h := bind_ok_inv h
    obtain ⟨_, -, h⟩ := h
    replace h := bind_ok_inv h
    obtain ⟨_, -, h⟩ := h
    replace h := bind_ok_inv h
    obtain ⟨c1, hc1, h⟩ := h
    have hc1f := TcpLayerArrive.write_uncovered_frame iR iM eR eM _ _ _ _ hc1
    have hc1e : c1.early = c.early := hc1f.2.1
    have hc1n : c1.recv.next = c.recv.next := hc1f.1
    replace h := bind_ok_inv h
    obtain ⟨i5, hi5, h⟩ := h
    have hi5v := TcpLayerCongestion.add_ok_val hi5
    replace h := bind_ok_inv h
    obtain ⟨⟨o, r⟩, hadd, h⟩ := h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨incarnation, recoveryExit, settings, owes, changed, now, bound, reset, generation,
        reports, reopen, sacked, sendBuffer, recvBuffer, early, added⟩, hadded, h⟩ :=
      bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have hearly1 : RunsInv lwE c1.early lo c.recv.edge.val := by rw [hc1e]; exact hearly
    obtain ⟨o', r', hadd', hcov, hnone⟩ := runs_add_at_cover lwE c1.early position i5 lo
      c.recv.edge.val hearly1 hlo
    obtain ⟨o'', r'', hadd'', hinv'', -, -, -⟩ :=
      TcpLayerTopDataRuns.runs_add_at_idx_spec lwE c1.early position i5 lo c.recv.edge.val
        hearly1 hlo (by omega)
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj (hadd.symm.trans hadd'))
    obtain ⟨e3, e4⟩ := Prod.mk.inj (ok_inj (hadd.symm.trans hadd''))
    subst e1 e2 e3 e4
    have key : incarnation.recv.next = c.recv.next ∧ ∃ idx, added = some idx ∧
        idx.val < early.len.val ∧
        (∃ run, (lwE.view early.rows).val[idx.val]? = some run ∧
          run.start.val ≤ position.val ∧ i5.val ≤ run.«end».val) ∧
        RunsInv lwE early lo c.recv.edge.val := by
      cases o with
      | some idx0 =>
        dsimp only at hadded
        have e := ok_inj hadded
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl, rfl⟩ := e
        exact ⟨hc1n, idx0, rfl, (hcov idx0 rfl).1, (hcov idx0 rfl).2, hinv''⟩
      | none =>
        dsimp only at hadded
        replace hadded := bind_ok_inv hadded
        obtain ⟨ev, hev, hadded⟩ := hadded
        replace hadded := bind_ok_inv hadded
        obtain ⟨⟨added1, r7⟩, hadd2, hadded⟩ := hadded
        simp only [uncurry_apply_pair] at hadded
        have e := ok_inj hadded
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl, rfl⟩ := e
        have hrlen : r.len = c1.early.len := (hnone rfl).1
        obtain ⟨last, removed, after, hlast, -, hev', hafter⟩ :=
          TcpLayerTopDataArriveText.evict_highest_kept_fin_spec (bR := iR) (bM := iM) lwE
            { c1 with early := r } (by show 0 < r.len.val; rw [hrlen, hc1e]; exact hlen0)
            hinv''.len_le
        obtain rfl := ok_inj (hev.symm.trans hev')
        have hev_early : ev.early = { r with len := last } := by rw [hafter]
        have hev_next : ev.incarnation.recv.next = c.recv.next := by rw [hafter]; exact hc1n
        rw [hev_early] at hadd2
        change last.val + 1 = r.len.val at hlast
        have hinv_drop : RunsInv lwE { r with len := last } lo c.recv.edge.val :=
          TcpLayerTopDataRuns.runsInv_drop_len lwE r last lo c.recv.edge.val hinv'' (by omega)
        obtain ⟨o2, r2, hadd3, hcov2, hnone2⟩ := runs_add_at_cover lwE { r with len := last }
          position i5 lo c.recv.edge.val hinv_drop hlo
        obtain ⟨o3, r3, hadd4, hinv3, -, -, -⟩ :=
          TcpLayerTopDataRuns.runs_add_at_idx_spec lwE { r with len := last } position i5 lo
            c.recv.edge.val hinv_drop hlo (by omega)
        obtain ⟨e5, e6⟩ := Prod.mk.inj (ok_inj (hadd2.symm.trans hadd3))
        obtain ⟨e7, e8⟩ := Prod.mk.inj (ok_inj (hadd2.symm.trans hadd4))
        subst e5 e6 e7 e8
        refine ⟨hev_next, ?_⟩
        cases added1 with
        | none =>
          have hfull := (hnone2 rfl).2 (by omega)
          have hcap := hinv''.len_le
          change (lwE.view r.rows).val.length ≤ last.val at hfull
          change r.len.val ≤ (lwE.view r.rows).val.length at hcap
          omega
        | some idx =>
          exact ⟨idx, rfl, (hcov2 idx rfl).1, (hcov2 idx rfl).2, hinv3⟩
    obtain ⟨hnext, idx, rfl, hidx, ⟨run, hrun, hs, he⟩, hinv_e⟩ := key
    dsimp only at h
    replace h := bind_ok_inv h
    obtain ⟨_, -, h⟩ := h
    replace h := bind_ok_inv h
    obtain ⟨_, -, h⟩ := h
    replace h := bind_ok_inv h
    obtain ⟨c2, hc2, h⟩ := h
    obtain ⟨m, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
    obtain ⟨k1, k2, k3⟩ := record_sack_recent_keeps iR iM eR eM hc2
    have k1' : c2.early = early := k1
    have k2' : c2.recv_cold.early_last = idx := k2
    have k3' : c2.recv.next = c.recv.next := k3.trans hnext
    refine ⟨k3', fun _ => ?_⟩
    show c2.recv_cold.early_last.val < c2.early.len.val ∧
      (∃ run, (lwE.view c2.early.rows).val[c2.recv_cold.early_last.val]? = some run ∧
        run.start.val ≤ q ∧ q < run.«end».val) ∧ RunsInv lwE c2.early lo c.recv.edge.val
    rw [k1', k2']
    exact ⟨hidx, ⟨run, hrun, by omega, by omega⟩, hinv_e⟩

/-- `hold_fin` at `at_` keeps a run at `early_last` that starts at or below `q < at_` and holds
`q`, and the run table's `RunsInv`. -/
private theorem hold_fin_early_last (lwE : PoolProofs.Lawful eR eM) {c c' : conn.Conn B E}
    {at_ : U64} {lo hi q : Nat}
    (h : arrive.Conn.hold_fin iR iM eR eM c at_ = ok c')
    (hinv : RunsInv lwE c.early lo hi)
    (hidx : c.recv_cold.early_last.val < c.early.len.val)
    (hrun : ∃ run, (lwE.view c.early.rows).val[c.recv_cold.early_last.val]? = some run ∧
      run.start.val ≤ q ∧ q < run.«end».val)
    (hq : q < at_.val) (hlen : 0 < c'.early.len.val) :
    c'.recv_cold.early_last.val < c'.early.len.val ∧
      ∃ run, (lwE.view c'.early.rows).val[c'.recv_cold.early_last.val]? = some run ∧
        run.start.val ≤ q ∧ q < run.«end».val := by
  obtain ⟨final, hfin, cases⟩ := TcpLayerTier1.hold_fin_exact iR iM lwE c at_ hinv.len_le
  obtain rfl := ok_inj (hfin.symm.trans h)
  have hok := runsInv_to_sliceRunsOk hinv
  obtain ⟨run, hrun, hs, he⟩ := hrun
  set k := c.recv_cold.early_last.val with hk
  have hkl : k < (lwE.view c.early.rows).val.length := Nat.lt_of_lt_of_le hidx hok.le_len
  have hrun_eq : (lwE.view c.early.rows).val[k]'hkl = run := by
    rw [List.getElem?_eq_getElem hkl] at hrun
    exact Option.some.inj hrun
  rcases cases with ⟨rfl, -⟩ | ⟨-, -, -, index, run', hindex, hrun', hreach, hbefore, branch⟩
  · exact ⟨hidx, run, hrun, hs, he⟩
  have hil : index.val < (lwE.view c.early.rows).val.length :=
    Nat.lt_of_lt_of_le hindex hok.le_len
  have hrun'_eq : (lwE.view c.early.rows).val[index.val]'hil = run' := by
    rw [List.getElem?_eq_getElem hil] at hrun'
    exact Option.some.inj hrun'
  -- the run at `early_last` is not past the first run that reaches the FIN
  have hnot_after : ¬ index.val < k := by
    intro hlt
    have hgap := TcpLayerSackInv.sliceRunsOk_lt_of_lt hok hlt hidx
    rw [hrun'_eq, hrun_eq] at hgap
    omega
  rcases branch with ⟨hstart, tbl, n, hn, htbl, rfl⟩ | ⟨hstart, mask, -, rfl⟩
  · -- the run that reaches the FIN is cut at it
    refine ⟨by show k < n.val; omega, ?_⟩
    show ∃ run, (lwE.view tbl).val[k]? = some run ∧ run.start.val ≤ q ∧ q < run.«end».val
    rw [htbl]
    by_cases heq : k = index.val
    · have hrr : run = run' := by
        rw [heq] at hrun
        exact Option.some.inj (hrun.symm.trans hrun')
      refine ⟨{ run' with «end» := at_ }, ?_, ?_, hq⟩
      · rw [heq]; simp [hil]
      · show run'.start.val ≤ q
        rw [← hrr]
        exact hs
    · refine ⟨run, ?_, hs, he⟩
      rw [List.getElem?_set_ne (Ne.symm heq)]
      exact hrun
  · -- the run that reaches the FIN starts at or past it and is dropped with the later runs
    have hlt : k < index.val := by
      rcases Nat.lt_or_ge k index.val with h0 | h0
      · exact h0
      · have heq : k = index.val := by omega
        rw [heq] at hrun
        have hrr : run = run' := Option.some.inj (hrun.symm.trans hrun')
        rw [hrr] at hs
        omega
    exact ⟨hlt, run, hrun, hs, he⟩

/-- **`arrive_text` keeps the octets it holds ahead of RCV.NXT in the run at `early_last`.**
On a row that takes text (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2), a
segment without SYN that starts past RCV.NXT is held from its start `pos`: every octet `q` of
its text below RCV.EDGE and below a kept FIN lies in the run at `early_last`, once a run is
held. -/
theorem arrive_text_early_last (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (h : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c')
    (htakes : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hwfB : RingWf lwB c.recv_buffer)
    (hearly : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (q : Nat) (hpast : c.recv.next.val < lifted c.recv.next.val sg.seq.val)
    (h1 : lifted c.recv.next.val sg.seq.val ≤ q)
    (h2 : q < lifted c.recv.next.val sg.seq.val + sg.text.val)
    (h3 : q < c.recv.edge.val)
    (h4 : c.recv.next.val ≤ c.recv_cold.early_fin.val → q < c.recv_cold.early_fin.val)
    (hlen : 0 < c'.early.len.val) :
    c'.recv_cold.early_last.val < c'.early.len.val ∧
      ∃ run, (lwE.view c'.early.rows).val[c'.recv_cold.early_last.val]? = some run ∧
        run.start.val ≤ q ∧ q < run.«end».val := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  unfold arrive.Conn.arrive_text at h
  replace h := bind_ok_inv h
  obtain ⟨⟨s, tt⟩, hst, h⟩ := h
  have hs : s = c.incarnation.state ∧ tt = true := by
    rcases htakes with e | e | e <;>
      (change c.incarnation.state = _ at e
       rw [e] at hst
       exact ⟨(Prod.mk.inj (ok_inj hst)).1.symm.trans e.symm, (Prod.mk.inj (ok_inj hst)).2.symm⟩)
  obtain ⟨rfl, rfl⟩ := hs
  replace h := bind_ok_inv h
  obtain ⟨position, hposq, h⟩ := h
  replace h := bind_ok_inv h
  obtain ⟨b, hb, h⟩ := h
  replace h := bind_ok_inv h
  obtain ⟨i, hi, h⟩ := h
  replace h := bind_ok_inv h
  obtain ⟨text_pos, htp, h⟩ := h
  replace h := bind_ok_inv h
  obtain ⟨b1, -, h⟩ := h
  replace h := bind_ok_inv h
  obtain ⟨c1, hc1, h⟩ := h
  obtain ⟨p0, hp0, hp0v⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq (by omega))
  obtain rfl := ok_inj (hp0.symm.trans hposq)
  have hbf : b = false := by
    have e := ok_inj (hb.symm.trans (TcpLayerArrive.has_syn sg.flags))
    rw [e, hsyn]
  subst hbf
  have hiv : i.val = 0 := by
    rw [← ok_inj hi]
    rfl
  have htpv : text_pos.val = p0.val := by
    rw [TcpLayerCongestion.add_ok_val htp, hiv, Nat.add_zero]
  -- the urgent step keeps everything the hold reads
  have k1 : c1.early = c.early ∧ c1.recv_cold.early_last = c.recv_cold.early_last ∧
      c1.recv_cold.early_fin = c.recv_cold.early_fin ∧ c1.recv.next = c.recv.next ∧
      c1.recv.edge = c.recv.edge ∧ c1.recv.fin = c.recv.fin ∧
      c1.recv_buffer = c.recv_buffer ∧ c1.state = c.state := by
    split at hc1
    · exact note_urgent_keeps iR iM eR eM hc1
    · rw [← ok_inj hc1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨k_early, -, k_fin, k_next, k_edge, -, k_buf, -⟩ := k1
  have htext : 0 < sg.text.val := by omega
  replace h := bind_ok_inv h
  obtain ⟨⟨c2, whole⟩, hc2, h⟩ := h
  -- the text is held: a positive window and a start past RCV.NXT
  have hcond : (true && decide (sg.text > 0#usize)) = true := by
    simp only [Bool.true_and, decide_eq_true_eq]
    exact htext
  rw [ite_eq_left hcond] at hc2
  replace hc2 := bind_ok_inv hc2
  obtain ⟨win, hwin, hc2⟩ := hc2
  obtain ⟨w, hw, hwv⟩ := TcpLayerTopDataUser.receive_window_spec iR iM eR eM c1
  obtain rfl := ok_inj (hw.symm.trans hwin)
  change w.val = c1.recv.edge.val - c1.recv.next.val at hwv
  rw [k_edge, k_next] at hwv
  have hwpos : w > 0#u64 := by
    have h0 : (0#u64 : U64).val = 0 := rfl
    show (0#u64 : U64).val < w.val
    omega
  rw [ite_eq_left hwpos] at hc2
  replace hc2 := bind_ok_inv hc2
  obtain ⟨⟨whole1, c3⟩, htake, hc2⟩ := hc2
  obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hc2)
  subst c3 whole1
  unfold arrive.Conn.take_text at htake
  have hgt : text_pos > c1.incarnation.recv.next := by
    show c1.recv.next.val < text_pos.val
    rw [k_next, htpv, hp0v]
    exact hpast
  rw [ite_eq_left hgt] at htake
  replace htake := bind_ok_inv htake
  obtain ⟨c4, hhold, htake⟩ := htake
  obtain ⟨e3, e4⟩ := Prod.mk.inj (ok_inj htake)
  subst c4 e3
  obtain ⟨hc2_next1, hc2_hold⟩ := hold_early_last iR iM eR eM lwB lwE (lo := c.recv.next.val)
    hhold (by rw [k_buf]; exact hwfB) (by rw [k_early, k_edge]; exact hearly) (by omega)
    (by rw [k_edge, k_next, k_buf]; exact hroom) (by rw [k_edge]; omega)
    (by rw [k_next]; omega) q (by omega) (by omega) (by rw [k_edge]; exact h3)
    (by rw [k_next, k_fin]; exact h4)
  have hc2_next : c2.recv.next = c.recv.next := hc2_next1.trans k_next
  replace h := bind_ok_inv h
  obtain ⟨b2, -, h⟩ := h
  replace h := bind_ok_inv h
  obtain ⟨c5, hc5, h⟩ := h
  have hnw : ¬ ((b2 && false) = true) := by simp
  rw [ite_eq_right hnw] at hc5
  have hc5_next : c5.recv.next = c.recv.next ∧
      (0 < c5.early.len.val → c5.recv_cold.early_last.val < c5.early.len.val ∧
        ∃ run, (lwE.view c5.early.rows).val[c5.recv_cold.early_last.val]? = some run ∧
          run.start.val ≤ q ∧ q < run.«end».val) := by
    by_cases hb2 : (b2 && true) = true
    · rw [ite_eq_left hb2] at hc5
      replace hc5 := bind_ok_inv hc5
      obtain ⟨i1, hi1, hc5⟩ := hc5
      replace hc5 := bind_ok_inv hc5
      obtain ⟨i2, hi2, hc5⟩ := hc5
      have hi1v : i1.val = sg.text.val := by rw [← ok_inj hi1]; exact cast_usize_u64 sg.text
      have hi2v := TcpLayerCongestion.add_ok_val hi2
      refine ⟨?_, fun hlen5 => ?_⟩
      · rcases TcpLayerTier1.hold_fin_cases iR iM eR eM _ _ _ hc5 with rfl | ⟨_, _, rfl, -⟩ |
          ⟨_, _, -, rfl, -⟩ <;> exact hc2_next
      · have hlen2 : 0 < c2.early.len.val := by
          rcases TcpLayerTier1.hold_fin_cases iR iM eR eM _ _ _ hc5 with rfl | ⟨_, n, rfl, -, hn⟩ |
            ⟨n, _, -, rfl, hn⟩
          · exact hlen5
          · exact Nat.lt_of_lt_of_le hlen5 hn
          · exact Nat.lt_of_lt_of_le hlen5 (Nat.le_of_lt hn)
        obtain ⟨hidx, hrun, hinv⟩ := hc2_hold hlen2
        exact hold_fin_early_last iR iM eR eM lwE hc5 hinv hidx hrun
          (by rw [hi2v, htpv, hi1v, hp0v]; omega) hlen5
    · rw [ite_eq_right hb2] at hc5
      rw [← ok_inj hc5]
      exact ⟨hc2_next, fun hlen2 => ⟨(hc2_hold hlen2).1, (hc2_hold hlen2).2.1⟩⟩
  obtain ⟨hc5_next, hc5_run⟩ := hc5_next
  have hL : ¬ (c5.incarnation.recv.next >= seq.LIMIT) := by
    show ¬ (seq.LIMIT.val ≤ c5.recv.next.val)
    rw [hc5_next]
    omega
  rw [ite_eq_right hL] at h
  obtain rfl := ok_inj h
  exact hc5_run hlen

end ConnText

end TcpLayerTopArriveEarlyLast
