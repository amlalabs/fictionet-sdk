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
import TcpLayer.Lemmas.Data.Runs.FitsTotal
import TcpLayer.Lemmas.Data.Runs.RunsInvDropLen
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.Arrive.HoldEarly
import TcpLayer.Effect.Seq.Min64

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

/-- `record_sack_recent` keeps the run table, `early_last`, RCV.NXT, RCV.EDGE and the kept FIN. -/
private theorem record_sack_recent_keeps {c c' : conn.Conn B E} {s e : U64}
    (h : arrive.Conn.record_sack_recent iR iM eR eM c s e = ok c') :
    c'.early = c.early ∧ c'.recv_cold.early_last = c.recv_cold.early_last ∧
      c'.recv.next = c.recv.next ∧ c'.recv.edge = c.recv.edge ∧
      c'.recv_cold.early_fin = c.recv_cold.early_fin := by
  unfold arrive.Conn.record_sack_recent at h
  replace h := bind_ok_inv h
  obtain ⟨_, -, h⟩ := h
  replace h := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := h
  simp only [uncurry_apply_pair] at h
  rw [← ok_inj h]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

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

/-- **`hold_early` names the run of the octets it holds.** It keeps RCV.NXT, RCV.EDGE, the kept FIN
and `RunsInv`, and every octet `q` of the text from `position` below RCV.EDGE and below a kept FIN
that is held after `hold_early` lies in the run at `early_last`. -/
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
      c'.recv.edge = c.recv.edge ∧
      c'.recv_cold.early_fin = c.recv_cold.early_fin ∧
      RunsInv lwE c'.early lo c.recv.edge.val ∧
      (TcpLayerTopDataRunsMem.inBoard (TcpLayerSackInv.boardOf (lwE.view c'.early.rows) c'.early.len) q →
        0 < c'.early.len.val →
        c'.recv_cold.early_last.val < c'.early.len.val ∧
        ∃ run, (lwE.view c'.early.rows).val[c'.recv_cold.early_last.val]? = some run ∧
          run.start.val ≤ q ∧ q < run.«end».val) := by
  have limitBounds : ∀ {off lim : U64},
      TcpEffect.HoldLimit iR iM eR eM c position off lim →
      off.val = position.val - c.recv.next.val ∧ q - c.recv.next.val < lim.val ∧
        lim.val ≤ c.recv.edge.val - c.recv.next.val := by
    intro off lim hlim
    match hlim with
    | .mk (window := win) (room := rm) (finRoom := fr) (pastNext := hoff)
        (receiveWindow := hwin) (bufferRoom := hrm) (windowOrRoom := hlim0)
        (upToFin := hfr) (leastOfAll := hlim') .. =>
      have hoffv : off.val = position.val - c.recv.next.val := (sub_ok_val hoff).2
      obtain ⟨w, hw, hwv0⟩ := TcpLayerTopDataUser.receive_window_spec iR iM eR eM (TcpEffect.owing c)
      obtain ⟨r0, hr0, hr0v0⟩ := TcpLayerTopDataUser.conn_room_spec eR eM lwB (TcpEffect.owing c) hwfB
      obtain ⟨f0, hf0, hf0v0⟩ := TcpLayerArrive.fin_room_spec iR iM eR eM (TcpEffect.owing c)
      have hwv : win.val = c.recv.edge.val - c.recv.next.val := by
        rw [← ok_inj (hw.symm.trans hwin)]; exact hwv0
      have hr0v : rm.val = (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
        rw [← ok_inj (hr0.symm.trans hrm)]; exact hr0v0
      have hf0v : fr.val = (if c.recv.next.val ≤ c.recv_cold.early_fin.val then
          c.recv_cold.early_fin.val - c.recv.next.val else 18446744073709551615) := by
        rw [← ok_inj (hf0.symm.trans hfr)]; exact hf0v0
      have hlim0v := TcpEffect.min64_val hlim0
      have hlimv := TcpEffect.min64_val hlim'
      refine ⟨hoffv, ?_, by omega⟩
      by_cases hk : c.recv.next.val ≤ c.recv_cold.early_fin.val
      · rw [ite_eq_left hk] at hf0v; have := h4 hk; omega
      · rw [ite_eq_right hk] at hf0v; omega
  have countBounds : ∀ {off lim cnt stop : U64},
      TcpEffect.HoldLimit iR iM eR eM c position off lim →
      ¬ off ≥ lim →
      TcpEffect.HoldCount text off lim cnt →
      position + cnt = ok stop →
      q < stop.val ∧ stop.val ≤ c.recv.edge.val := by
    intro off lim cnt stop hlim hinside hcnt hstop
    obtain ⟨hoffv, hq, hlim_edge⟩ := limitBounds hlim
    match hcnt with
    | .mk (underLimit := hrem) (fits := hcnt') .. =>
      have hremv := (sub_ok_val hrem).2
      have hcntv := TcpEffect.min64_val hcnt'
      rw [cast_usize_u64] at hcntv
      have hstopv := TcpLayerCongestion.add_ok_val hstop
      omega
  match (TcpEffect.hold_early_effect iR iM eR eM c at_ text bytes position c').mp h with
  | .past (offset := off) (limit := lim) (limit_ := hlim) (atOrPast := hge) .. =>
    obtain ⟨hoffv, hq, -⟩ := limitBounds hlim
    have : lim.val ≤ off.val := hge
    omega
  | .firstUnplaced (r := r) (stop := i4) (limit_ := hlim) (inside := hinside) (count_ := hcnt)
      (empty := hz) (runEnd := hi4) (add := hadd) .. =>
    obtain ⟨hq_stop, hstop⟩ := countBounds hlim hinside hcnt hi4
    obtain ⟨o', r', hadd', -, hnone⟩ := runs_add_at_cover lwE c.early position i4 lo
      c.recv.edge.val hearly hlo
    obtain ⟨o'', r'', hadd'', hinv'', -, -, -⟩ :=
      TcpLayerTopDataRuns.runs_add_at_idx_spec lwE c.early position i4 lo c.recv.edge.val hearly
        hlo hstop
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj (hadd'.symm.trans hadd))
    obtain ⟨e3, e4⟩ := Prod.mk.inj (ok_inj (hadd''.symm.trans hadd))
    subst e1 e2 e3 e4
    refine ⟨rfl, rfl, rfl, hinv'', fun _ hlen => ?_⟩
    change 0 < r''.len.val at hlen
    rw [(hnone rfl).1, hz] at hlen
    exact absurd hlen (Nat.lt_irrefl 0)
  | .first (r := r) (idx := idx) (stop := i4) (self1 := c1) (limit_ := hlim) (inside := hinside)
      (count_ := hcnt) (runEnd := hi4) (add := hadd) (record := hc1) (refresh := href) .. =>
    obtain ⟨hq_stop, hstop⟩ := countBounds hlim hinside hcnt hi4
    obtain ⟨o', r', hadd', hcov, -⟩ := runs_add_at_cover lwE c.early position i4 lo
      c.recv.edge.val hearly hlo
    obtain ⟨o'', r'', hadd'', hinv'', -, -, -⟩ :=
      TcpLayerTopDataRuns.runs_add_at_idx_spec lwE c.early position i4 lo c.recv.edge.val hearly
        hlo hstop
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj (hadd'.symm.trans hadd))
    obtain ⟨e3, e4⟩ := Prod.mk.inj (ok_inj (hadd''.symm.trans hadd))
    subst e1 e2 e3 e4
    obtain ⟨m, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ href
    obtain ⟨k1, k2, k3, k4, k5⟩ := record_sack_recent_keeps iR iM eR eM hc1
    refine ⟨k3, k4, k5, by change RunsInv lwE c1.early _ _; rw [k1]; exact hinv'', fun _ _ => ?_⟩
    show c1.recv_cold.early_last.val < c1.early.len.val ∧
      ∃ run, (lwE.view c1.early.rows).val[c1.recv_cold.early_last.val]? = some run ∧
        run.start.val ≤ q ∧ q < run.«end».val
    rw [k1, k2]
    obtain ⟨hidx, run, hrun, hs, he⟩ := hcov idx rfl
    exact ⟨hidx, run, hrun, by omega, by omega⟩
  | .refused (stop := i4) (limit_ := hlim) (inside := hinside) (count_ := hcnt) (runEnd := hi4)
      (refuse := hrefuse) .. =>
    obtain ⟨hq_stop, -⟩ := countBounds hlim hinside hcnt hi4
    refine ⟨rfl, rfl, rfl, hearly, fun hheld _ => ?_⟩
    exact absurd hheld (TcpLayerTopDataRunsFits.fits_false_not_inBoard lwE c.early position i4 lo
      c.recv.edge.val hearly hrefuse q h1 hq_stop)
  | .joinUnplaced (r := r) (stop := i5) (self1 := c1) (limit_ := hlim) (inside := hinside)
      (count_ := hcnt) (runEnd := hi5) (write := hc1) (add := hadd) .. =>
    obtain ⟨hq_stop, hstop⟩ := countBounds hlim hinside hcnt hi5
    have hc1f := TcpLayerArrive.write_uncovered_frame iR iM eR eM _ _ _ _ hc1
    have hc1c := TcpLayerArrive.write_uncovered_recv_cold iR iM eR eM _ _ _ _ hc1
    have hc1e : c1.early = c.early := hc1f.2.1
    have hearly1 : RunsInv lwE c1.early lo c.recv.edge.val := by rw [hc1e]; exact hearly
    obtain ⟨o', r', hadd', -, hnone⟩ := runs_add_at_cover lwE c1.early position i5 lo
      c.recv.edge.val hearly1 hlo
    obtain ⟨o'', r'', hadd'', hinv'', -, hnone_mem, -⟩ :=
      TcpLayerTopDataRunsMem.runs_add_at_mem_spec lwE c1.early position i5 lo c.recv.edge.val
        hearly1 hlo hstop
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj (hadd'.symm.trans hadd))
    obtain ⟨e3, e4⟩ := Prod.mk.inj (ok_inj (hadd''.symm.trans hadd))
    subst e1 e2 e3 e4
    refine ⟨hc1f.1, hc1f.2.2.2.1, congrArg (·.early_fin) hc1c, hinv'', fun hheld _ => ?_⟩
    change TcpLayerTopDataRunsMem.inBoard (TcpLayerSackInv.boardOf (lwE.view r''.rows) r''.len) q at hheld
    rw [hnone_mem rfl] at hheld
    exact absurd hheld (((hnone rfl).2 (by omega)).2 q h1 hq_stop)
  | .join (r := r) (idx := idx) (stop := i5) (self1 := c1) (self2 := c2) (limit_ := hlim)
      (inside := hinside) (count_ := hcnt) (runEnd := hi5) (write := hc1) (add := hadd)
      (record := hc2) (refresh := href) .. =>
    obtain ⟨hq_stop, hstop⟩ := countBounds hlim hinside hcnt hi5
    have hc1f := TcpLayerArrive.write_uncovered_frame iR iM eR eM _ _ _ _ hc1
    have hc1c := TcpLayerArrive.write_uncovered_recv_cold iR iM eR eM _ _ _ _ hc1
    have hc1e : c1.early = c.early := hc1f.2.1
    have hearly1 : RunsInv lwE c1.early lo c.recv.edge.val := by rw [hc1e]; exact hearly
    obtain ⟨o', r', hadd', hcov, -⟩ := runs_add_at_cover lwE c1.early position i5 lo
      c.recv.edge.val hearly1 hlo
    obtain ⟨o'', r'', hadd'', hinv'', -, -, -⟩ :=
      TcpLayerTopDataRuns.runs_add_at_idx_spec lwE c1.early position i5 lo c.recv.edge.val
        hearly1 hlo hstop
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj (hadd'.symm.trans hadd))
    obtain ⟨e3, e4⟩ := Prod.mk.inj (ok_inj (hadd''.symm.trans hadd))
    subst e1 e2 e3 e4
    obtain ⟨m, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ href
    obtain ⟨k1, k2, k3, k4, k5⟩ := record_sack_recent_keeps iR iM eR eM hc2
    refine ⟨k3.trans hc1f.1, k4.trans hc1f.2.2.2.1, k5.trans (congrArg (·.early_fin) hc1c),
      by change RunsInv lwE c2.early _ _; rw [k1]; exact hinv'', fun _ _ => ?_⟩
    show c2.recv_cold.early_last.val < c2.early.len.val ∧
      ∃ run, (lwE.view c2.early.rows).val[c2.recv_cold.early_last.val]? = some run ∧
        run.start.val ≤ q ∧ q < run.«end».val
    rw [k1, k2]
    obtain ⟨hidx, run, hrun, hs, he⟩ := hcov idx rfl
    exact ⟨hidx, run, hrun, by omega, by omega⟩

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

/-- `hold_fin` at `at_ > q` keeps RCV.NXT, RCV.EDGE, the bound `q < early_fin` when kept,
the board bounds `[lo, hi]`, and every octet in its board was already held. -/
private theorem hold_fin_board_info (lwE : PoolProofs.Lawful eR eM) {c c' : conn.Conn B E}
    {at_ : U64} {lo hi q : Nat}
    (h : arrive.Conn.hold_fin iR iM eR eM c at_ = ok c')
    (hinv : RunsInv lwE c.early lo hi)
    (hq_fin : c.recv.next.val ≤ c.recv_cold.early_fin.val → q < c.recv_cold.early_fin.val)
    (hq : q < at_.val) (hq_far : q < seq.FAR.val) (hedge_le : c.recv.edge.val ≤ hi) :
    c'.recv.next = c.recv.next ∧ c'.recv.edge = c.recv.edge ∧
      (c'.recv.next.val ≤ c'.recv_cold.early_fin.val → q < c'.recv_cold.early_fin.val) ∧
      (∀ r ∈ TcpLayerSackInv.boardOf (lwE.view c'.early.rows) c'.early.len, lo ≤ r.1 ∧ r.2 ≤ hi) ∧
      (TcpLayerTopDataRunsMem.inBoard (TcpLayerSackInv.boardOf (lwE.view c'.early.rows) c'.early.len) q →
        TcpLayerTopDataRunsMem.inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len) q) := by
  obtain ⟨final, hfin, cases⟩ := TcpLayerTier1.hold_fin_exact iR iM lwE c at_ hinv.len_le
  obtain rfl := ok_inj (hfin.symm.trans h)
  have hok := runsInv_to_sliceRunsOk hinv
  have hwin0 : ∀ r ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len, lo ≤ r.1 ∧ r.2 ≤ hi :=
    fun r hr => ⟨(hinv.within r hr).1, (hinv.within r hr).2⟩
  rcases cases with ⟨rfl, -⟩ | ⟨-, hat_edge, -, index, run', hindex, hrun', hreach, -, branch⟩
  · exact ⟨rfl, rfl, hq_fin, hwin0, id⟩
  have hil : index.val < (lwE.view c.early.rows).val.length := Nat.lt_of_lt_of_le hindex hok.le_len
  have hrun'_eq : (lwE.view c.early.rows).val[index.val]'hil = run' := by
    rw [List.getElem?_eq_getElem hil] at hrun'
    exact Option.some.inj hrun'
  rcases branch with ⟨-, tbl, n, hn, htbl, rfl⟩ | ⟨-, mask, -, rfl⟩
  · have hlen_tbl : (lwE.view tbl).val.length = (lwE.view c.early.rows).val.length := by
      rw [htbl, List.length_set]
    have hle_n : n.val ≤ (lwE.view tbl).val.length := by omega
    refine ⟨rfl, rfl, fun _ => hq, ?_, ?_⟩
    · intro r hr
      simp only [TcpLayerSackInv.boardOf, List.mem_map] at hr
      obtain ⟨x, hx, rfl⟩ := hr
      rw [List.mem_iff_getElem] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      simp only [List.length_take] at hk
      simp only [List.getElem_take]
      have hkl : k < (lwE.view c.early.rows).val.length := by omega
      by_cases hk_eq : k = index.val
      · subst hk_eq
        have hxset : (lwE.view tbl).val[index.val]'(by omega) = { run' with «end» := at_ } := by
          simp [htbl]
        simp only [hxset]
        have hb := hok.bounds index.val hindex
        rw [hrun'_eq] at hb
        exact ⟨hb.1, by omega⟩
      · have hxset : (lwE.view tbl).val[k]'(by omega) = (lwE.view c.early.rows).val[k]'hkl := by
          simp [htbl, List.getElem_set_ne (Ne.symm hk_eq)]
        simp only [hxset]
        have hb := hok.bounds k (by omega)
        exact ⟨hb.1, hb.2.2⟩
    · intro hmem
      rw [TcpLayerTopDataRunsMem.inBoard_iff_slice_idx hle_n] at hmem
      rw [TcpLayerTopDataRunsMem.inBoard_iff_slice_idx hok.le_len]
      obtain ⟨k, hk_lt, hks, hke⟩ := hmem
      have hkl : k < (lwE.view c.early.rows).val.length := by omega
      by_cases hk_eq : k = index.val
      · subst hk_eq
        have hxset : (lwE.view tbl).val[index.val]'(by omega) = { run' with «end» := at_ } := by
          simp [htbl]
        simp only [hxset] at hks hke
        refine ⟨index.val, hindex, ?_, ?_⟩
        · rw [hrun'_eq]; exact hks
        · rw [hrun'_eq]; omega
      · have hxset : (lwE.view tbl).val[k]'(by omega) = (lwE.view c.early.rows).val[k]'hkl := by
          simp [htbl, List.getElem_set_ne (Ne.symm hk_eq)]
        simp only [hxset] at hks hke
        exact ⟨k, by omega, hks, hke⟩
  · refine ⟨rfl, rfl, fun _ => hq_far, ?_, ?_⟩
    · intro r hr
      simp only [TcpLayerSackInv.boardOf, List.mem_map] at hr
      obtain ⟨x, hx, rfl⟩ := hr
      rw [List.mem_iff_getElem] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      simp only [List.length_take] at hk
      simp only [List.getElem_take]
      have hb := hok.bounds k (by omega)
      exact ⟨hb.1, hb.2.2⟩
    · intro hmem
      rw [TcpLayerTopDataRunsMem.inBoard_iff_slice_idx (by omega : index.val ≤ (lwE.view c.early.rows).val.length)] at hmem
      rw [TcpLayerTopDataRunsMem.inBoard_iff_slice_idx hok.le_len]
      obtain ⟨k, hk_lt, hks, hke⟩ := hmem
      exact ⟨k, by omega, hks, hke⟩

/-- **`arrive_text` keeps the octets it holds ahead of RCV.NXT in the run at `early_last`.**
On a row that takes text (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2), a
segment without SYN that starts past RCV.NXT is held from its start `pos`: every octet `q` of
its text below RCV.EDGE and below a kept FIN that is retained after `arrive_text` lies in the
run at `early_last`, once a run is held. -/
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
    (hspan : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (q : Nat) (hpast : c.recv.next.val < lifted c.recv.next.val sg.seq.val)
    (h1 : lifted c.recv.next.val sg.seq.val ≤ q)
    (h2 : q < lifted c.recv.next.val sg.seq.val + sg.text.val)
    (h3 : q < c.recv.edge.val)
    (h4 : c.recv.next.val ≤ c.recv_cold.early_fin.val → q < c.recv_cold.early_fin.val)
    (hmem : UInt32.ofNat q ∈
      TcpLayerTopDataRunsMem.boardSeqs (TcpLayerSackInv.boardOf (lwE.view c'.early.rows) c'.early.len) ++
        (TcpLayerTopInv.keptPeerFin c').toList)
    (hlen : 0 < c'.early.len.val) :
    c'.recv_cold.early_last.val < c'.early.len.val ∧
      ∃ run, (lwE.view c'.early.rows).val[c'.recv_cold.early_last.val]? = some run ∧
        run.start.val ≤ q ∧ q < run.«end».val := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  cases (TcpEffect.arrive_text_effect iR iM eR eM c sg bytes c').mp h with
  | @run position text_pos b whole c1 c2 c5 _ hposq hb htp urgent text finStep limit =>
  have takes : TcpEffect.takesText c.incarnation.state = true := by
    rcases htakes with e | e | e <;> (change c.incarnation.state = _ at e; rw [e]; rfl)
  obtain ⟨p0, hp0, hp0v⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq (by omega))
  obtain rfl := ok_inj (hp0.symm.trans hposq)
  have hbf : b = false := by
    have e := ok_inj (hb.symm.trans (TcpLayerArrive.has_syn sg.flags))
    rw [e, hsyn]
  subst hbf
  have hiv : (core.convert.num.FromU64Bool.from false).val = 0 := rfl
  have htpv : text_pos.val = p0.val := by
    rw [TcpLayerCongestion.add_ok_val htp, hiv, Nat.add_zero]
  -- the urgent step keeps everything the hold reads
  have k1 : c1.early = c.early ∧ c1.recv_cold.early_last = c.recv_cold.early_last ∧
      c1.recv_cold.early_fin = c.recv_cold.early_fin ∧ c1.recv.next = c.recv.next ∧
      c1.recv.edge = c.recv.edge ∧ c1.recv.fin = c.recv.fin ∧
      c1.recv_buffer = c.recv_buffer ∧ c1.state = c.state := by
    cases urgent with
    | noted _ _ _ note => exact note_urgent_keeps iR iM eR eM note
    | kept => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨k_early, -, k_fin, k_next, k_edge, -, k_buf, -⟩ := k1
  have htext : 0 < sg.text.val := by omega
  -- the text is held: a positive window and a start past RCV.NXT
  obtain ⟨w, hw, hwv⟩ := TcpLayerTopDataUser.receive_window_spec iR iM eR eM c1
  change w.val = c1.recv.edge.val - c1.recv.next.val at hwv
  rw [k_edge, k_next] at hwv
  have hwpos : w > 0#u64 := by
    have h0 : (0#u64 : U64).val = 0 := rfl
    show (0#u64 : U64).val < w.val
    omega
  have htake : arrive.Conn.take_text iR iM eR eM c1 sg bytes text_pos = ok (whole, c2) := by
    cases text with
    | taken _ _ _ _ take => exact take
    | shut _ _ readWindow shut =>
      obtain rfl := ok_inj (hw.symm.trans readWindow)
      rw [shut] at hwpos
      exact absurd hwpos (by decide)
    | atNext _ empty | away _ empty =>
      rw [empty] at htext
      exact absurd htext (by decide)
    | ignored notTakes => exact absurd (takes.symm.trans notTakes) (by decide)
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
  obtain ⟨hc2_next1, hc2_edge1, hc2_fin1, hc2_inv1, hc2_hold⟩ :=
    hold_early_last iR iM eR eM lwB lwE (lo := c.recv.next.val)
      hhold (by rw [k_buf]; exact hwfB) (by rw [k_early, k_edge]; exact hearly) (by omega)
      (by rw [k_edge, k_next, k_buf]; exact hroom) (by rw [k_edge]; omega)
      (by rw [k_next]; omega) q (by omega) (by omega) (by rw [k_edge]; exact h3)
      (by rw [k_next, k_fin]; exact h4)
  have hc2_next : c2.recv.next = c.recv.next := hc2_next1.trans k_next
  have hc2_edge : c2.recv.edge = c.recv.edge := hc2_edge1.trans k_edge
  have hc2_fin : c2.recv_cold.early_fin = c.recv_cold.early_fin := hc2_fin1.trans k_fin
  have hc2_inv : RunsInv lwE c2.early c.recv.next.val c.recv.edge.val := by
    rw [k_edge] at hc2_inv1; exact hc2_inv1
  have hc5_info : c5.recv.next = c.recv.next ∧
      c5.recv.edge = c.recv.edge ∧
      (c5.recv.next.val ≤ c5.recv_cold.early_fin.val → q < c5.recv_cold.early_fin.val) ∧
      (∀ r ∈ TcpLayerSackInv.boardOf (lwE.view c5.early.rows) c5.early.len,
        c.recv.next.val ≤ r.1 ∧ r.2 ≤ c.recv.edge.val) ∧
      (TcpLayerTopDataRunsMem.inBoard (TcpLayerSackInv.boardOf (lwE.view c5.early.rows) c5.early.len) q →
        0 < c5.early.len.val →
        c5.recv_cold.early_last.val < c5.early.len.val ∧
        ∃ run, (lwE.view c5.early.rows).val[c5.recv_cold.early_last.val]? = some run ∧
          run.start.val ≤ q ∧ q < run.«end».val) := by
    cases finStep with
    | arrived _ whole_ | acked _ whole_ => cases whole_
    | @held i2 _ _ _ _ hi2 hc5 =>
      have hi1v : (UScalar.cast .U64 sg.text).val = sg.text.val := cast_usize_u64 sg.text
      have hi2v := TcpLayerCongestion.add_ok_val hi2
      have hq_i2 : q < i2.val := by rw [hi2v, htpv, hi1v, hp0v]; omega
      obtain ⟨hn5, he5, hfin5, hwin5, hsub5⟩ := hold_fin_board_info iR iM eR eM lwE hc5 hc2_inv
        (by rw [hc2_next, hc2_fin]; exact h4) hq_i2 (by omega) (by rw [hc2_edge])
      refine ⟨hn5.trans hc2_next, he5.trans hc2_edge, hfin5, hwin5, fun hheld5 hlen5 => ?_⟩
      have hlen2 : 0 < c2.early.len.val := by
        rcases TcpLayerTier1.hold_fin_cases iR iM eR eM _ _ _ hc5 with rfl | ⟨_, n, rfl, -, hn⟩ |
          ⟨n, _, -, rfl, hn⟩
        · exact hlen5
        · exact Nat.lt_of_lt_of_le hlen5 hn
        · exact Nat.lt_of_lt_of_le hlen5 (Nat.le_of_lt hn)
      obtain ⟨hidx, hrun⟩ := hc2_hold (hsub5 hheld5) hlen2
      exact hold_fin_early_last iR iM eR eM lwE hc5 hc2_inv hidx hrun hq_i2 hlen5
    | kept =>
      exact ⟨hc2_next, hc2_edge, by rw [hc2_next, hc2_fin]; exact h4,
        fun r hr => ⟨(hc2_inv.within r hr).1, (hc2_inv.within r hr).2⟩,
        fun hheld2 hlen2 => hc2_hold hheld2 hlen2⟩
  obtain ⟨hc5_next, hc5_edge, hc5_fin, hc5_win, hc5_run⟩ := hc5_info
  have hL : ¬ (c5.incarnation.recv.next >= seq.LIMIT) := by
    show ¬ (seq.LIMIT.val ≤ c5.recv.next.val)
    rw [hc5_next]
    omega
  cases limit with
  | reset past _ => exact absurd past hL
  | below =>
    have hheld5 : TcpLayerTopDataRunsMem.inBoard
        (TcpLayerSackInv.boardOf (lwE.view c'.early.rows) c'.early.len) q := by
      rw [List.mem_append] at hmem
      rcases hmem with hin_seq | hin_fin
      · exact (TcpLayerTopDataRunsMem.mem_boardSeqs_iff hc5_win (by omega) (by omega) h3).mp hin_seq
      · exfalso
        unfold TcpLayerTopInv.keptPeerFin at hin_fin
        split at hin_fin
        · rename_i hk
          simp only [Option.toList_some, List.mem_singleton] at hin_fin
          have hq_lt_ef : q < c'.recv_cold.early_fin.val := hc5_fin hk.2.1
          have hef_lt : c'.recv_cold.early_fin.val < c.recv.edge.val := by rw [← hc5_edge]; exact hk.2.2
          have hmod : q % 4294967296 = c'.recv_cold.early_fin.val % 4294967296 := by
            have := congrArg UInt32.toNat hin_fin
            simpa [TcpLayerArrive.ofNat32] using this
          omega
        · simp at hin_fin
    exact hc5_run hheld5 hlen

end ConnText

end TcpLayerTopArriveEarlyLast
