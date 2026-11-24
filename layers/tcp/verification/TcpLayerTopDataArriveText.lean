import TcpLayerTopDataArriveCore
import TcpLayerTopDataRuns

/-! # Per-function `*_spec` lemmas for synchronized RX text assembly & reset (`arrive.rs`)

Total, invariant-independent per-function specifications for:
* `arrive.Conn.close_row`, `arrive.Conn.reset` (for `state ≠ .SynReceived`)
* `arrive.Conn.join_early_held`, `arrive.Conn.join_early`
* `arrive.Conn.hold_early`
* `arrive.Conn.take_text`
* `arrive.Conn.arrive_text` (non-FIN segments, Phase 2)

All proofs use named field projections (`c.field`, `{ c with ... }`) and compose
strictly through callee `*_spec` lemmas.
-/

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

/-! ## Shared helpers -/

theorem cast_u64_usize (x : U64) (hx : x.val ≤ Usize.max) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  rw [Usize.max_def] at hx
  rcases System.Platform.numBits_eq with h | h <;>
    simp only [UScalarTy.numBits, Usize.numBits, h] at hx ⊢ <;>
    exact Nat.mod_eq_of_lt (by omega)

theorem runsInv_mono_hi {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {r : assemble.Runs E} {lo hi1 hi2 : Nat}
    (hinv : RunsInv lw r lo hi1) (hle : hi1 ≤ hi2) :
    RunsInv lw r lo hi2 :=
  ⟨hinv.len_le, hinv.apart, fun x hx => ⟨(hinv.within x hx).1, Nat.le_trans (hinv.within x hx).2 hle⟩⟩

theorem runsInv_clear {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (lo hi : Nat) :
    RunsInv lw { r with len := 0#usize } lo hi := by
  refine ⟨Nat.zero_le _, ?_, ?_⟩
  · show TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view r.rows) 0#usize)
    simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
  · intro x hx
    simp [TcpLayerSackInv.boardOf] at hx

theorem arrive_has_spec (flags bit : U8) :
    arrive.has flags bit = ok ((flags &&& bit) != 0#u8) := by
  unfold arrive.has
  simp only [lift, bind_ok]

/-! ## `arrive.Conn.close_row` and `arrive.Conn.reset` (synchronized states) -/

theorem arrive_close_row_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ c', arrive.Conn.close_row bR bM eR eM c = ok c' ∧
      c' = { c with
        state := .Closed
        owes := c'.owes
        ack_owed := false
        changed := true
        keep_alive_owed := .No
        cold_mask := c'.cold_mask
        timers := conn.Timers.NONE
        keep_alive_at := seq.FAR
        user_timeout_at := seq.FAR
        send := { c.send with fin := .None }
        reopen := { c.reopen with tw_at_far := false } } ∧
      c'.owes = (match c.reset with | .None => false | .Owed .. => true) ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  unfold arrive.Conn.close_row
  simp only [lift, bind_ok]
  have hdef : conn.COLD_DEFERRED.val = 4 := by unfold conn.COLD_DEFERRED; decide
  have hnot : (~~~conn.COLD_DEFERRED).val = 251 := by unfold conn.COLD_DEFERRED; decide
  have hmask : ((c.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) = 0 := by
    rw [UScalar.val_and, hnot, hdef, Nat.and_assoc]
    have h0 : 251 &&& 4 = 0 := by decide
    rw [h0, Nat.and_zero]
  cases hr : c.reset with
  | None =>
    simp only [bind_ok]
    refine ⟨{ c with
      state := .Closed
      owes := false
      ack_owed := false
      changed := true
      keep_alive_owed := .No
      cold_mask := c.cold_mask &&& ~~~conn.COLD_DEFERRED
      timers := conn.Timers.NONE
      keep_alive_at := seq.FAR
      user_timeout_at := seq.FAR
      send := { c.send with fin := .None }
      reset := .None
      reopen := { c.reopen with tw_at_far := false } }, rfl, by simp [hr], rfl, hmask⟩
  | Owed e s t h =>
    simp only [bind_ok]
    refine ⟨{ c with
      state := .Closed
      owes := true
      ack_owed := false
      changed := true
      keep_alive_owed := .No
      cold_mask := c.cold_mask &&& ~~~conn.COLD_DEFERRED
      timers := conn.Timers.NONE
      keep_alive_at := seq.FAR
      user_timeout_at := seq.FAR
      send := { c.send with fin := .None }
      reset := c.reset
      reopen := { c.reopen with tw_at_far := false } }, by simp [hr], by simp [hr], rfl, hmask⟩

theorem arrive_reset_sync_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (_lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E)
    (hne : c.state ≠ .SynReceived)
    (hwf_tx : RingWf lwB c.send.buffer) (hwf_rx : RingWf lwB c.recv.buffer) :
    ∃ c', arrive.Conn.reset bR bM eR eM c = ok c' ∧
      c'.state = .Closed ∧
      c'.ack_owed = false ∧
      c'.changed = true ∧
      c'.timers = conn.Timers.NONE ∧
      c'.send.fin = .None ∧
      c'.send.buffer.len = 0#usize ∧
      c'.recv.buffer.len = 0#usize ∧
      c'.recv.early.len = 0#usize ∧
      c'.sacked.len = 0#usize ∧
      c'.reports.close = .Aborted ∧
      c'.reports.pending = true ∧
      RingWf lwB c'.send.buffer ∧
      RingWf lwB c'.recv.buffer ∧
      c'.send.buffer.storage = c.send.buffer.storage ∧
      c'.recv.buffer.storage = c.recv.buffer.storage ∧
      c'.recv.early.rows = c.recv.early.rows ∧
      c'.sacked.rows = c.sacked.rows ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      c'.generation = c.generation ∧
      c'.ends = c.ends ∧
      c'.now = c.now := by
  unfold arrive.Conn.reset
  have hbody : ∀ (s : conn.State) (o : conn.Opened), s = c.state → o = c.opened →
      ∃ c', (do
        let self1 ← (do
          let self2 ← arrive.Conn.close_row bR bM eR eM
            { c with state := s, opened := o,
                     reports := { c.reports with close := .Aborted, pending := true } }
          let r ← ring.Ring.clear bR bM self2.send.buffer
          let r1 ← ring.Ring.clear bR bM self2.recv.buffer
          let r2 ← assemble.Runs.clear eR eM self2.recv.early
          let r3 ← assemble.Runs.clear eR eM self2.sacked
          ok { self2 with
            send := { self2.send with buffer := r }
            recv := { self2.recv with buffer := r1, early := r2 }
            sacked := r3 })
        let self3 ← conn.Conn.refresh_cold_mask bR bM eR eM self1
        ok { self3 with changed := true }) = ok c' ∧
        c'.state = .Closed ∧ c'.ack_owed = false ∧ c'.changed = true ∧
        c'.timers = conn.Timers.NONE ∧ c'.send.fin = .None ∧
        c'.send.buffer.len = 0#usize ∧ c'.recv.buffer.len = 0#usize ∧
        c'.recv.early.len = 0#usize ∧ c'.sacked.len = 0#usize ∧
        c'.reports.close = .Aborted ∧ c'.reports.pending = true ∧
        RingWf lwB c'.send.buffer ∧ RingWf lwB c'.recv.buffer ∧
        c'.send.buffer.storage = c.send.buffer.storage ∧
        c'.recv.buffer.storage = c.recv.buffer.storage ∧
        c'.recv.early.rows = c.recv.early.rows ∧
        c'.sacked.rows = c.sacked.rows ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
        c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.now = c.now := by
    intro s o hs ho
    subst hs; subst ho
    obtain ⟨c2, hc2, hc2eq, -, hdef2⟩ := arrive_close_row_spec bR bM eR eM
      { c with reports := { c.reports with close := .Aborted, pending := true } }
    have hc2_tx : c2.send.buffer = c.send.buffer := by rw [hc2eq]
    have hc2_rx : c2.recv.buffer = c.recv.buffer := by rw [hc2eq]
    obtain ⟨rtx, hrtx, hrtx_st, -, hrtx_len, hrtx_wf, -⟩ :=
      ring_clear_spec lwB c2.send.buffer (by rw [hc2_tx]; exact hwf_tx)
    obtain ⟨rrx, hrrx, hrrx_st, -, hrrx_len, hrrx_wf, -⟩ :=
      ring_clear_spec lwB c2.recv.buffer (by rw [hc2_rx]; exact hwf_rx)
    have hcl_early : assemble.Runs.clear eR eM c2.recv.early = ok { c2.recv.early with len := 0#usize } := rfl
    have hcl_sack : assemble.Runs.clear eR eM c2.sacked = ok { c2.sacked with len := 0#usize } := rfl
    set c1 := { c2 with
      send := { c2.send with buffer := rtx }
      recv := { c2.recv with buffer := rrx, early := { c2.recv.early with len := 0#usize } }
      sacked := { c2.sacked with len := 0#usize } }
    obtain ⟨c3, hc3, hc3eq, hdef3⟩ := refresh_cold_mask_spec bR bM eR eM c1
    dsimp only [c1] at hc3
    let c0_dup : conn.Conn B E :=
      { c with
        state := c.state
        opened := c.opened
        reports := { c.reports with close := .Aborted, pending := true } }
    let c0_ref : conn.Conn B E :=
      { c with reports := { c.reports with close := .Aborted, pending := true } }
    have hrec_id : c0_dup = c0_ref := rfl
    dsimp only [c0_dup, c0_ref] at hrec_id
    simp only [hrec_id, hc2, hrtx, hrrx, hcl_early, hcl_sack, bind_ok]
    rw [hc3, bind_ok]
    refine ⟨{ c3 with changed := true }, rfl, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hc3eq]; dsimp only [c1]; rw [hc2eq]
    · rw [hc3eq]; dsimp only [c1]; rw [hc2eq]
    · rw [hc3eq]; dsimp only [c1]; rw [hc2eq]
    · rw [hc3eq]; dsimp only [c1]; rw [hc2eq]
    · rw [hc3eq]; exact hrtx_len
    · rw [hc3eq]; exact hrrx_len
    · rw [hc3eq]
    · rw [hc3eq]
    · rw [hc3eq]; dsimp only [c1]; rw [hc2eq]
    · rw [hc3eq]; dsimp only [c1]; rw [hc2eq]
    · rw [hc3eq]; exact hrtx_wf
    · rw [hc3eq]; exact hrrx_wf
    · rw [hc3eq]; dsimp only [c1]; rw [hrtx_st, hc2_tx]
    · rw [hc3eq]; dsimp only [c1]; rw [hrrx_st, hc2_rx]
    · rw [hc3eq]; dsimp only [c1]; rw [hc2eq]
    · rw [hc3eq]; dsimp only [c1]; rw [hc2eq]
    · show (c3.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0; rw [hdef3]; exact hdef2
    · rw [hc3eq]; dsimp only [c1]; rw [hc2eq]
    · rw [hc3eq]; dsimp only [c1]; rw [hc2eq]
    · rw [hc3eq]; dsimp only [c1]; rw [hc2eq]
  cases hst : c.state with
  | SynReceived => exact absurd hst hne
  | Closed | Listen | SynSent | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    cases hop : c.opened <;>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;>
      exact hbody _ _ hst.symm hop.symm

/-! ## `arrive.Conn.join_early_held` and `arrive.Conn.join_early` -/

theorem arrive_join_early_held_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv.buffer)
    (hinv_early : RunsInv lwE c.recv.early lo hi)
    (hcap_early : (lwE.view c.recv.early.rows).length < Usize.max)
    (hnext_le : c.recv.next.val ≤ hi)
    (hhi_room : hi - c.recv.next.val ≤ (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val) :
    ∃ c', arrive.Conn.join_early_held bR bM eR eM c = ok c' ∧
      c' = { c with
        ack_owed := true
        cold_mask := c'.cold_mask
        recv := { c.recv with next := c'.recv.next, buffer := c'.recv.buffer, early := c'.recv.early } } ∧
      RingWf lwB c'.recv.buffer ∧
      c'.recv.buffer.storage = c.recv.buffer.storage ∧
      c'.recv.buffer.start = c.recv.buffer.start ∧
      RunsInv lwE c'.recv.early lo hi ∧
      (lwE.view c'.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
      c.recv.next.val ≤ c'.recv.next.val ∧
      c'.recv.next.val ≤ hi ∧
      c'.recv.buffer.len.val = c.recv.buffer.len.val + (c'.recv.next.val - c.recv.next.val) ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  unfold arrive.Conn.join_early_held
  obtain ⟨end_, r, hreach, hcap_r, hle_next, hle_hi, hinv_r, -⟩ :=
    assemble_runs_reached_spec lwE c.recv.early c.recv.next lo hi hinv_early hcap_early hnext_le
  simp only [hreach, bind_ok, uncurry_apply_pair]
  by_cases hgt : end_ > c.recv.next
  · have hgtv : c.recv.next.val < end_.val := hgt
    simp only [hgt, ↓reduceIte]
    obtain ⟨diff, hdiff, hdiffv, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := end_) (y := c.recv.next) (by omega))
    have hdiff_le : diff.val ≤ (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val := by omega
    have hdiff_us : diff.val ≤ Usize.max := by have := hwf_buf.1; omega
    have hcast : (UScalar.cast .Usize diff).val = diff.val := cast_u64_usize diff hdiff_us
    obtain ⟨r1, hr1, hr1_st, hr1_start, hr1_wf, hr1_len⟩ :=
      ring_extend_spec lwB c.recv.buffer (UScalar.cast .Usize diff) hwf_buf
    set c1 := { c with ack_owed := true, recv := { c.recv with next := end_, buffer := r1, early := r } }
    obtain ⟨c', hc', hc'eq, hdef⟩ := refresh_cold_mask_spec bR bM eR eM c1
    dsimp only [c1] at hc'
    simp only [hdiff, lift, hr1, hc', bind_ok]
    refine ⟨c', rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdef⟩
    · rw [hc'eq]
    · rw [hc'eq]; exact hr1_wf
    · rw [hc'eq]; exact hr1_st
    · rw [hc'eq]; exact hr1_start
    · rw [hc'eq]; exact hinv_r
    · rw [hc'eq]; exact hcap_r
    · rw [hc'eq]; exact hle_next
    · rw [hc'eq]; exact hle_hi
    · rw [hc'eq]; show r1.len.val = c.recv.buffer.len.val + (end_.val - c.recv.next.val); omega
  · simp only [hgt, ↓reduceIte]
    have heq : end_.val = c.recv.next.val := by
      have : ¬ c.recv.next.val < end_.val := hgt; omega
    exact ⟨{ c with ack_owed := true, recv := { c.recv with early := r } }, rfl, rfl,
      hwf_buf, rfl, rfl, hinv_r, hcap_r, Nat.le_refl _, hnext_le, by simp, rfl⟩

/-! ## `arrive.Conn.write_uncovered` and `arrive.Conn.hold_early` -/

theorem arrive_write_uncovered_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (start_pos : U64) (data : Slice U8) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv.buffer)
    (hinv_early : RunsInv lwE c.recv.early lo hi)
    (hcap_early : (lwE.view c.recv.early.rows).length < Usize.max)
    (hstart_ge : c.recv.next.val ≤ start_pos.val)
    (hfit : (start_pos.val - c.recv.next.val) + data.length ≤
      (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    (hend_u64 : start_pos.val + data.length ≤ U64.max) :
    ∃ c', arrive.Conn.write_uncovered bR bM eR eM c start_pos data = ok c' ∧
      c' = { c with recv := { c.recv with buffer := c'.recv.buffer } } ∧
      RingWf lwB c'.recv.buffer ∧
      (lwB.view c'.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length ∧
      c'.recv.buffer.start = c.recv.buffer.start ∧
      c'.recv.buffer.len = c.recv.buffer.len ∧
      ringBytes lwB c'.recv.buffer = ringBytes lwB c.recv.buffer := by
  unfold arrive.Conn.write_uncovered
  simp only [lift, bind_ok]
  have hlen64 : (UScalar.cast .U64 (Slice.len data)).val = data.length := by
    rw [cast_usize_u64, Slice.len_val]
  obtain ⟨end_pos, hend, hendv⟩ := ok_of_spec
    (UScalar.add_spec (x := start_pos) (y := UScalar.cast .U64 (Slice.len data))
      (by rw [u64_max_eq, hlen64]; exact hend_u64))
  rw [hend, bind_ok]
  have hok_early : SliceRunsOk (lwE.view c.recv.early.rows).val c.recv.early.len.val lo hi :=
    runsInv_to_sliceRunsOk hinv_early
  have hnb : Usize.numBits = UScalarTy.Usize.numBits := by simp [Usize.numBits, UScalarTy.numBits]
  have hdata_us : data.length ≤ Usize.max := by
    have := (Slice.len data).hBounds
    rw [Slice.len_val] at this; rw [Usize.max_def, hnb]; omega
  have hloop : ∀ (fuel : Nat) (r : ring.Ring B) (cur : U64) (i : Usize),
      RingWf lwB r →
      (lwB.view r.storage).length = (lwB.view c.recv.buffer.storage).length →
      r.start = c.recv.buffer.start →
      r.len = c.recv.buffer.len →
      ringBytes lwB r = ringBytes lwB c.recv.buffer →
      start_pos.val ≤ cur.val →
      i.val ≤ c.recv.early.len.val →
      c.recv.early.len.val - i.val ≤ fuel →
      ∃ r' cur', arrive.Conn.write_uncovered_loop bR bM eR r c.recv.early.rows
          start_pos data c.recv.next end_pos cur i c.recv.early.len = ok (r', cur') ∧
        RingWf lwB r' ∧
        (lwB.view r'.storage).length = (lwB.view c.recv.buffer.storage).length ∧
        r'.start = c.recv.buffer.start ∧
        r'.len = c.recv.buffer.len ∧
        ringBytes lwB r' = ringBytes lwB c.recv.buffer ∧
        start_pos.val ≤ cur'.val := by
    intro fuel
    induction fuel with
    | zero =>
      intro r cur i hwf hcap hst hlen hrb hcur hi hfuel
      unfold arrive.Conn.write_uncovered_loop
      have hge : ¬ (i < c.recv.early.len) := fun hlt => by have : i.val < c.recv.early.len.val := hlt; omega
      simp only [hge, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨r, cur, rfl, hwf, hcap, hst, hlen, hrb, hcur⟩
    | succ fuel ih =>
      intro r cur i hwf hcap hst hlen hrb hcur hi hfuel
      unfold arrive.Conn.write_uncovered_loop
      by_cases hcond : ((i < c.recv.early.len) && (cur < end_pos)) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hilt : i.val < c.recv.early.len.val := hcond.1
        have hcur_lt : cur.val < end_pos.val := hcond.2
        have hilt_cap : i.val < (lwE.view c.recv.early.rows).length := by
          have := hok_early.le_len; show i.val < (lwE.view c.recv.early.rows).val.length; omega
        rw [lwE.as_ref, bind_ok]
        obtain ⟨run, hrun, -⟩ := ok_of_spec (Slice.index_usize_spec (lwE.view c.recv.early.rows) i hilt_cap)
        rw [hrun, bind_ok]
        have h1v : (1#usize).val = 1 := rfl
        have hi_lt_us : i.val + 1 ≤ Usize.max := by
          have h1 := hilt_cap; have h2 := hcap_early; omega
        obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
          (UScalar.add_spec (x := i) (y := 1#usize) (by rw [usize_max_eq]; omega))
        by_cases hskip : run.«end» <= cur
        · simp only [hskip, ↓reduceIte, hi1, bind_ok]
          exact ih r cur i1 hwf hcap hst hlen hrb hcur (by omega) (by omega)
        · simp only [hskip, ↓reduceIte]
          by_cases hstop : run.start >= end_pos
          · simp only [hstop, ↓reduceIte]
            exact ⟨r, cur, rfl, hwf, hcap, hst, hlen, hrb, hcur⟩
          · have hrs_lt : run.start.val < end_pos.val := by
              have : ¬ end_pos.val ≤ run.start.val := hstop; omega
            simp only [hstop, ↓reduceIte]
            have hr1_step : ∃ r1,
                (if cur < run.start then do
                  let j1 ← cur - c.recv.next
                  let off ← lift (UScalar.cast .Usize j1)
                  let j2 ← cur - start_pos
                  let d_from ← lift (UScalar.cast .Usize j2)
                  let j3 ← run.start - start_pos
                  let d_to ← lift (UScalar.cast .Usize j3)
                  let s1 ← core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice U8) data { start := d_from, «end» := d_to }
                  ring.Ring.write_at bR bM r off s1
                else ok r) = ok r1 ∧
                RingWf lwB r1 ∧
                (lwB.view r1.storage).length = (lwB.view c.recv.buffer.storage).length ∧
                r1.start = c.recv.buffer.start ∧
                r1.len = c.recv.buffer.len ∧
                ringBytes lwB r1 = ringBytes lwB c.recv.buffer := by
              by_cases hgap : cur < run.start
              · have hgapv : cur.val < run.start.val := hgap
                simp only [hgap, ↓reduceIte]
                obtain ⟨j1, hj1, hj1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := cur) (y := c.recv.next) (by omega))
                obtain ⟨j2, hj2, hj2v, -⟩ := ok_of_spec (UScalar.sub_spec (x := cur) (y := start_pos) hcur)
                obtain ⟨j3, hj3, hj3v, -⟩ := ok_of_spec (UScalar.sub_spec (x := run.start) (y := start_pos) (by omega))
                have hj1_us : j1.val ≤ Usize.max := by have := hwf_buf.1; omega
                have hj2_us : j2.val ≤ Usize.max := by omega
                have hj3_us : j3.val ≤ Usize.max := by omega
                have hj1c : (UScalar.cast .Usize j1).val = j1.val := cast_u64_usize j1 hj1_us
                have hj2c : (UScalar.cast .Usize j2).val = j2.val := cast_u64_usize j2 hj2_us
                have hj3c : (UScalar.cast .Usize j3).val = j3.val := cast_u64_usize j3 hj3_us
                obtain ⟨s1, hs1, -, hs1l⟩ := ok_of_spec
                  (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
                    { start := UScalar.cast .Usize j2, «end» := UScalar.cast .Usize j3 } data
                    (by change (UScalar.cast .Usize j2).val ≤ (UScalar.cast .Usize j3).val; omega)
                    (by dsimp only; omega))
                dsimp only at hs1l
                have hrm_eq : (lwB.view r.storage).length - r.len.val =
                    (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val := by
                  rw [hcap, hlen]
                obtain ⟨r1, hr1, hwf1, hcap1, hst1, hlen1, hrb1, -, -⟩ :=
                  ring_write_at_spec lwB r (UScalar.cast .Usize j1) s1 hwf (by rw [hrm_eq]; omega)
                simp only [hj1, hj2, hj3, lift, Slice.index_SliceIndexRangeUsizeSliceInst, hs1, hr1, bind_ok]
                exact ⟨r1, rfl, hwf1, hcap1.trans hcap, hst1.trans hst, hlen1.trans hlen, hrb1.trans hrb⟩
              · simp only [hgap, ↓reduceIte]
                exact ⟨r, rfl, hwf, hcap, hst, hlen, hrb⟩
            obtain ⟨r1, hr1, hwf1, hcap1, hst1, hlen1, hrb1⟩ := hr1_step
            rw [hr1, bind_ok]
            let cur1 : U64 := if run.«end» > cur then run.«end» else cur
            have hcur1_eq : (if run.«end» > cur then ok run.«end» else ok cur) = ok cur1 := by
              by_cases h : run.«end» > cur <;> simp [cur1, h]
            have hcur1_ge : start_pos.val ≤ cur1.val := by
              by_cases h : run.«end» > cur
              · have : cur.val < run.«end».val := h; simp [cur1, h]; omega
              · simp [cur1, h]; exact hcur
            rw [hcur1_eq, bind_ok, hi1, bind_ok]
            exact ih r1 cur1 i1 hwf1 hcap1 hst1 hlen1 hrb1 hcur1_ge (by omega) (by omega)
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact ⟨r, cur, rfl, hwf, hcap, hst, hlen, hrb, hcur⟩
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨r, cur, hlp, hwf_r, hcap_r, hst_r, hlen_r, hrb_r, hcur_ge⟩ :=
    hloop c.recv.early.len.val c.recv.buffer start_pos 0#usize hwf_buf rfl rfl rfl rfl
      (Nat.le_refl _) (Nat.zero_le _) (by omega)
  simp only [hlp, bind_ok, uncurry_apply_pair]
  by_cases htail : cur < end_pos
  · have htailv : cur.val < end_pos.val := htail
    simp only [htail, ↓reduceIte]
    obtain ⟨j2, hj2, hj2v, -⟩ := ok_of_spec (UScalar.sub_spec (x := cur) (y := c.recv.next) (by omega))
    obtain ⟨j3, hj3, hj3v, -⟩ := ok_of_spec (UScalar.sub_spec (x := cur) (y := start_pos) hcur_ge)
    have hj2_us : j2.val ≤ Usize.max := by have := hwf_buf.1; omega
    have hj3_us : j3.val ≤ Usize.max := by omega
    have hj2c : (UScalar.cast .Usize j2).val = j2.val := cast_u64_usize j2 hj2_us
    have hj3c : (UScalar.cast .Usize j3).val = j3.val := cast_u64_usize j3 hj3_us
    obtain ⟨s, hs, -, hsl⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
        { start := UScalar.cast .Usize j3 } data (by dsimp only; omega))
    dsimp only at hsl
    have hrm_r : (lwB.view r.storage).length - r.len.val =
        (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val := by
      rw [hcap_r, hlen_r]
    obtain ⟨r1, hr1, hwf1, hcap1, hst1, hlen1, hrb1, -, -⟩ :=
      ring_write_at_spec lwB r (UScalar.cast .Usize j2) s hwf_r (by rw [hrm_r]; omega)
    simp only [hj2, hj3, lift, Slice.index_SliceIndexRangeFromUsizeSliceInst, hs, hr1, bind_ok]
    exact ⟨{ c with recv := { c.recv with buffer := r1 } }, rfl, rfl,
      hwf1, hcap1.trans hcap_r, hst1.trans hst_r, hlen1.trans hlen_r, hrb1.trans hrb_r⟩
  · simp only [htail, ↓reduceIte]
    exact ⟨{ c with recv := { c.recv with buffer := r } }, rfl, rfl,
      hwf_r, hcap_r, hst_r, hlen_r, hrb_r⟩

theorem arrive_hold_early_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (position : U64) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv.buffer)
    (hinv_early : RunsInv lwE c.recv.early lo hi)
    (hcap_early : (lwE.view c.recv.early.rows).length < Usize.max)
    (hpos_ge : c.recv.next.val ≤ position.val)
    (hlo : lo ≤ position.val)
    (hseg : at_.val + text.val ≤ bytes.length)
    (hhi_fit : c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val) ≤ hi)
    (hhi_u64 : hi ≤ U64.max) :
    ∃ c', arrive.Conn.hold_early bR bM eR eM c at_ text bytes position = ok c' ∧
      c' = { c with
        ack_owed := true
        cold_mask := c'.cold_mask
        recv_cold := c'.recv_cold
        recv := { c.recv with buffer := c'.recv.buffer, early := c'.recv.early } } ∧
      RingWf lwB c'.recv.buffer ∧
      (lwB.view c'.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length ∧
      c'.recv.buffer.start = c.recv.buffer.start ∧
      c'.recv.buffer.len = c.recv.buffer.len ∧
      ringBytes lwB c'.recv.buffer = ringBytes lwB c.recv.buffer ∧
      RunsInv lwE c'.recv.early lo hi ∧
      (lwE.view c'.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  unfold arrive.Conn.hold_early
  obtain ⟨offset, hoff, hoffv, -⟩ := ok_of_spec
    (UScalar.sub_spec (x := position) (y := c.recv.next) hpos_ge)
  obtain ⟨win, hwin, hwinv⟩ := receive_window_spec bR bM eR eM { c with ack_owed := true }
  obtain ⟨rm, hrm, hrmv⟩ := conn_room_spec eR eM lwB { c with ack_owed := true } hwf_buf
  obtain ⟨lim, hlim, hlimv⟩ := min64_spec win rm
  rw [hoff, bind_ok, hwin, bind_ok, hrm, bind_ok, hlim, bind_ok]
  by_cases hge : offset >= lim
  · simp only [hge, ↓reduceIte]
    exact ⟨{ c with ack_owed := true }, rfl, rfl, hwf_buf, rfl, rfl, rfl, rfl, hinv_early, rfl, rfl⟩
  · have hlt : offset.val < lim.val := by
      have : ¬ lim.val ≤ offset.val := hge; omega
    simp only [hge, ↓reduceIte, lift, bind_ok]
    obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := lim) (y := offset) (by omega))
    obtain ⟨cnt, hcnt, hcntv⟩ := min64_spec (UScalar.cast .U64 text) i1
    have htext64 : (UScalar.cast .U64 text).val = text.val := cast_usize_u64 text
    have hlim_le_rm : lim.val ≤ (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val := by
      rw [hlimv, hrmv]; exact Nat.min_le_right _ _
    have hpos_cnt_le : position.val + cnt.val ≤ hi := by omega
    have hnb : Usize.numBits = UScalarTy.Usize.numBits := by simp [Usize.numBits, UScalarTy.numBits]
    have hcnt_le_text : cnt.val ≤ text.val := by rw [hcntv, htext64]; exact Nat.min_le_left _ _
    have hcnt_us : cnt.val ≤ Usize.max := by have := text.hBounds; rw [Usize.max_def, hnb]; omega
    have hcnt_cast : (UScalar.cast .Usize cnt).val = cnt.val := cast_u64_usize cnt hcnt_us
    have hoff_us : offset.val ≤ Usize.max := by have := hwf_buf.1; omega
    have hoff_cast : (UScalar.cast .Usize offset).val = offset.val := cast_u64_usize offset hoff_us
    have hbytes_le : bytes.length ≤ Usize.max := by
      have := (Slice.len bytes).hBounds
      rw [Slice.len_val] at this; rw [Usize.max_def, hnb]; omega
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
      (UScalar.add_spec (x := position) (y := cnt) (by rw [u64_max_eq]; omega))
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec
      (UScalar.add_spec (x := at_) (y := UScalar.cast .Usize cnt) (by rw [usize_max_eq]; omega))
    obtain ⟨s, hs, hsv, hsl⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := at_, «end» := i4 } bytes
        (by change at_.val ≤ i4.val; rw [hi4v]; exact Nat.le_add_right _ _)
        (by dsimp only; omega))
    dsimp only at hsv hsl
    simp only [hi1, hcnt, lift, bind_ok]
    by_cases hz : c.recv.early.len = 0#usize
    · simp only [hz, ↓reduceIte]
      obtain ⟨o, r, hadd, hinv_r, hcap_r⟩ :=
        runs_add_at_spec lwE c.recv.early position i2 lo hi hinv_early hcap_early hlo (by omega)
      simp only [hi2, hadd, bind_ok, uncurry_apply_pair]
      cases o with
      | none =>
        exact ⟨{ c with ack_owed := true, recv := { c.recv with early := r } }, rfl, rfl,
          hwf_buf, rfl, rfl, rfl, rfl, hinv_r, hcap_r, rfl⟩
      | some idx =>
        obtain ⟨r1, hr1, hr1_wf, hr1_cap, hr1_st, hr1_len, hr1_rb, -, -⟩ :=
          ring_write_at_spec lwB c.recv.buffer (UScalar.cast .Usize offset) s hwf_buf (by omega)
        set c1 := { c with
          ack_owed := true
          recv := { c.recv with buffer := r1, early := r }
          recv_cold := { c.recv_cold with early_last := idx } }
        obtain ⟨c', hc', hc'eq, hdef⟩ := refresh_cold_mask_spec bR bM eR eM c1
        dsimp only [c1] at hc'
        simp only [hi4, lift, Slice.index_SliceIndexRangeUsizeSliceInst, hs, hr1, hc', bind_ok]
        refine ⟨c', rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdef⟩
        · rw [hc'eq]
        · rw [hc'eq]; exact hr1_wf
        · rw [hc'eq]; exact hr1_cap
        · rw [hc'eq]; exact hr1_st
        · rw [hc'eq]; exact hr1_len
        · rw [hc'eq]; exact hr1_rb
        · rw [hc'eq]; exact hinv_r
        · rw [hc'eq]; exact hcap_r
    · simp only [hz, ↓reduceIte]
      obtain ⟨c1, hc1, hc1eq, hwf1, hcap1, hst1, hlen1, hrb1⟩ :=
        arrive_write_uncovered_spec lwB lwE { c with ack_owed := true } position s lo hi
          hwf_buf hinv_early hcap_early hpos_ge (by dsimp only; omega) (by omega)
      have hc1_early : c1.recv.early = c.recv.early := by rw [hc1eq]
      obtain ⟨o, r, hadd, hinv_r, hcap_r⟩ :=
        runs_add_at_spec lwE c1.recv.early position i2 lo hi
          (by rw [hc1_early]; exact hinv_early) (by rw [hc1_early]; exact hcap_early) hlo (by omega)
      simp only [hi4, Slice.index_SliceIndexRangeUsizeSliceInst, hs, hc1, hi2, hadd,
        bind_ok, uncurry_apply_pair]
      cases o with
      | none =>
        refine ⟨{ c1 with recv := { c1.recv with early := r } }, rfl, ?_,
          hwf1, hcap1, hst1, hlen1, hrb1, hinv_r, by rw [hcap_r, hc1_early], by rw [hc1eq]⟩
        rw [hc1eq]
      | some idx =>
        set c2 := { c1 with
          recv := { c1.recv with early := r }
          recv_cold := { c1.recv_cold with early_last := idx } }
        obtain ⟨c', hc', hc'eq, hdef⟩ := refresh_cold_mask_spec bR bM eR eM c2
        dsimp only [c2] at hc'
        refine ⟨c', hc', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hc'eq]; dsimp only [c2]; rw [hc1eq]
        · rw [hc'eq]; exact hwf1
        · rw [hc'eq]; exact hcap1
        · rw [hc'eq]; exact hst1
        · rw [hc'eq]; exact hlen1
        · rw [hc'eq]; exact hrb1
        · rw [hc'eq]; exact hinv_r
        · rw [hc'eq]; rw [hcap_r, hc1_early]
        · show (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = _; rw [hdef]; dsimp only [c2]; rw [hc1eq]

/-! ## `arrive.Conn.take_text` -/

private theorem conn_eq_compose_write_join {B E : Type} (x y z : conn.Conn B E)
    (hy : y = { x with recv := { x.recv with buffer := y.recv.buffer } })
    (hz : z = { y with
      ack_owed := true
      cold_mask := z.cold_mask
      recv := { y.recv with next := z.recv.next, buffer := z.recv.buffer, early := z.recv.early } }) :
    z = { x with
      ack_owed := z.ack_owed
      cold_mask := z.cold_mask
      recv := { x.recv with next := z.recv.next, buffer := z.recv.buffer, early := z.recv.early } } := by
  rw [hz, hy]

private theorem take_text_branch_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (from_ cnt offered : Usize) (lo : Nat)
    (hwf_buf : RingWf lwB c.recv.buffer)
    (hinv_early : RunsInv lwE c.recv.early lo
      (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)))
    (hcap_early : (lwE.view c.recv.early.rows).length < Usize.max)
    (hfrom_fit : from_.val + cnt.val ≤ bytes.length)
    (hcnt_rm : cnt.val ≤ (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    (hhi_u64 : c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val) ≤ U64.max) :
    let hi := c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    ∃ c2 taken,
      (if c.recv.early.len = 0#usize then do
        let i5 ← from_ + cnt
        let s ← core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := from_, «end» := i5 }
        let (n, r) ← ring.Ring.write bR bM c.recv.buffer s
        let i6 ← lift (UScalar.cast .U64 n)
        let i7 ← c.recv.next + i6
        ok ({ c with recv := { c.recv with next := i7, buffer := r } }, n)
      else do
        let i5 ← from_ + cnt
        let s ← core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := from_, «end» := i5 }
        let self2 ← arrive.Conn.write_uncovered bR bM eR eM c c.recv.next s
        let r ← ring.Ring.extend bR bM self2.recv.buffer cnt
        let i6 ← lift (UScalar.cast .U64 cnt)
        let i7 ← self2.recv.next + i6
        let b ← arrive.has seg.flags arrive.FIN
        let c' ←
          if (b && (cnt = offered)) && (i7 < self2.recv.edge)
          then ok { self2 with recv := { self2.recv with next := i7, buffer := r } }
          else (arrive.Conn.join_early_held bR bM eR eM { self2 with recv := { self2.recv with next := i7, buffer := r } })
        ok (c', cnt)) = ok (c2, taken) ∧
      c2 = { c with
        ack_owed := c2.ack_owed
        cold_mask := c2.cold_mask
        recv := { c.recv with next := c2.recv.next, buffer := c2.recv.buffer, early := c2.recv.early } } ∧
      (c.ack_owed = true → c2.ack_owed = true) ∧
      RingWf lwB c2.recv.buffer ∧
      (lwB.view c2.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length ∧
      c2.recv.buffer.start = c.recv.buffer.start ∧
      c.recv.next.val ≤ c2.recv.next.val ∧
      c2.recv.next.val + ((lwB.view c2.recv.buffer.storage).length - c2.recv.buffer.len.val) = hi ∧
      RunsInv lwE c2.recv.early lo hi ∧
      (lwE.view c2.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
      (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  intro hi
  have hnb : Usize.numBits = UScalarTy.Usize.numBits := by simp [Usize.numBits, UScalarTy.numBits]
  have hbytes_le : bytes.length ≤ Usize.max := by
    have := (Slice.len bytes).hBounds
    rw [Slice.len_val] at this; rw [Usize.max_def, hnb]; omega
  obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec
    (UScalar.add_spec (x := from_) (y := cnt) (by rw [usize_max_eq]; omega))
  obtain ⟨s, hs, hsv, hsl⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := from_, «end» := i5 } bytes
      (by change from_.val ≤ i5.val; rw [hi5v]; exact Nat.le_add_right _ _)
      (by dsimp only; omega))
  dsimp only at hsv hsl
  by_cases hz : c.recv.early.len = 0#usize
  · simp only [hz, ↓reduceIte]
    obtain ⟨taken, r1, hwr, hr1_wf, hr1_cap, htakv, hr1_st, hr1_len, -, -⟩ :=
      ring_write_spec lwB c.recv.buffer s hwf_buf
    have htak_eq : taken.val = cnt.val := by omega
    have htak64 : (UScalar.cast .U64 taken).val = taken.val := cast_usize_u64 taken
    obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
      (UScalar.add_spec (x := c.recv.next) (y := UScalar.cast .U64 taken) (by rw [u64_max_eq]; omega))
    simp only [hi5, Slice.index_SliceIndexRangeUsizeSliceInst, hs, hwr, hi7, lift, bind_ok, uncurry_apply_pair]
    have hhi_new : i7.val + ((lwB.view r1.storage).length - r1.len.val) = hi := by
      rw [hi7v, hr1_cap, hr1_len, htak64]; dsimp only [hi]; omega
    exact ⟨{ c with recv := { c.recv with next := i7, buffer := r1 } }, taken, rfl, rfl,
      fun h => h, hr1_wf, hr1_cap, hr1_st, by show c.recv.next.val ≤ i7.val; omega, hhi_new, hinv_early, rfl, rfl⟩
  · simp only [hz, ↓reduceIte]
    obtain ⟨c1, hc1, hc1eq, hwf1, hcap1, hst1, hlen1, -⟩ :=
      arrive_write_uncovered_spec lwB lwE c c.recv.next s lo hi
        hwf_buf hinv_early hcap_early (Nat.le_refl _) (by omega) (by omega)
    have hc1_nxt : c1.recv.next = c.recv.next := by rw [hc1eq]
    have hc1_early : c1.recv.early = c.recv.early := by rw [hc1eq]
    obtain ⟨r1, hr1, hr1_st_s, hr1_start, hr1_wf, hr1_len⟩ :=
      ring_extend_spec lwB c1.recv.buffer cnt hwf1
    have hcnt64 : (UScalar.cast .U64 cnt).val = cnt.val := cast_usize_u64 cnt
    obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
      (UScalar.add_spec (x := c1.recv.next) (y := UScalar.cast .U64 cnt) (by rw [u64_max_eq, hc1_nxt]; omega))
    set c1b := { c1 with recv := { c1.recv with next := i7, buffer := r1 } }
    have hr1_cap : (lwB.view r1.storage).length = (lwB.view c.recv.buffer.storage).length := by
      rw [hr1_st_s]; exact hcap1
    have hi7_le_hi : i7.val ≤ hi := by
      dsimp only [hi]; rw [hi7v, hc1_nxt, hcnt64]; omega
    have hi7_room : hi - c1b.recv.next.val ≤ (lwB.view c1b.recv.buffer.storage).length - c1b.recv.buffer.len.val := by
      show hi - i7.val ≤ (lwB.view r1.storage).length - r1.len.val
      dsimp only [hi]; rw [hr1_cap, hr1_len, hlen1, hi7v, hc1_nxt, hcnt64]; omega
    obtain ⟨c2, hc2, hc2eq, hwf2, hst2_eq, hstart2, hinv2, hcapE2, hge2, hle2, hlen2, hdef2⟩ :=
      arrive_join_early_held_spec lwB lwE c1b lo hi hr1_wf
        (by show RunsInv lwE c1.recv.early lo hi; rw [hc1_early]; exact hinv_early)
        (by show (lwE.view c1.recv.early.rows).length < Usize.max; rw [hc1_early]; exact hcap_early)
        (by show i7.val ≤ hi; exact hi7_le_hi) hi7_room
    dsimp only [c1b] at hc2
    simp only [hi5, Slice.index_SliceIndexRangeUsizeSliceInst, hs, hc1, hr1, hi7, arrive_has_spec, lift, bind_ok]
    by_cases hfh : ((((seg.flags &&& arrive.FIN) != 0#u8) && decide (cnt = offered)) && decide (i7 < c1.recv.edge)) = true
    · simp only [hfh, ↓reduceIte, bind_ok]
      have hc1b_hi : i7.val + ((lwB.view r1.storage).length - r1.len.val) = hi := by
        dsimp only [hi]; rw [hr1_cap, hr1_len, hlen1, hi7v, hc1_nxt, hcnt64]; omega
      have hc1b_eq : c1b = { c with
          ack_owed := c1b.ack_owed
          cold_mask := c1b.cold_mask
          recv := { c.recv with next := c1b.recv.next, buffer := c1b.recv.buffer, early := c1b.recv.early } } := by
        dsimp only [c1b]; rw [hc1eq]
      refine ⟨c1b, cnt, rfl, hc1b_eq, fun h => by dsimp only [c1b]; rw [hc1eq]; exact h, hr1_wf, hr1_cap,
        hr1_start.trans hst1, by show c.recv.next.val ≤ i7.val; rw [hi7v, hc1_nxt]; omega,
        hc1b_hi, by show RunsInv lwE c1.recv.early lo hi; rw [hc1_early]; exact hinv_early,
        by show (lwE.view c1.recv.early.rows).length = _; rw [hc1_early],
        by show (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = _; rw [hc1eq]⟩
    · simp only [hfh, Bool.false_eq_true, ↓reduceIte, hc2, bind_ok]
      have hc2_cap : (lwB.view c2.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length := by
        rw [hst2_eq]; exact hr1_cap
      have hc2_hi : c2.recv.next.val + ((lwB.view c2.recv.buffer.storage).length - c2.recv.buffer.len.val) = hi := by
        have hwf2_len : c2.recv.buffer.len.val ≤ (lwB.view c2.recv.buffer.storage).length := hwf2.2.1
        have hc1b_len : c1b.recv.buffer.len = r1.len := rfl
        have hc1b_nxt : c1b.recv.next = i7 := rfl
        rw [hc2_cap] at hwf2_len ⊢
        rw [hlen2, hc1b_len, hc1b_nxt] at hwf2_len ⊢
        rw [hc1b_nxt] at hge2
        have hbase : i7.val + ((lwB.view c.recv.buffer.storage).length - r1.len.val) = hi := by
          dsimp only [hi]; rw [hi7v, hc1_nxt, hr1_len, hlen1, hcnt64]; omega
        omega
      have hc2_eq_c : c2 = { c with
          ack_owed := c2.ack_owed
          cold_mask := c2.cold_mask
          recv := { c.recv with next := c2.recv.next, buffer := c2.recv.buffer, early := c2.recv.early } } := by
        have hc2_from_c1 : c2 = { c1 with
            ack_owed := true
            cold_mask := c2.cold_mask
            recv := { c1.recv with next := c2.recv.next, buffer := c2.recv.buffer, early := c2.recv.early } } := by
          rw [hc2eq]
        exact conn_eq_compose_write_join c c1 c2 hc1eq hc2_from_c1
      refine ⟨c2, cnt, rfl, hc2_eq_c, fun _ => by rw [hc2eq], hwf2, hc2_cap,
        by rw [hstart2]; exact hr1_start.trans hst1,
        by have : i7.val ≤ c2.recv.next.val := hge2; rw [hi7v, hc1_nxt] at this; omega,
        hc2_hi, hinv2, by rw [hcapE2]; show (lwE.view c1.recv.early.rows).length = _; rw [hc1_early],
        by rw [hdef2]; show (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) = _; rw [hc1eq]⟩

theorem arrive_take_text_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position : U64) (lo : Nat)
    (hwf_buf : RingWf lwB c.recv.buffer)
    (hinv_early : RunsInv lwE c.recv.early lo
      (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)))
    (hcap_early : (lwE.view c.recv.early.rows).length < Usize.max)
    (hlo : lo ≤ c.recv.next.val)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (hskip_bound : c.recv.next.val - position.val ≤ Usize.max)
    (hhi_u64 : c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val) ≤ U64.max) :
    ∃ whole c', arrive.Conn.take_text bR bM eR eM c seg bytes position = ok (whole, c') ∧
      c' = { c with
        ack_owed := c'.ack_owed
        changed := c'.changed
        cold_mask := c'.cold_mask
        timers := c'.timers
        recv_cold := c'.recv_cold
        recv := { c.recv with
          next := c'.recv.next
          buffer := c'.recv.buffer
          early := c'.recv.early
          unacknowledged := c'.recv.unacknowledged } } ∧
      RingWf lwB c'.recv.buffer ∧
      (lwB.view c'.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length ∧
      c'.recv.buffer.start = c.recv.buffer.start ∧
      c.recv.next.val ≤ c'.recv.next.val ∧
      c'.recv.next.val + ((lwB.view c'.recv.buffer.storage).length - c'.recv.buffer.len.val) =
        c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val) ∧
      RunsInv lwE c'.recv.early lo
        (c'.recv.next.val + ((lwB.view c'.recv.buffer.storage).length - c'.recv.buffer.len.val)) ∧
      (lwE.view c'.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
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
       c'.timers = c.timers) := by
  unfold arrive.Conn.take_text
  set hi := c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val) with hhi_def
  by_cases hgt : position > c.recv.next
  · have hgtv : c.recv.next.val < position.val := hgt
    simp only [hgt, ↓reduceIte]
    obtain ⟨c1, hc1, hc1eq, hwf1, hcap1, hst1, hlen1, -, hinv1, hcapE1, hdef1⟩ :=
      arrive_hold_early_spec lwB lwE c seg.at seg.text bytes position lo hi
        hwf_buf hinv_early hcap_early (by omega) (by omega) hseg (Nat.le_refl _) hhi_u64
    rw [hc1, bind_ok]
    have hhi_eq : c1.recv.next.val + ((lwB.view c1.recv.buffer.storage).length - c1.recv.buffer.len.val) = hi := by
      rw [hc1eq]; dsimp only; rw [hcap1, hlen1]
    refine ⟨false, c1, rfl, ?_, hwf1, hcap1, hst1, ?_, hhi_eq, ?_, hcapE1, hdef1,
      fun _ => by rw [hc1eq], ?_, ?_, ?_, ?_, Or.inr (by rw [hc1eq])⟩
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
      exact ⟨decide (skip = seg.text), { c with ack_owed := true }, rfl, rfl,
        hwf_buf, rfl, rfl, Nat.le_refl _, rfl, hinv_early, rfl, rfl, fun _ => rfl,
        rfl, rfl, rfl, rfl, Or.inr rfl⟩
    · have hsk_lt : skip.val < seg.text.val := by
        have : ¬ seg.text.val ≤ skip.val := hsk; omega
      simp only [hsk, ↓reduceIte]
      obtain ⟨win, hwin, hwinv⟩ := receive_window_spec bR bM eR eM c
      obtain ⟨off, hoff, hoffv, -⟩ := ok_of_spec
        (UScalar.sub_spec (x := seg.text) (y := skip) (by omega))
      obtain ⟨i2, hi2, hi2v⟩ := min64_spec (UScalar.cast .U64 off) win
      obtain ⟨rm, hrm, hrmv⟩ := conn_room_spec eR eM lwB c hwf_buf
      obtain ⟨i4, hi4, hi4v⟩ := min64_spec i2 rm
      have hoff64 : (UScalar.cast .U64 off).val = off.val := cast_usize_u64 off
      have hi4_le_off : i4.val ≤ off.val := by
        calc i4.val = min i2.val rm.val := hi4v
          _ ≤ i2.val := Nat.min_le_left _ _
          _ = min (UScalar.cast .U64 off).val win.val := hi2v
          _ ≤ off.val := by rw [hoff64]; exact Nat.min_le_left _ _
      have hi4_le_rm : i4.val ≤ (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val := by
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
      obtain ⟨c2, taken, hbr, hc2eq, hack2, hwf2, hcap2, hstart2, hge2, hhi2, hinv2, hcapE2, hdef2⟩ :=
        take_text_branch_spec lwB lwE c seg bytes from_ cnt off lo hwf_buf hinv_early hcap_early
          (by omega) (by omega) hhi_u64
      obtain ⟨c3, hc3, hc3eq, hack3, hrt3, htw3, hper3, hidle3, hwake3, -⟩ :=
        arrive_text_taken_spec bR bM eR eM { c2 with changed := true }
      dsimp only [cnt] at hbr
      simp only [hwin, hoff, hi2, hrm, hi4, hfrom, lift, bind_ok]
      simp only [lift, bind_ok] at hbr
      simp only [hbr, hc3, bind_ok, uncurry_apply_pair]
      have hc3_cap : (lwB.view c3.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length := by
        rw [hc3eq]; exact hcap2
      have hc3_hi : c3.recv.next.val + ((lwB.view c3.recv.buffer.storage).length - c3.recv.buffer.len.val) = hi := by
        have hlen3 : c3.recv.buffer.len = c2.recv.buffer.len := by rw [hc3eq]
        have hnxt3 : c3.recv.next = c2.recv.next := by rw [hc3eq]
        rw [hcap2] at hhi2
        rw [hc3_cap, hlen3, hnxt3, hhi_def]; exact hhi2
      have hc3_conn : c3 = { c with
          ack_owed := c3.ack_owed
          changed := c3.changed
          cold_mask := c3.cold_mask
          timers := c3.timers
          recv_cold := c3.recv_cold
          recv := { c.recv with
            next := c3.recv.next
            buffer := c3.recv.buffer
            early := c3.recv.early
            unacknowledged := c3.recv.unacknowledged } } := by
        have h1 : ∀ (x y z : conn.Conn B E),
            z = { y with
              ack_owed := z.ack_owed
              changed := z.changed
              timers := z.timers
              recv := { y.recv with unacknowledged := z.recv.unacknowledged } } →
            y = { x with
              ack_owed := y.ack_owed
              cold_mask := y.cold_mask
              recv := { x.recv with next := y.recv.next, buffer := y.recv.buffer, early := y.recv.early } } →
            z = { x with
              ack_owed := z.ack_owed
              changed := z.changed
              cold_mask := z.cold_mask
              timers := z.timers
              recv_cold := z.recv_cold
              recv := { x.recv with
                next := z.recv.next
                buffer := z.recv.buffer
                early := z.recv.early
                unacknowledged := z.recv.unacknowledged } } := by
          intro x y z hz hy
          rw [hz, hy]
        have hz : c3 = { c2 with
            ack_owed := c3.ack_owed
            changed := c3.changed
            timers := c3.timers
            recv := { c2.recv with unacknowledged := c3.recv.unacknowledged } } := by
          rw [hc3eq]
        have hy : c2 = { c with
            ack_owed := c2.ack_owed
            cold_mask := c2.cold_mask
            recv := { c.recv with next := c2.recv.next, buffer := c2.recv.buffer, early := c2.recv.early } } := by
          rw [hc2eq]
        exact h1 c c2 c3 hz hy
      refine ⟨decide (taken = off), c3, rfl, hc3_conn, ?_, hc3_cap, ?_, ?_, hc3_hi, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [hc3eq]; exact hwf2
      · rw [hc3eq]; exact hstart2
      · rw [hc3eq]; exact hge2
      · rw [hc3_hi, hc3eq]; exact hinv2
      · rw [hc3eq]; exact hcapE2
      · rw [hc3eq]; exact hdef2
      · intro ha; exact hack3 (hack2 ha)
      · rw [hrt3]; dsimp only; rw [hc2eq]
      · rw [htw3]; dsimp only; rw [hc2eq]
      · rw [hper3]; dsimp only; rw [hc2eq]
      · rw [hidle3]; dsimp only; rw [hc2eq]
      · rcases hwake3 with hw | hw
        · exact Or.inl hw
        · right; rw [hw]; dsimp only; rw [hc2eq]

/-! ## `arrive.Conn.arrive_text` (non-FIN segments, Phase 2) -/

theorem arrive_text_nofin_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (lo : Nat)
    (hno_fin : (seg.flags &&& arrive.FIN) = 0#u8)
    (hne_synr : c.state ≠ .SynReceived)
    (hwf_tx : RingWf lwB c.send.buffer)
    (hwf_rx : RingWf lwB c.recv.buffer)
    (hinv_early : RunsInv lwE c.recv.early lo
      (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)))
    (hcap_early : (lwE.view c.recv.early.rows).length < Usize.max)
    (hlo : lo ≤ c.recv.next.val)
    (hnext_lt : c.recv.next.val < 2 ^ 62)
    (hseg : seg.at.val + seg.text.val ≤ bytes.length)
    (hhi_u64 : c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val) ≤ U64.max) :
    ∃ c', arrive.Conn.arrive_text bR bM eR eM c seg bytes = ok c' ∧
      RingWf lwB c'.send.buffer ∧
      RingWf lwB c'.recv.buffer ∧
      (lwB.view c'.send.buffer.storage).length = (lwB.view c.send.buffer.storage).length ∧
      (lwB.view c'.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length ∧
      (lwE.view c'.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      (c'.state = .Closed ∨
        (c' = { c with
          ack_owed := c'.ack_owed
          changed := c'.changed
          cold_mask := c'.cold_mask
          timers := c'.timers
          reports := c'.reports
          recv_cold := c'.recv_cold
          recv := { c.recv with
            next := c'.recv.next
            urgent := c'.recv.urgent
            buffer := c'.recv.buffer
            early := c'.recv.early
            unacknowledged := c'.recv.unacknowledged } } ∧
         c'.recv.next.val < seq.LIMIT.val ∧
         c.recv.next.val ≤ c'.recv.next.val ∧
         c'.recv.next.val + ((lwB.view c'.recv.buffer.storage).length - c'.recv.buffer.len.val) =
           c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val) ∧
         RunsInv lwE c'.recv.early lo
           (c'.recv.next.val + ((lwB.view c'.recv.buffer.storage).length - c'.recv.buffer.len.val)) ∧
         (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
           (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
         (c.ack_owed = true → c'.ack_owed = true) ∧
         (c.reports.pending = true → c'.reports.pending = true) ∧
         c'.timers.retransmit = c.timers.retransmit ∧
         c'.timers.time_wait = c.timers.time_wait ∧
         c'.timers.persist = c.timers.persist ∧
         c'.timers.idle = c.timers.idle ∧
         (c'.timers.wake.val =
           min c'.timers.retransmit.val
             (min c'.timers.ack.val (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))) ∨
          c'.timers = c.timers))) := by
  unfold arrive.Conn.arrive_text
  obtain ⟨pos, hpos, hposv⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq hnext_lt)
  have hskip_bound : c.recv.next.val - pos.val ≤ Usize.max := by
    have h231 : 2 ^ 31 ≤ Usize.max := by
      rw [Usize.max_def]
      rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at hposv
    split at hposv <;> omega
  have hstep : ∀ (s : conn.State) (takes_text : Bool), s = c.state →
      ∃ c', (do
        let position ← seq.lift_seq c.recv.next seg.seq
        let b ← arrive.has seg.flags arrive.URG
        let self1 ← if (b && takes_text) && decide (¬ c.recv.fin = true) then
          arrive.Conn.note_urgent bR bM eR eM { c with state := s } seg c.recv.next
        else ok { c with state := s }
        let (self2, whole) ← if takes_text && (seg.text > 0#usize) then do
          let (whole1, self3) ← arrive.Conn.take_text bR bM eR eM self1 seg bytes position
          ok (self3, whole1)
        else
          if takes_text then do
            let (b1, b2) ←
              if position = self1.recv.next then ok (self1.ack_owed, true)
              else do
                let b3 ← arrive.has seg.flags arrive.FIN
                let b4 ← if b3 && (position > self1.recv.next) then ok true else ok self1.ack_owed
                ok (b4, false)
            ok ({ self1 with ack_owed := b1 }, b2)
          else ok (self1, true)
        let b1 ← arrive.has seg.flags arrive.FIN
        let self3 ← if b1 && whole then
          if self2.recv.fin || (self2.recv.next < self2.recv.edge) then
            arrive.Conn.arrive_fin bR bM eR eM self2
          else ok { self2 with ack_owed := true }
        else ok self2
        if self3.recv.next >= seq.LIMIT then arrive.Conn.reset bR bM eR eM self3 else ok self3) = ok c' ∧
      RingWf lwB c'.send.buffer ∧ RingWf lwB c'.recv.buffer ∧
      (lwB.view c'.send.buffer.storage).length = (lwB.view c.send.buffer.storage).length ∧
      (lwB.view c'.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length ∧
      (lwE.view c'.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      (c'.state = .Closed ∨
        (c' = { c with
          ack_owed := c'.ack_owed
          changed := c'.changed
          cold_mask := c'.cold_mask
          timers := c'.timers
          reports := c'.reports
          recv_cold := c'.recv_cold
          recv := { c.recv with
            next := c'.recv.next
            urgent := c'.recv.urgent
            buffer := c'.recv.buffer
            early := c'.recv.early
            unacknowledged := c'.recv.unacknowledged } } ∧
         c'.recv.next.val < seq.LIMIT.val ∧
         c.recv.next.val ≤ c'.recv.next.val ∧
         c'.recv.next.val + ((lwB.view c'.recv.buffer.storage).length - c'.recv.buffer.len.val) =
           c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val) ∧
         RunsInv lwE c'.recv.early lo
           (c'.recv.next.val + ((lwB.view c'.recv.buffer.storage).length - c'.recv.buffer.len.val)) ∧
         (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
           (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
         (c.ack_owed = true → c'.ack_owed = true) ∧
         (c.reports.pending = true → c'.reports.pending = true) ∧
         c'.timers.retransmit = c.timers.retransmit ∧
         c'.timers.time_wait = c.timers.time_wait ∧
         c'.timers.persist = c.timers.persist ∧
         c'.timers.idle = c.timers.idle ∧
         (c'.timers.wake.val =
           min c'.timers.retransmit.val
             (min c'.timers.ack.val (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))) ∨
          c'.timers = c.timers))) := by
    intro s takes_text hs
    subst hs
    have hrec_id : { c with state := c.state } = c := rfl
    simp only [hpos, arrive_has_spec, hrec_id, bind_ok]
    have hurg_step : ∃ c1,
        (if (((seg.flags &&& arrive.URG) != 0#u8) && takes_text) && decide (¬ c.recv.fin = true) then
          arrive.Conn.note_urgent bR bM eR eM c seg c.recv.next
        else ok c) = ok c1 ∧
        c1 = { c with
          recv := { c.recv with urgent := c1.recv.urgent }
          reports := c1.reports
          recv_cold := c1.recv_cold
          cold_mask := c1.cold_mask } ∧
        (c1.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        (c.reports.pending = true → c1.reports.pending = true) := by
      by_cases hu : ((((seg.flags &&& arrive.URG) != 0#u8) && takes_text) && decide (¬ c.recv.fin = true)) = true
      · simp only [hu, ↓reduceIte]
        exact arrive_note_urgent_spec bR bM eR eM c seg c.recv.next
          (by have := hwf_rx.1; have := hwf_rx.2.1; omega) hnext_lt
      · simp only [hu, Bool.false_eq_true, ↓reduceIte]
        exact ⟨c, rfl, rfl, rfl, fun h => h⟩
    obtain ⟨c1, hc1, hc1eq, hdef1, hrep1⟩ := hurg_step
    rw [hc1, bind_ok]
    have hc1_st : c1.state = c.state := by rw [hc1eq]
    have hc1_tx : c1.send = c.send := by rw [hc1eq]
    have hc1_sacked : c1.sacked = c.sacked := by rw [hc1eq]
    have hc1_next : c1.recv.next = c.recv.next := by rw [hc1eq]
    have hc1_buf : c1.recv.buffer = c.recv.buffer := by rw [hc1eq]
    have hc1_early : c1.recv.early = c.recv.early := by rw [hc1eq]
    have hc1_ack : c1.ack_owed = c.ack_owed := by rw [hc1eq]
    have hc1_tm : c1.timers = c.timers := by rw [hc1eq]
    have hfin_post : ∀ (c2 : conn.Conn B E) (whole : Bool),
        c2 = { c with
          ack_owed := c2.ack_owed
          changed := c2.changed
          cold_mask := c2.cold_mask
          timers := c2.timers
          reports := c2.reports
          recv_cold := c2.recv_cold
          recv := { c.recv with
            next := c2.recv.next
            urgent := c2.recv.urgent
            buffer := c2.recv.buffer
            early := c2.recv.early
            unacknowledged := c2.recv.unacknowledged } } →
        RingWf lwB c2.recv.buffer →
        (lwB.view c2.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length →
        c.recv.next.val ≤ c2.recv.next.val →
        c2.recv.next.val + ((lwB.view c2.recv.buffer.storage).length - c2.recv.buffer.len.val) =
          c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val) →
        RunsInv lwE c2.recv.early lo
          (c2.recv.next.val + ((lwB.view c2.recv.buffer.storage).length - c2.recv.buffer.len.val)) →
        (lwE.view c2.recv.early.rows).length = (lwE.view c.recv.early.rows).length →
        (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (c.cold_mask.val &&& conn.COLD_DEFERRED.val) →
        (c.ack_owed = true → c2.ack_owed = true) →
        (c.reports.pending = true → c2.reports.pending = true) →
        c2.timers.retransmit = c.timers.retransmit →
        c2.timers.time_wait = c.timers.time_wait →
        c2.timers.persist = c.timers.persist →
        c2.timers.idle = c.timers.idle →
        (c2.timers.wake.val =
          min c2.timers.retransmit.val
            (min c2.timers.ack.val (min c2.timers.time_wait.val (min c2.timers.persist.val c2.timers.idle.val))) ∨
         c2.timers = c.timers) →
        ∃ c', (if c2.recv.next >= seq.LIMIT then arrive.Conn.reset bR bM eR eM c2 else ok c2) = ok c' ∧
          RingWf lwB c'.send.buffer ∧ RingWf lwB c'.recv.buffer ∧
          (lwB.view c'.send.buffer.storage).length = (lwB.view c.send.buffer.storage).length ∧
          (lwB.view c'.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length ∧
          (lwE.view c'.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
          (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
          (c'.state = .Closed ∨
            (c' = { c with
              ack_owed := c'.ack_owed
              changed := c'.changed
              cold_mask := c'.cold_mask
              timers := c'.timers
              reports := c'.reports
              recv_cold := c'.recv_cold
              recv := { c.recv with
                next := c'.recv.next
                urgent := c'.recv.urgent
                buffer := c'.recv.buffer
                early := c'.recv.early
                unacknowledged := c'.recv.unacknowledged } } ∧
             c'.recv.next.val < seq.LIMIT.val ∧
             c.recv.next.val ≤ c'.recv.next.val ∧
             c'.recv.next.val + ((lwB.view c'.recv.buffer.storage).length - c'.recv.buffer.len.val) =
               c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val) ∧
             RunsInv lwE c'.recv.early lo
               (c'.recv.next.val + ((lwB.view c'.recv.buffer.storage).length - c'.recv.buffer.len.val)) ∧
             (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
               (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
             (c.ack_owed = true → c'.ack_owed = true) ∧
             (c.reports.pending = true → c'.reports.pending = true) ∧
             c'.timers.retransmit = c.timers.retransmit ∧
             c'.timers.time_wait = c.timers.time_wait ∧
             c'.timers.persist = c.timers.persist ∧
             c'.timers.idle = c.timers.idle ∧
             (c'.timers.wake.val =
               min c'.timers.retransmit.val
                 (min c'.timers.ack.val (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))) ∨
              c'.timers = c.timers))) := by
      intro c2 whole hc2eq hwf2 hcap2 hge2 hhi2 hinv2 hcapE2 hdef2 hack2 hrep2
        hrt2 htw2 hper2 hidle2 hwake2
      have hc2_st : c2.state = c.state := by rw [hc2eq]
      have hc2_tx : c2.send.buffer = c.send.buffer := by rw [hc2eq]
      have hc2_sacked : c2.sacked = c.sacked := by rw [hc2eq]
      by_cases hlim : c2.recv.next >= seq.LIMIT
      · simp only [hlim, ↓reduceIte]
        obtain ⟨c3, hc3, hst3, -, -, -, -, -, -, -, -, -, -, hwf_tx3, hwf_rx3, htx3, hrx3, he3, hs3, -, -, -, -⟩ :=
          arrive_reset_sync_spec lwB lwE c2 (by rw [hc2_st]; exact hne_synr)
            (by rw [hc2_tx]; exact hwf_tx) hwf2
        exact ⟨c3, hc3, hwf_tx3, hwf_rx3,
          by rw [htx3, hc2_tx], by rw [hrx3]; exact hcap2, by rw [he3]; exact hcapE2, by rw [hs3, hc2_sacked],
          Or.inl hst3⟩
      · have hlt_lim : c2.recv.next.val < seq.LIMIT.val := by
          have : ¬ seq.LIMIT.val ≤ c2.recv.next.val := hlim; omega
        simp only [hlim, ↓reduceIte]
        exact ⟨c2, rfl, by rw [hc2_tx]; exact hwf_tx, hwf2, by rw [hc2_tx], hcap2, hcapE2,
          by rw [hc2_sacked], Or.inr ⟨hc2eq, hlt_lim, hge2, hhi2, hinv2, hdef2, hack2, hrep2,
            hrt2, htw2, hper2, hidle2, hwake2⟩⟩
    simp only [hno_fin, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
    by_cases ht : (takes_text && decide (seg.text > 0#usize)) = true
    · simp only [ht, ↓reduceIte]
      obtain ⟨whole, c2, htk, hc2eq, hwf2, hcap2, -, hge2, hhi2, hinv2, hcapE2, hdef2, hack2,
        hrt2, htw2, hper2, hidle2, hwake2⟩ :=
        arrive_take_text_spec lwB lwE c1 seg bytes pos lo
          (by rw [hc1_buf]; exact hwf_rx)
          (by rw [hc1_early, hc1_next, hc1_buf]; exact hinv_early)
          (by rw [hc1_early]; exact hcap_early)
          (by rw [hc1_next]; exact hlo)
          hseg (by rw [hc1_next]; exact hskip_bound)
          (by rw [hc1_next, hc1_buf]; exact hhi_u64)
      simp only [htk, bind_ok, uncurry_apply_pair]
      exact hfin_post c2 whole (by rw [hc2eq]; dsimp only; rw [hc1eq])
        hwf2 (by rw [hcap2, hc1_buf]) (by rw [hc1_next] at hge2; exact hge2)
        (by rw [hhi2, hc1_next, hc1_buf]) hinv2 (by rw [hcapE2, hc1_early]) (by rw [hdef2, hdef1])
        (fun ha => hack2 (by rw [hc1_ack]; exact ha))
        (fun hr => by rw [hc2eq]; exact hrep1 hr)
        (by rw [hrt2, hc1_tm]) (by rw [htw2, hc1_tm]) (by rw [hper2, hc1_tm]) (by rw [hidle2, hc1_tm])
        (by rcases hwake2 with hw | hw; exact Or.inl hw; right; rw [hw, hc1_tm])
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      cases takes_text
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
        exact hfin_post c1 true (by rw [hc1eq]) (by rw [hc1_buf]; exact hwf_rx) (by rw [hc1_buf])
          (by rw [hc1_next]) (by rw [hc1_next, hc1_buf])
          (by rw [hc1_early, hc1_next, hc1_buf]; exact hinv_early) (by rw [hc1_early]) hdef1
          (fun ha => by rw [hc1_ack]; exact ha) hrep1
          (by rw [hc1_tm]) (by rw [hc1_tm]) (by rw [hc1_tm]) (by rw [hc1_tm]) (Or.inr hc1_tm)
      · simp only [↓reduceIte]
        by_cases hp : pos = c1.recv.next
        · simp only [hp, ↓reduceIte, bind_ok, uncurry_apply_pair]
          exact hfin_post c1 true (by rw [hc1eq]) (by rw [hc1_buf]; exact hwf_rx) (by rw [hc1_buf])
            (by rw [hc1_next]) (by rw [hc1_next, hc1_buf])
            (by rw [hc1_early, hc1_next, hc1_buf]; exact hinv_early) (by rw [hc1_early]) hdef1
            (fun ha => by rw [hc1_ack]; exact ha) hrep1
            (by rw [hc1_tm]) (by rw [hc1_tm]) (by rw [hc1_tm]) (by rw [hc1_tm]) (Or.inr hc1_tm)
        · simp only [hp, ↓reduceIte, bind_ok, uncurry_apply_pair]
          exact hfin_post c1 false (by rw [hc1eq]) (by rw [hc1_buf]; exact hwf_rx) (by rw [hc1_buf])
            (by rw [hc1_next]) (by rw [hc1_next, hc1_buf])
            (by rw [hc1_early, hc1_next, hc1_buf]; exact hinv_early) (by rw [hc1_early]) hdef1
            (fun ha => by rw [hc1_ack]; exact ha) hrep1
            (by rw [hc1_tm]) (by rw [hc1_tm]) (by rw [hc1_tm]) (by rw [hc1_tm]) (Or.inr hc1_tm)
  cases hst : c.state <;> simp only [bind_ok, uncurry_apply_pair]
  · simpa [hst] using hstep _ false hst.symm
  · simpa [hst] using hstep _ false hst.symm
  · simpa [hst] using hstep _ false hst.symm
  · exact absurd hst hne_synr
  · simpa [hst] using hstep _ true hst.symm
  · simpa [hst] using hstep _ true hst.symm
  · simpa [hst] using hstep _ true hst.symm
  · simpa [hst] using hstep _ false hst.symm
  · simpa [hst] using hstep _ false hst.symm
  · simpa [hst] using hstep _ false hst.symm
  · simpa [hst] using hstep _ false hst.symm

#print axioms cast_u64_usize
#print axioms runsInv_mono_hi
#print axioms arrive_close_row_spec
#print axioms arrive_reset_sync_spec
#print axioms arrive_join_early_held_spec
#print axioms arrive_write_uncovered_spec
#print axioms arrive_hold_early_spec
#print axioms arrive_take_text_spec
#print axioms arrive_text_nofin_spec

end TcpLayerTopDataArriveText
