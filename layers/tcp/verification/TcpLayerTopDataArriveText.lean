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
        ack_owed := false
        changed := true
        cold_mask := c'.cold_mask
        timers := conn.Timers.NONE
        send := { c.send with fin := .None } } ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  unfold arrive.Conn.close_row
  simp only [lift, bind_ok]
  refine ⟨{ c with
    state := .Closed
    ack_owed := false
    changed := true
    cold_mask := c.cold_mask &&& ~~~conn.COLD_DEFERRED
    timers := conn.Timers.NONE
    send := { c.send with fin := .None } }, rfl, rfl, ?_⟩
  have hdef : conn.COLD_DEFERRED.val = 4 := by unfold conn.COLD_DEFERRED; decide
  have hnot : (~~~conn.COLD_DEFERRED).val = 251 := by unfold conn.COLD_DEFERRED; decide
  rw [UScalar.val_and, hnot, hdef, Nat.and_assoc]
  have h0 : 251 &&& 4 = 0 := by decide
  rw [h0, Nat.and_zero]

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
    obtain ⟨c2, hc2, hc2eq, hdef2⟩ := arrive_close_row_spec bR bM eR eM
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
  obtain ⟨end_, r, hreach, hcap_r, hle_next, hle_hi, hinv_r⟩ :=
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

theorem arrive_join_early_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv.buffer)
    (hinv_early : RunsInv lwE c.recv.early lo hi)
    (hcap_early : (lwE.view c.recv.early.rows).length < Usize.max)
    (hnext_le : c.recv.next.val ≤ hi)
    (hhi_room : hi - c.recv.next.val ≤ (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val) :
    ∃ c', arrive.Conn.join_early bR bM eR eM c = ok c' ∧
      c' = { c with
        ack_owed := c'.ack_owed
        cold_mask := c'.cold_mask
        recv := { c.recv with next := c'.recv.next, buffer := c'.recv.buffer, early := c'.recv.early } } ∧
      (c.ack_owed = true → c'.ack_owed = true) ∧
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
  unfold arrive.Conn.join_early
  by_cases hz : c.recv.early.len = 0#usize
  · simp only [hz, ↓reduceIte]
    exact ⟨c, rfl, rfl, fun h => h, hwf_buf, rfl, rfl, hinv_early, rfl,
      Nat.le_refl _, hnext_le, by simp, rfl⟩
  · simp only [hz, ↓reduceIte]
    obtain ⟨c', hc', hceq, hwf', hst', hstart', hinv', hcap', hge, hle, hlen, hdef⟩ :=
      arrive_join_early_held_spec lwB lwE c lo hi hwf_buf hinv_early hcap_early hnext_le hhi_room
    exact ⟨c', hc', by rw [hceq], fun _ => by rw [hceq], hwf', hst', hstart', hinv', hcap', hge, hle, hlen, hdef⟩

/-! ## `arrive.Conn.hold_early` -/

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
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
      (UScalar.add_spec (x := position) (y := cnt) (by rw [u64_max_eq]; omega))
    obtain ⟨o, r, hadd, hinv_r, hcap_r⟩ :=
      runs_add_at_spec lwE c.recv.early position i2 lo hi hinv_early hcap_early hlo (by omega)
    simp only [hi1, hcnt, hi2, hadd, bind_ok, uncurry_apply_pair]
    cases o with
    | none =>
      exact ⟨{ c with ack_owed := true, recv := { c.recv with early := r } }, rfl, rfl,
        hwf_buf, rfl, rfl, rfl, rfl, hinv_r, hcap_r, rfl⟩
    | some idx =>
      simp only [lift, bind_ok]
      have hnb : Usize.numBits = UScalarTy.Usize.numBits := by simp [Usize.numBits, UScalarTy.numBits]
      have hcnt_le_text : cnt.val ≤ text.val := by rw [hcntv, htext64]; exact Nat.min_le_left _ _
      have hcnt_us : cnt.val ≤ Usize.max := by have := text.hBounds; rw [Usize.max_def, hnb]; omega
      have hcnt_cast : (UScalar.cast .Usize cnt).val = cnt.val := cast_u64_usize cnt hcnt_us
      have hoff_us : offset.val ≤ Usize.max := by have := hwf_buf.1; omega
      have hoff_cast : (UScalar.cast .Usize offset).val = offset.val := cast_u64_usize offset hoff_us
      have hbytes_le : bytes.length ≤ Usize.max := by
        have := (Slice.len bytes).hBounds
        rw [Slice.len_val] at this; rw [Usize.max_def, hnb]; omega
      obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec
        (UScalar.add_spec (x := at_) (y := UScalar.cast .Usize cnt) (by rw [usize_max_eq]; omega))
      obtain ⟨s, hs, hsv, hsl⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          { start := at_, «end» := i4 } bytes
          (by change at_.val ≤ i4.val; rw [hi4v]; exact Nat.le_add_right _ _)
          (by dsimp only; omega))
      dsimp only at hsv hsl
      obtain ⟨r1, hr1, hr1_wf, hr1_cap, hr1_st, hr1_len, hr1_rb, -, -⟩ :=
        ring_write_at_spec lwB c.recv.buffer (UScalar.cast .Usize offset) s hwf_buf (by omega)
      set c1 := { c with
        ack_owed := true
        recv := { c.recv with buffer := r1, early := r }
        recv_cold := { c.recv_cold with early_last := idx } }
      obtain ⟨c', hc', hc'eq, hdef⟩ := refresh_cold_mask_spec bR bM eR eM c1
      dsimp only [c1] at hc'
      simp only [hi4, Slice.index_SliceIndexRangeUsizeSliceInst, hs, hr1, hc', bind_ok]
      refine ⟨c', rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdef⟩
      · rw [hc'eq]
      · rw [hc'eq]; exact hr1_wf
      · rw [hc'eq]; exact hr1_cap
      · rw [hc'eq]; exact hr1_st
      · rw [hc'eq]; exact hr1_len
      · rw [hc'eq]; exact hr1_rb
      · rw [hc'eq]; exact hinv_r
      · rw [hc'eq]; exact hcap_r

/-! ## `arrive.Conn.take_text` -/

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
      obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec
        (UScalar.add_spec (x := from_) (y := cnt) (by rw [usize_max_eq]; omega))
      obtain ⟨s, hs, hsv, hsl⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          { start := from_, «end» := i5 } bytes
          (by change from_.val ≤ i5.val; rw [hi5v]; exact Nat.le_add_right _ _)
          (by dsimp only; omega))
      dsimp only at hsv hsl
      obtain ⟨taken, r1, hwr, hr1_wf, hr1_cap, htakv, hr1_st, hr1_len, -, -⟩ :=
        ring_write_spec lwB c.recv.buffer s hwf_buf
      have htak_eq : taken.val = cnt.val := by omega
      have htak64 : (UScalar.cast .U64 taken).val = taken.val := cast_usize_u64 taken
      obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
        (UScalar.add_spec (x := c.recv.next) (y := UScalar.cast .U64 taken) (by rw [u64_max_eq]; omega))
      set c1 := { c with recv := { c.recv with next := i7, buffer := r1 } }
      have hi7_room : hi - c1.recv.next.val ≤ (lwB.view c1.recv.buffer.storage).length - c1.recv.buffer.len.val := by
        show hi - i7.val ≤ (lwB.view r1.storage).length - r1.len.val
        rw [hr1_cap, hr1_len, hi7v, htak64]; omega
      obtain ⟨c2, hc2, hc2eq, hack2, hwf2, hst2_eq, hstart2, hinv2, hcapE2, hge2, hle2, hlen2, hdef2⟩ :=
        arrive_join_early_spec lwB lwE c1 lo hi hr1_wf hinv_early hcap_early (by show i7.val ≤ hi; omega) hi7_room
      obtain ⟨c3, hc3, hc3eq, hack3, hrt3, htw3, hper3, hidle3, hwake3, -⟩ :=
        arrive_text_taken_spec bR bM eR eM { c2 with changed := true }
      dsimp only [cnt] at hi5
      dsimp only [c1] at hc2
      simp only [hwin, hoff, hi2, hrm, hi4, hfrom, hi5, Slice.index_SliceIndexRangeUsizeSliceInst, hs,
        hwr, hi7, hc2, hc3, lift, bind_ok, uncurry_apply_pair]
      have hc3_cap : (lwB.view c3.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length := by
        rw [hc3eq]; dsimp only; rw [hst2_eq]; exact hr1_cap
      have hc3_hi : c3.recv.next.val + ((lwB.view c3.recv.buffer.storage).length - c3.recv.buffer.len.val) = hi := by
        have hlen3 : c3.recv.buffer.len = c2.recv.buffer.len := by rw [hc3eq]
        have hnxt3 : c3.recv.next = c2.recv.next := by rw [hc3eq]
        have hc1_len : c1.recv.buffer.len = r1.len := rfl
        have hc1_nxt : c1.recv.next = i7 := rfl
        have hwf2_len : c2.recv.buffer.len.val ≤ (lwB.view c2.recv.buffer.storage).length := hwf2.2.1
        rw [hst2_eq, hr1_cap] at hwf2_len
        rw [hlen2, hc1_len, hc1_nxt] at hwf2_len
        rw [hc1_nxt] at hge2
        have hlen2' : c2.recv.buffer.len.val = r1.len.val + (c2.recv.next.val - i7.val) := by
          rw [hlen2, hc1_len, hc1_nxt]
        have hbase : i7.val + ((lwB.view c.recv.buffer.storage).length - r1.len.val) = hi := by
          have : c.recv.buffer.len.val + taken.val ≤ (lwB.view c.recv.buffer.storage).length := by omega
          have hstep : ∀ a b c0 d : Nat, d ≤ c0 - b → (a + d) + (c0 - (b + d)) = a + (c0 - b) := by
            intro _ _ _ _ _; omega
          rw [hi7v, hr1_len, htak64, hhi_def]
          exact hstep c.recv.next.val c.recv.buffer.len.val (lwB.view c.recv.buffer.storage).length taken.val (by omega)
        have hstep2 : ∀ n1 n2 l1 cap hh : Nat, n1 ≤ n2 → l1 + (n2 - n1) ≤ cap →
            n1 + (cap - l1) = hh → n2 + (cap - (l1 + (n2 - n1))) = hh := by
          intro _ _ _ _ _ _ _ _; omega
        rw [hc3_cap, hlen3, hnxt3, hlen2']
        exact hstep2 i7.val c2.recv.next.val r1.len.val (lwB.view c.recv.buffer.storage).length hi
          hge2 hwf2_len hbase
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
      · rw [hc3eq]; dsimp only; rw [hstart2]; exact hr1_st
      · rw [hc3eq]; dsimp only; have : c1.recv.next.val = i7.val := rfl; omega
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
        else ok (self1, true)
        let b1 ← arrive.has seg.flags arrive.FIN
        let self3 ← if b1 && whole then arrive.Conn.arrive_fin bR bM eR eM self2 else ok self2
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
    have htxt_step : ∃ c2 whole,
        (if takes_text && (seg.text > 0#usize) then do
          let (whole1, self3) ← arrive.Conn.take_text bR bM eR eM c1 seg bytes pos
          ok (self3, whole1)
        else ok (c1, true)) = ok (c2, whole) ∧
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
            unacknowledged := c2.recv.unacknowledged } } ∧
        RingWf lwB c2.recv.buffer ∧
        (lwB.view c2.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length ∧
        c.recv.next.val ≤ c2.recv.next.val ∧
        c2.recv.next.val + ((lwB.view c2.recv.buffer.storage).length - c2.recv.buffer.len.val) =
          c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val) ∧
        RunsInv lwE c2.recv.early lo
          (c2.recv.next.val + ((lwB.view c2.recv.buffer.storage).length - c2.recv.buffer.len.val)) ∧
        (lwE.view c2.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
        (c2.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        (c.ack_owed = true → c2.ack_owed = true) ∧
        (c.reports.pending = true → c2.reports.pending = true) ∧
        c2.timers.retransmit = c.timers.retransmit ∧
        c2.timers.time_wait = c.timers.time_wait ∧
        c2.timers.persist = c.timers.persist ∧
        c2.timers.idle = c.timers.idle ∧
        (c2.timers.wake.val =
          min c2.timers.retransmit.val
            (min c2.timers.ack.val (min c2.timers.time_wait.val (min c2.timers.persist.val c2.timers.idle.val))) ∨
         c2.timers = c.timers) := by
      by_cases ht : (takes_text && (seg.text > 0#usize)) = true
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
        refine ⟨c2, whole, rfl, ?_, hwf2, by rw [hcap2, hc1_buf], by rw [hc1_next] at hge2; exact hge2,
          by rw [hhi2, hc1_next, hc1_buf], hinv2, by rw [hcapE2, hc1_early], by rw [hdef2, hdef1],
          fun ha => hack2 (by rw [hc1_ack]; exact ha),
          fun hr => by rw [hc2eq]; exact hrep1 hr,
          by rw [hrt2, hc1_tm], by rw [htw2, hc1_tm], by rw [hper2, hc1_tm], by rw [hidle2, hc1_tm], ?_⟩
        · rw [hc2eq]; dsimp only; rw [hc1eq]
        · rcases hwake2 with hw | hw
          · exact Or.inl hw
          · right; rw [hw, hc1_tm]
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
        refine ⟨c1, true, rfl, ?_, by rw [hc1_buf]; exact hwf_rx, by rw [hc1_buf],
          by rw [hc1_next], by rw [hc1_next, hc1_buf],
          by rw [hc1_early, hc1_next, hc1_buf]; exact hinv_early, by rw [hc1_early], hdef1,
          fun ha => by rw [hc1_ack]; exact ha, hrep1,
          by rw [hc1_tm], by rw [hc1_tm], by rw [hc1_tm], by rw [hc1_tm], Or.inr hc1_tm⟩
        rw [hc1eq]
    obtain ⟨c2, whole, hc2, hc2eq, hwf2, hcap2, hge2, hhi2, hinv2, hcapE2, hdef2, hack2, hrep2,
      hrt2, htw2, hper2, hidle2, hwake2⟩ := htxt_step
    simp only [hc2, hno_fin, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      bind_ok, uncurry_apply_pair]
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
#print axioms arrive_join_early_spec
#print axioms arrive_hold_early_spec
#print axioms arrive_take_text_spec
#print axioms arrive_text_nofin_spec

end TcpLayerTopDataArriveText
