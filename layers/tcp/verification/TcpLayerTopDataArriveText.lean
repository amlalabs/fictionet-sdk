import TcpLayerTopDataArriveCore
import FictionetLayerTcp.Groups.arrive_Conn_evict_highest_run
import TcpLayerTopDataRuns
import TcpLayerTopCloseArriveSyncSpec
import TcpLayerTopTimersTickRow


/-! # Per-function `*_spec` lemmas for synchronized RX text assembly & reset (`arrive.rs`)

Total, invariant-independent per-function specifications for:
* `arrive.Conn.close_row`, `arrive.Conn.reset` (for `state ≠ .SynReceived`)
* `arrive.Conn.join_early_held`, `arrive.Conn.join_early`
* `arrive.Conn.hold_early`
* `arrive.Conn.take_text`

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

export TcpLayerArrive (KeptFin join_kept_cond join_nokept_ite fin_room_spec take_text_cap_nokept)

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

/-! ## Closing and resetting a connection -/

theorem arrive_close_row_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ c', arrive.Conn.close_row bR bM eR eM c = ok c' ∧
      c' = { c with
        incarnation.state := .Closed
        owes := c'.owes
        incarnation.ack_owed := false
        changed := true
        incarnation.keep_alive_owed := .No
        incarnation.cold_mask := c'.cold_mask
        incarnation.timers := conn.Timers.NONE
        incarnation.keep_alive_at := seq.FAR
        incarnation.user_timeout_at := seq.FAR
        incarnation.tw_at_far := false
        incarnation.send := { c.send with fin := .None }
        reopen := c'.reopen } ∧
      c'.owes = (match c.reset with | .None => false | .Owed .. => true) ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  obtain ⟨_, c', _, run, row, deferred, _, _, _⟩ :=
    TcpLayerTopTimersTickRow.close_row_spec bR bM eR eM c
  exact ⟨c', run, by cases row; rfl, congrArg conn.Conn.owes row, deferred⟩

theorem arrive_reset_sync_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (_lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E)
    (hne : c.state ≠ .SynReceived)
    (hwf_tx : RingWf lwB c.send_buffer) (hwf_rx : RingWf lwB c.recv_buffer) :
    ∃ c', arrive.Conn.reset bR bM eR eM c = ok c' ∧
      c'.state = .Closed ∧
      c'.ack_owed = false ∧
      c'.changed = true ∧
      c'.timers = conn.Timers.NONE ∧
      c'.send.fin = .None ∧
      c'.send_buffer.len = 0#usize ∧
      c'.recv_buffer.len = 0#usize ∧
      c'.early.len = 0#usize ∧
      c'.sacked.len = 0#usize ∧
      c'.reports.close = .Aborted ∧
      c'.reports.pending = true ∧
      RingWf lwB c'.send_buffer ∧
      RingWf lwB c'.recv_buffer ∧
      c'.send_buffer.storage = c.send_buffer.storage ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.early.rows = c.early.rows ∧
      c'.sacked.rows = c.sacked.rows ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      c'.generation = c.generation ∧
      c'.ends = c.ends ∧
      c'.now = c.now := by
  unfold arrive.Conn.reset
  have hbody : ∀ (s : conn.State) (o : conn.Opened),
      s = c.incarnation.state → o = c.incarnation.opened →
      ∃ c', (do
        let self1 ← (do
          let self2 ← arrive.Conn.close_row bR bM eR eM
            { c with incarnation.state := s, incarnation.opened := o,
                     reports := { c.reports with close := .Aborted, pending := true } }
          let r ← ring.Ring.clear bR bM self2.send_buffer
          let r1 ← ring.Ring.clear bR bM self2.recv_buffer
          let r2 ← assemble.Runs.clear eR eM self2.early
          let r3 ← assemble.Runs.clear eR eM self2.sacked
          ok { self2 with
            send_buffer := r
            recv_buffer := r1, early := r2
            sacked := r3 })
        let self3 ← conn.Conn.refresh_cold_mask bR bM eR eM self1
        ok { self3 with changed := true }) = ok c' ∧
        c'.state = .Closed ∧ c'.ack_owed = false ∧ c'.changed = true ∧
        c'.timers = conn.Timers.NONE ∧ c'.send.fin = .None ∧
        c'.send_buffer.len = 0#usize ∧ c'.recv_buffer.len = 0#usize ∧
        c'.early.len = 0#usize ∧ c'.sacked.len = 0#usize ∧
        c'.reports.close = .Aborted ∧ c'.reports.pending = true ∧
        RingWf lwB c'.send_buffer ∧ RingWf lwB c'.recv_buffer ∧
        c'.send_buffer.storage = c.send_buffer.storage ∧
        c'.recv_buffer.storage = c.recv_buffer.storage ∧
        c'.early.rows = c.early.rows ∧
        c'.sacked.rows = c.sacked.rows ∧
        (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
        c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.now = c.now := by
    intro s o hs ho
    subst hs; subst ho
    obtain ⟨c2, hc2, hc2eq, -, hdef2⟩ := arrive_close_row_spec bR bM eR eM
      { c with reports := { c.reports with close := .Aborted, pending := true } }
    have hc2_tx : c2.send_buffer = c.send_buffer := by rw [hc2eq]
    have hc2_rx : c2.recv_buffer = c.recv_buffer := by rw [hc2eq]
    obtain ⟨rtx, hrtx, hrtx_st, -, hrtx_len, hrtx_wf, -⟩ :=
      ring_clear_spec lwB c2.send_buffer (by rw [hc2_tx]; exact hwf_tx)
    obtain ⟨rrx, hrrx, hrrx_st, -, hrrx_len, hrrx_wf, -⟩ :=
      ring_clear_spec lwB c2.recv_buffer (by rw [hc2_rx]; exact hwf_rx)
    have hcl_early : assemble.Runs.clear eR eM c2.early = ok { c2.early with len := 0#usize } := rfl
    have hcl_sack : assemble.Runs.clear eR eM c2.sacked = ok { c2.sacked with len := 0#usize } := rfl
    set c1 := { c2 with
      send_buffer := rtx
      recv_buffer := rrx, early := { c2.early with len := 0#usize }
      sacked := { c2.sacked with len := 0#usize } }
    obtain ⟨c3, hc3, hc3eq, hdef3⟩ := refresh_cold_mask_spec bR bM eR eM c1
    dsimp only [c1] at hc3
    let c0_dup : conn.Conn B E :=
      { c with
        incarnation.state := c.state
        incarnation.opened := c.opened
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
  cases hst : c.incarnation.state with
  | SynReceived => exact absurd hst hne
  | Closed | Listen | SynSent | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    cases hop : c.incarnation.opened <;> cases hsav : c.reopen.saved <;>
      simpa only [conn.ReopenState.has_saved, hsav, lift, bind_ok, uncurry_apply_pair,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte] using hbody _ _ hst.symm hop.symm

theorem arrive_reset_sync_rtt_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (hne : c.state ≠ .SynReceived)
    (hwf_tx : RingWf lwB c.send_buffer) (hwf_rx : RingWf lwB c.recv_buffer) :
    ∃ c', arrive.Conn.reset bR bM eR eM c = ok c' ∧
      c'.state = .Closed ∧ c'.ack_owed = false ∧ c'.sacked.len = 0#usize ∧
      c'.reports.pending = true ∧
      RingWf lwB c'.send_buffer ∧ RingWf lwB c'.recv_buffer ∧
      c'.send_buffer.storage = c.send_buffer.storage ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.early.rows = c.early.rows ∧
      c'.sacked.rows = c.sacked.rows ∧
      c'.rtt_config = c.rtt_config ∧ c'.rtt = c.rtt ∧
      c'.generation = c.generation ∧ c'.ends = c.ends ∧ c'.now = c.now := by
  obtain ⟨c', hc', hst, hack, -, -, -, -, -, -, hsack, -, hrep, htx, hrx,
    htxs, hrxs, hes, hss, -, hgen, hends, hnow⟩ :=
    arrive_reset_sync_spec lwB lwE c hne hwf_tx hwf_rx
  have hrtt : c'.rtt_config = c.rtt_config ∧ c'.rtt = c.rtt := by
    unfold arrive.Conn.reset at hc'
    cases hs : c.incarnation.state <;> cases ho : c.incarnation.opened <;>
      cases hsav : c.reopen.saved <;>
      simp [conn.Conn.state, conn.ReopenState.has_saved, hs, ho, hsav, lift, bind_ok] at hne hc'
    all_goals
      obtain ⟨c2, hc2, hc'⟩ := bind_ok_inv hc'
      obtain ⟨_, _, hc'⟩ := bind_ok_inv hc'
      obtain ⟨_, _, hc'⟩ := bind_ok_inv hc'
      obtain ⟨_, _, hc'⟩ := bind_ok_inv hc'
      obtain ⟨_, _, hc'⟩ := bind_ok_inv hc'
      obtain ⟨c4, hc4, hc4eq, -⟩ := arrive_close_row_spec bR bM eR eM
        { c with
          incarnation.state := c.incarnation.state,
          incarnation.opened := c.incarnation.opened,
          reports := { c.reports with close := .Aborted, pending := true } }
      rw [hs, ho] at hc4
      rw [hc4] at hc2; obtain rfl := ok_inj hc2
      obtain ⟨c2', hc2', hc2'eq, -⟩ := refresh_cold_mask_spec bR bM eR eM _
      rw [hc2', bind_ok] at hc'
      have hc'eq := ok_inj hc'
      rw [← hc'eq, hc2'eq, hc4eq]
      exact ⟨rfl, rfl⟩
  exact ⟨c', hc', hst, hack, hsack, hrep, htx, hrx, htxs, hrxs, hes, hss,
    hrtt.1, hrtt.2, hgen, hends, hnow⟩

/-! ## `arrive.Conn.join_early_held` and `arrive.Conn.join_early` -/

/-- `join_early_held` joins the held text RCV.NXT reaches (`c1`), then
takes a FIN kept ahead of RCV.NXT when RCV.NXT ends at it inside the window
(RFC 9293 section 3.10.7.4, SHLD-31). -/
theorem arrive_join_early_held_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early lo hi)
    (hnext_le : c.recv.next.val ≤ hi)
    (hhi_room : hi - c.recv.next.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) :
    ∃ c', arrive.Conn.join_early_held bR bM eR eM c =
        (if c'.recv.next = c.recv_cold.early_fin ∧ c'.recv.next < c.recv.edge
          then arrive.Conn.arrive_fin bR bM eR eM c' else ok c') ∧
      c' = { c with
        incarnation.ack_owed := true
        incarnation.cold_mask := c'.cold_mask
        incarnation.recv := { c.recv with next := c'.recv.next }, recv_buffer := c'.recv_buffer, early := c'.early } ∧
      RingWf lwB c'.recv_buffer ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.recv_buffer.start = c.recv_buffer.start ∧
      RunsInv lwE c'.early lo hi ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      c.recv.next.val ≤ c'.recv.next.val ∧
      c'.recv.next.val ≤ hi ∧
      c'.recv_buffer.len.val = c.recv_buffer.len.val + (c'.recv.next.val - c.recv.next.val) ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      assemble.Runs.reached eR eM c.early c.recv.next =
        ok (c'.recv.next, c'.early) := by
  unfold arrive.Conn.join_early_held
  obtain ⟨end_, r, hreach, hcap_r, hle_next, hle_hi, hinv_r, -⟩ :=
    assemble_runs_reached_spec lwE c.early c.recv.next lo hi hinv_early hnext_le
  simp only [hreach, bind_ok, uncurry_apply_pair]
  have hkc := fun (x : conn.Conn B E) {α : Type} (t u : Result α) => join_kept_cond c x end_ (α := α) t u
  by_cases hgt : end_ > c.recv.next
  · have hgtv : c.recv.next.val < end_.val := hgt
    simp only [hgt, ↓reduceIte]
    obtain ⟨diff, hdiff, hdiffv, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := end_) (y := c.recv.next) (by omega))
    have hdiff_le : diff.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by omega
    have hdiff_us : diff.val ≤ Usize.max := by have := hwf_buf.1; omega
    have hcast : (UScalar.cast .Usize diff).val = diff.val := cast_u64_usize diff hdiff_us
    obtain ⟨r1, hr1, hr1_st, hr1_start, hr1_wf, hr1_len⟩ :=
      ring_extend_spec lwB c.recv_buffer (UScalar.cast .Usize diff) hwf_buf
    set c1 := { c with incarnation.ack_owed := true, incarnation.recv := { c.recv with next := end_ }, recv_buffer := r1, early := r }
    obtain ⟨c', hc', hc'eq, hdef⟩ := refresh_cold_mask_spec bR bM eR eM c1
    dsimp only [c1] at hc'
    simp only [hdiff, lift, hr1, hc', bind_ok]
    refine ⟨c', hkc c' _ _ (by rw [hc'eq]) (by rw [hc'eq]) (by rw [hc'eq]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdef, ?_⟩
    · rw [hc'eq]
    · rw [hc'eq]; exact hr1_wf
    · rw [hc'eq]; exact hr1_st
    · rw [hc'eq]; exact hr1_start
    · rw [hc'eq]; exact hinv_r
    · rw [hc'eq]; exact hcap_r
    · rw [hc'eq]; exact hle_next
    · rw [hc'eq]; exact hle_hi
    · rw [hc'eq]; show r1.len.val = c.recv_buffer.len.val + (end_.val - c.recv.next.val); omega
    · rw [hc'eq]
  · simp only [hgt, ↓reduceIte]
    have heq : end_.val = c.recv.next.val := by
      have : ¬ c.recv.next.val < end_.val := hgt; omega
    have heq' : c.recv.next = end_ := UScalar.eq_of_val_eq heq.symm
    exact ⟨{ c with incarnation.ack_owed := true, early := r },
      by rw [bind_ok]; exact hkc _ _ _ rfl rfl heq', rfl,
      hwf_buf, rfl, rfl, hinv_r, hcap_r, Nat.le_refl _, hnext_le, by simp, rfl, by rw [heq']⟩


/-- Evicting the highest held run removes its text and clears the stored
FIN exactly when that run ended at the FIN. -/
theorem evict_highest_kept_fin_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (nonempty : 0 < c.early.len.val)
    (fits : c.early.len.val ≤ (law.view c.early.rows).length) :
    ∃ (last : Usize) (removed : assemble.Run) (after : conn.Conn B E),
      last.val + 1 = c.early.len.val ∧
      Slice.index_usize (law.view c.early.rows) last = ok removed ∧
      arrive.Conn.evict_highest_run bR bM eR eM c = ok after ∧
      after = { c with
        early := { c.early with len := last },
        incarnation.recv_cold := if removed.«end» = c.recv_cold.early_fin
          then { c.recv_cold with early_fin := seq.FAR } else c.recv_cold } := by
  have one : (1#usize).val = 1 := rfl
  obtain ⟨last, sub, index, _⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.sub_spec (x := c.early.len) (y := 1#usize) (by rw [one]; omega))
  obtain ⟨removed, read, _⟩ := TcpLayerAcceptable.ok_of_spec
    (Slice.index_usize_spec (law.view c.early.rows) last (by rw [one] at index; omega))
  refine ⟨last, removed, _, by rw [one] at index; omega, read, ?_, rfl⟩
  unfold arrive.Conn.evict_highest_run
  simp only [sub, bind_ok, law.as_ref, read]
  by_cases removedEnd : removed.«end» = c.recv_cold.early_fin
  · simp only [removedEnd, ↓reduceIte]
  · simp only [removedEnd, ↓reduceIte]

/-! ## `arrive.Conn.write_uncovered` and `arrive.Conn.hold_early` -/

theorem arrive_write_uncovered_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (start_pos : U64) (data : Slice U8) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early lo hi)
    (hstart_ge : c.recv.next.val ≤ start_pos.val)
    (hfit : (start_pos.val - c.recv.next.val) + data.length ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hend_u64 : start_pos.val + data.length ≤ U64.max) :
    ∃ c', arrive.Conn.write_uncovered bR bM eR eM c start_pos data = ok c' ∧
      c' = { c with recv_buffer := c'.recv_buffer } ∧
      RingWf lwB c'.recv_buffer ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      c'.recv_buffer.start = c.recv_buffer.start ∧
      c'.recv_buffer.len = c.recv_buffer.len ∧
      ringBytes lwB c'.recv_buffer = ringBytes lwB c.recv_buffer := by
  unfold arrive.Conn.write_uncovered
  simp only [lift, bind_ok]
  have hlen64 : (UScalar.cast .U64 (Slice.len data)).val = data.length := by
    rw [cast_usize_u64, Slice.len_val]
  obtain ⟨end_pos, hend, hendv⟩ := ok_of_spec
    (UScalar.add_spec (x := start_pos) (y := UScalar.cast .U64 (Slice.len data))
      (by rw [u64_max_eq, hlen64]; exact hend_u64))
  rw [hend, bind_ok]
  have hok_early : SliceRunsOk (lwE.view c.early.rows).val c.early.len.val lo hi :=
    runsInv_to_sliceRunsOk hinv_early
  have hnb : Usize.numBits = UScalarTy.Usize.numBits := by simp [Usize.numBits, UScalarTy.numBits]
  have hdata_us : data.length ≤ Usize.max := by
    have := (Slice.len data).hBounds
    rw [Slice.len_val] at this; rw [Usize.max_def, hnb]; omega
  have hloop : ∀ (fuel : Nat) (r : ring.Ring B) (cur : U64) (i : Usize),
      RingWf lwB r →
      (lwB.view r.storage).length = (lwB.view c.recv_buffer.storage).length →
      r.start = c.recv_buffer.start →
      r.len = c.recv_buffer.len →
      ringBytes lwB r = ringBytes lwB c.recv_buffer →
      start_pos.val ≤ cur.val →
      i.val ≤ c.early.len.val →
      c.early.len.val - i.val ≤ fuel →
      ∃ r' cur', arrive.Conn.write_uncovered_loop bR bM eR r c.early.rows
          start_pos data c.recv.next end_pos cur i c.early.len = ok (r', cur') ∧
        RingWf lwB r' ∧
        (lwB.view r'.storage).length = (lwB.view c.recv_buffer.storage).length ∧
        r'.start = c.recv_buffer.start ∧
        r'.len = c.recv_buffer.len ∧
        ringBytes lwB r' = ringBytes lwB c.recv_buffer ∧
        start_pos.val ≤ cur'.val := by
    intro fuel
    induction fuel with
    | zero =>
      intro r cur i hwf hcap hst hlen hrb hcur hi hfuel
      unfold arrive.Conn.write_uncovered_loop
      have hge : ¬ (i < c.early.len) := fun hlt => by have : i.val < c.early.len.val := hlt; omega
      simp only [hge, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨r, cur, rfl, hwf, hcap, hst, hlen, hrb, hcur⟩
    | succ fuel ih =>
      intro r cur i hwf hcap hst hlen hrb hcur hi hfuel
      unfold arrive.Conn.write_uncovered_loop
      by_cases hcond : ((i < c.early.len) && (cur < end_pos)) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hilt : i.val < c.early.len.val := hcond.1
        have hcur_lt : cur.val < end_pos.val := hcond.2
        have hilt_cap : i.val < (lwE.view c.early.rows).length := by
          have := hok_early.le_len; show i.val < (lwE.view c.early.rows).val.length; omega
        rw [lwE.as_ref, bind_ok]
        obtain ⟨run, hrun, -⟩ := ok_of_spec (Slice.index_usize_spec (lwE.view c.early.rows) i hilt_cap)
        rw [hrun, bind_ok]
        have h1v : (1#usize).val = 1 := rfl
        have hi_lt_us : i.val + 1 ≤ Usize.max := by
          have h2 : (lwE.view c.early.rows).length ≤ Usize.max :=
            Slice.length_ineq (lwE.view c.early.rows)
          omega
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
                (lwB.view r1.storage).length = (lwB.view c.recv_buffer.storage).length ∧
                r1.start = c.recv_buffer.start ∧
                r1.len = c.recv_buffer.len ∧
                ringBytes lwB r1 = ringBytes lwB c.recv_buffer := by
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
                    (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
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
    hloop c.early.len.val c.recv_buffer start_pos 0#usize hwf_buf rfl rfl rfl rfl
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
        (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
      rw [hcap_r, hlen_r]
    obtain ⟨r1, hr1, hwf1, hcap1, hst1, hlen1, hrb1, -, -⟩ :=
      ring_write_at_spec lwB r (UScalar.cast .Usize j2) s hwf_r (by rw [hrm_r]; omega)
    simp only [hj2, hj3, lift, Slice.index_SliceIndexRangeFromUsizeSliceInst, hs, hr1, bind_ok]
    exact ⟨{ c with recv_buffer := r1 }, rfl, rfl,
      hwf1, hcap1.trans hcap_r, hst1.trans hst_r, hlen1.trans hlen_r, hrb1.trans hrb_r⟩
  · simp only [htail, ↓reduceIte]
    exact ⟨{ c with recv_buffer := r }, rfl, rfl,
      hwf_r, hcap_r, hst_r, hlen_r, hrb_r⟩

theorem arrive_record_sack_recent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (start stop : U64) :
    ∃ c', arrive.Conn.record_sack_recent bR bM eR eM c start stop = ok c' ∧
      c' = { c with
        incarnation.recv_cold := { c.recv_cold with
          sack_recent := c'.recv_cold.sack_recent
          sack_recent_len := c'.recv_cold.sack_recent_len } } := by
  unfold arrive.Conn.record_sack_recent
  have h4v : (4#usize).val = 4 := rfl
  have h1v : (1#usize).val = 1 := rfl
  have h0v : (0#usize).val = 0 := rfl
  have hloop : ∀ (fuel : Nat) (next : Array U64 4#usize) (out i : Usize),
      4 - i.val ≤ fuel →
      ∃ next' out', arrive.Conn.record_sack_recent_loop c.recv_cold.sack_recent start stop
        next out i c.recv_cold.sack_recent_len = ok (next', out') := by
    intro fuel
    induction fuel with
    | zero =>
      intro next out i hfuel
      unfold arrive.Conn.record_sack_recent_loop
      have hcond : (((i < c.recv_cold.sack_recent_len) && (i < 4#usize)) && (out < 4#usize)) = false := by
        have : ¬ (i < 4#usize) := fun hlt => by have : i.val < (4#usize).val := hlt; omega
        simp [this]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ⟨next, out, rfl⟩
    | succ fuel ih =>
      intro next out i hfuel
      unfold arrive.Conn.record_sack_recent_loop
      by_cases hc : (((i < c.recv_cold.sack_recent_len) && (i < 4#usize)) && (out < 4#usize)) = true
      · simp only [hc, ↓reduceIte]
        have hi4 : i.val < 4 := by
          have : decide (i < 4#usize) = true := by
            have h1 := (Bool.and_eq_true _ _).mp hc
            exact ((Bool.and_eq_true _ _).mp h1.1).2
          have : i.val < (4#usize).val := of_decide_eq_true this
          omega
        have hout4 : out.val < 4 := by
          have : decide (out < 4#usize) = true := ((Bool.and_eq_true _ _).mp hc).2
          have : out.val < (4#usize).val := of_decide_eq_true this
          omega
        have h_us : 4 ≤ Usize.max := by
          rw [Usize.max_def]
          rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
        have h_sr_len : c.recv_cold.sack_recent.length = 4 := c.recv_cold.sack_recent.property
        have h_nx_len : next.length = 4 := next.property
        obtain ⟨old, hold, -⟩ := ok_of_spec (Array.index_usize_spec c.recv_cold.sack_recent i (by omega))
        rw [hold, bind_ok]
        obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by rw [usize_max_eq]; omega))
        by_cases hin : ((start <= old) && (old < stop)) = true
        · simp only [hin, ↓reduceIte, bind_ok, uncurry_apply_pair, hi1]
          exact ih next out i1 (by omega)
        · simp only [hin, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨a1, ha1, -⟩ := ok_of_spec (Array.update_spec next out old (by omega))
          obtain ⟨out2, hout2, -⟩ := ok_of_spec (UScalar.add_spec (x := out) (y := 1#usize) (by rw [usize_max_eq]; omega))
          simp only [ha1, hout2, bind_ok, uncurry_apply_pair, hi1]
          exact ih a1 out2 i1 (by omega)
      · simp only [hc, ↓reduceIte]
        exact ⟨next, out, rfl⟩
  have h_rep_len : (Array.repeat 4#usize 0#u64).length = 4 := (Array.repeat 4#usize 0#u64).property
  have h0u : (0#usize).val = 0 := rfl
  obtain ⟨a, ha, -⟩ := ok_of_spec (Array.update_spec (Array.repeat 4#usize 0#u64) 0#usize start (by omega))
  obtain ⟨next1, out1, hlp⟩ := hloop 4 a 1#usize 0#usize (by omega)
  simp only [ha, hlp, bind_ok, uncurry_apply_pair]
  exact ⟨_, rfl, rfl⟩

theorem arrive_hold_early_min_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (position : U64) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early lo hi)
    (hpos_ge : c.recv.next.val ≤ position.val)
    (hlo : lo ≤ position.val)
    (hseg : at_.val + text.val ≤ bytes.length)
    (hhi_fit : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) ≤ hi)
    (hhi_u64 : hi ≤ U64.max) :
    ∃ c', arrive.Conn.hold_early bR bM eR eM c at_ text bytes position = ok c' ∧
      c' = { c with
        incarnation.ack_owed := true
        incarnation.cold_mask := c'.cold_mask
        incarnation.recv_cold := c'.recv_cold
        recv_buffer := c'.recv_buffer, early := c'.early } ∧
      RingWf lwB c'.recv_buffer ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      c'.recv_buffer.start = c.recv_buffer.start ∧
      c'.recv_buffer.len = c.recv_buffer.len ∧
      ringBytes lwB c'.recv_buffer = ringBytes lwB c.recv_buffer ∧
      RunsInv lwE c'.early lo hi ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (((c.cold_mask &&& conn.COLD_RX) = 0#u8 → c.sacked.len = 0#usize) →
        ((c'.cold_mask &&& conn.COLD_RX) = 0#u8 → c'.sacked.len = 0#usize)) := by
  have hcm_sync : ∀ {x : conn.Conn B E}, ColdMaskSound x →
      (x.cold_mask &&& conn.COLD_RX) = 0#u8 → x.sacked.len = 0#usize := by
    intro x hcm hz
    by_cases h0 : x.sacked.len.val = 0
    · exact UScalar.eq_of_val_eq h0
    · exfalso
      have hpos : 0 < x.sacked.len.val := Nat.pos_of_ne_zero h0
      have hrx : coldRx x = true := by unfold coldRx; simp [hpos]
      have hval0 : (x.cold_mask.val &&& conn.COLD_RX.val) = 0 := by
        have h0u8 : (0#u8).val = 0 := rfl
        have := congrArg UScalar.val hz; simpa only [UScalar.val_and, h0u8] using this
      exact hcm.2 hrx hval0
  unfold arrive.Conn.hold_early
  obtain ⟨offset, hoff, hoffv, -⟩ := ok_of_spec
    (UScalar.sub_spec (x := position) (y := c.recv.next) hpos_ge)
  obtain ⟨win, hwin, hwinv⟩ := receive_window_spec bR bM eR eM { c with incarnation.ack_owed := true }
  obtain ⟨rm, hrm, hrmv⟩ := conn_room_spec eR eM lwB { c with incarnation.ack_owed := true } hwf_buf
  obtain ⟨lim0, hlim0, hlim0v⟩ := min64_spec win rm
  obtain ⟨fr, hfr, -⟩ := fin_room_spec bR bM eR eM { c with incarnation.ack_owed := true }
  obtain ⟨lim, hlim, hlimv'⟩ := min64_spec lim0 fr
  have hlimv : lim.val ≤ min win.val rm.val := by
    rw [hlimv', ← hlim0v]; exact Nat.min_le_left _ _
  rw [hoff, bind_ok, hwin, bind_ok, hrm, bind_ok, hlim0, bind_ok, hfr, bind_ok, hlim, bind_ok]
  by_cases hge : offset >= lim
  · simp only [hge, ↓reduceIte]
    exact ⟨{ c with incarnation.ack_owed := true }, rfl, rfl, hwf_buf, rfl, rfl, rfl, rfl, hinv_early, rfl, rfl, fun h => h⟩
  · have hlt : offset.val < lim.val := by
      have : ¬ lim.val ≤ offset.val := hge; omega
    simp only [hge, ↓reduceIte, lift, bind_ok]
    obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := lim) (y := offset) (by omega))
    obtain ⟨cnt, hcnt, hcntv⟩ := min64_spec (UScalar.cast .U64 text) i1
    have htext64 : (UScalar.cast .U64 text).val = text.val := cast_usize_u64 text
    have hlim_le_rm : lim.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
      exact le_trans hlimv (by rw [hrmv]; exact Nat.min_le_right _ _)
    have hlim_le_win : lim.val ≤ c.recv.edge.val - c.recv.next.val := by
      exact le_trans hlimv (by rw [hwinv]; exact Nat.min_le_left _ _)
    have hpos_cnt_le : position.val + cnt.val ≤ hi := by
      have : cnt.val ≤ i1.val := by rw [hcntv]; exact Nat.min_le_right _ _
      omega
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
    by_cases hz : c.early.len = 0#usize
    · simp only [hz, ↓reduceIte]
      obtain ⟨o, r, hadd, hinv_r, hcap_r, hidx_r, -⟩ :=
        runs_add_at_idx_spec lwE c.early position i2 lo hi hinv_early hlo (by omega)
      simp only [hi2, hadd, bind_ok, uncurry_apply_pair]
      cases o with
      | none =>
        exact ⟨{ c with incarnation.ack_owed := true, early := r }, rfl, rfl,
          hwf_buf, rfl, rfl, rfl, rfl, hinv_r, hcap_r, rfl, fun h => h⟩
      | some idx =>
        have hidx_len : idx.val < (lwE.view r.rows).length := Nat.lt_of_lt_of_le (hidx_r idx rfl) hinv_r.len_le
        obtain ⟨run, hrun, -⟩ := ok_of_spec (Slice.index_usize_spec (lwE.view r.rows) idx hidx_len)
        set c0 := { c with
          incarnation.ack_owed := true
          early := r
          incarnation.recv_cold := { c.recv_cold with early_last := idx } }
        obtain ⟨c1, hc1, hc1eq⟩ := arrive_record_sack_recent_spec bR bM eR eM c0 run.start run.«end»
        have hc1_buf : c1.recv_buffer = c.recv_buffer := by rw [hc1eq]
        obtain ⟨r1, hr1, hr1_wf, hr1_cap, hr1_st, hr1_len, hr1_rb, -, -⟩ :=
          ring_write_at_spec lwB c1.recv_buffer (UScalar.cast .Usize offset) s (by rw [hc1_buf]; exact hwf_buf)
            (by rw [hc1_buf]; omega)
        set c2 := { c1 with recv_buffer := r1 }
        obtain ⟨c', hc', hc'eq, hdef⟩ := refresh_cold_mask_spec bR bM eR eM c2
        have hcm' := refresh_cold_mask_sound bR bM eR eM c2 c' hc'
        dsimp only [c2] at hc'
        dsimp only [c0] at hc1
        simp only [lwE.as_ref, hrun, hc1, hi4, lift, Slice.index_SliceIndexRangeUsizeSliceInst, hs, hr1, hc', bind_ok]
        refine ⟨c', rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => hcm_sync hcm'⟩
        · rw [hc'eq]; dsimp only [c2]; rw [hc1eq]
        · rw [hc'eq]; exact hr1_wf
        · rw [hc'eq]; rw [hr1_cap, hc1_buf]
        · rw [hc'eq]; rw [hr1_st, hc1_buf]
        · rw [hc'eq]; rw [hr1_len, hc1_buf]
        · rw [hc'eq]; rw [hr1_rb, hc1_buf]
        · rw [hc'eq]; dsimp only [c2]; show RunsInv lwE c1.early lo hi; rw [hc1eq]; exact hinv_r
        · rw [hc'eq]; dsimp only [c2]; show (lwE.view c1.early.rows).length = _; rw [hc1eq]; exact hcap_r
        · show (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = _; rw [hdef]; dsimp only [c2]; rw [hc1eq]
    · simp only [hz, ↓reduceIte]
      have hlen_pos : 0 < c.early.len.val := by
        have h0v : (0#usize).val = 0 := rfl
        by_contra h0; apply hz; apply UScalar.eq_of_val_eq; omega
      obtain ⟨c1, hc1, hc1eq, hwf1, hcap1, hst1, hlen1, hrb1⟩ :=
        arrive_write_uncovered_spec lwB lwE { c with incarnation.ack_owed := true } position s lo hi
          hwf_buf hinv_early hpos_ge (by
            change (position.val - c.recv.next.val) + s.length ≤
              (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val
            omega) (by omega)
      have hc1_early : c1.early = c.early := by rw [hc1eq]
      obtain ⟨o, r, hadd, hinv_r, hcap_r, hidx_r, hnone_r⟩ :=
        runs_add_at_idx_spec lwE c1.early position i2 lo hi
          (by rw [hc1_early]; exact hinv_early) hlo (by omega)
      have hfin_evict : ∀ (b : conn.Conn B E) (r1 : assemble.Runs E) (added : Option Usize),
          b = { c1 with early := b.early, incarnation.recv_cold := b.recv_cold } →
          RunsInv lwE r1 lo hi →
          (lwE.view r1.rows).length = (lwE.view c.early.rows).length →
          (∀ idx, added = some idx → idx.val < r1.len.val) →
          ∃ c',
            (match added with
             | none => ok { b with early := r1 }
             | some idx => do
               let s1 ← eR.as_ref r1.rows
               let run ← Slice.index_usize s1 idx
               let self1 ← arrive.Conn.record_sack_recent bR bM eR eM
                 { b with early := r1, incarnation.recv_cold := { b.recv_cold with early_last := idx } }
                 run.start run.«end»
               conn.Conn.refresh_cold_mask bR bM eR eM self1) = ok c' ∧
            c' = { c with
              incarnation.ack_owed := true
              incarnation.cold_mask := c'.cold_mask
              incarnation.recv_cold := c'.recv_cold
              recv_buffer := c'.recv_buffer, early := c'.early } ∧
            RingWf lwB c'.recv_buffer ∧
            (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
            c'.recv_buffer.start = c.recv_buffer.start ∧
            c'.recv_buffer.len = c.recv_buffer.len ∧
            ringBytes lwB c'.recv_buffer = ringBytes lwB c.recv_buffer ∧
            RunsInv lwE c'.early lo hi ∧
            (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
            (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
            (((c.cold_mask &&& conn.COLD_RX) = 0#u8 → c.sacked.len = 0#usize) →
              ((c'.cold_mask &&& conn.COLD_RX) = 0#u8 → c'.sacked.len = 0#usize)) := by
        intro b r1 added hb hinv_r1 hcap_r1 hidx_r1
        have hbuf_b : b.recv_buffer = c1.recv_buffer := by rw [hb]
        have hcm_b : b.cold_mask = c1.cold_mask := by rw [hb]
        have hsk_b : b.sacked = c1.sacked := by rw [hb]
        cases added with
        | none =>
          refine ⟨{ b with early := r1 }, rfl, ?_,
            by rw [hbuf_b]; exact hwf1, by rw [hbuf_b]; exact hcap1, by rw [hbuf_b]; exact hst1,
            by rw [hbuf_b]; exact hlen1, by rw [hbuf_b]; exact hrb1, hinv_r1, hcap_r1,
            by show (b.cold_mask.val &&& _) = _; rw [hcm_b, hc1eq], fun hs hzz => ?_⟩
          · rw [hb, hc1eq]
          · change (b.cold_mask &&& conn.COLD_RX) = 0#u8 at hzz
            show b.sacked.len = 0#usize
            rw [hcm_b, hc1eq] at hzz; rw [hsk_b, hc1eq]; exact hs hzz
        | some idx =>
          have hidx_len : idx.val < (lwE.view r1.rows).length := Nat.lt_of_lt_of_le (hidx_r1 idx rfl) hinv_r1.len_le
          obtain ⟨run, hrun, -⟩ := ok_of_spec (Slice.index_usize_spec (lwE.view r1.rows) idx hidx_len)
          set c2 := { b with
            early := r1
            incarnation.recv_cold := { b.recv_cold with early_last := idx } }
          obtain ⟨c3, hc3, hc3eq⟩ := arrive_record_sack_recent_spec bR bM eR eM c2 run.start run.«end»
          obtain ⟨c', hc', hc'eq, hdef⟩ := refresh_cold_mask_spec bR bM eR eM c3
          have hcm' := refresh_cold_mask_sound bR bM eR eM c3 c' hc'
          dsimp only [c2] at hc3
          simp only [lwE.as_ref, hrun, hc3, hc', bind_ok]
          refine ⟨c', rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => hcm_sync hcm'⟩
          · rw [hc'eq, hc3eq]; dsimp only [c2]; rw [hb, hc1eq]
          · rw [hc'eq, hc3eq]; dsimp only [c2]; rw [hbuf_b]; exact hwf1
          · rw [hc'eq, hc3eq]; dsimp only [c2]; rw [hbuf_b]; exact hcap1
          · rw [hc'eq, hc3eq]; dsimp only [c2]; rw [hbuf_b]; exact hst1
          · rw [hc'eq, hc3eq]; dsimp only [c2]; rw [hbuf_b]; exact hlen1
          · rw [hc'eq, hc3eq]; dsimp only [c2]; rw [hbuf_b]; exact hrb1
          · rw [hc'eq, hc3eq]; exact hinv_r1
          · rw [hc'eq, hc3eq]; exact hcap_r1
          · show (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = _
            rw [hdef, hc3eq]
            change b.cold_mask.val &&& conn.COLD_DEFERRED.val = _
            rw [hcm_b, hc1eq]
      simp only [hi4, Slice.index_SliceIndexRangeUsizeSliceInst, hs, hc1, hi2, hadd,
        bind_ok, uncurry_apply_pair]
      cases o with
      | some idx =>
        simp only [bind_ok, uncurry_apply_pair]
        exact hfin_evict c1 r (some idx) rfl hinv_r (by rw [hcap_r, hc1_early]) hidx_r
      | none =>
        have hr_pos : 0 < r.len.val := by rw [hnone_r rfl, hc1_early]; exact hlen_pos
        obtain ⟨last, removed, ev, hlast, -, hev, hev_eq⟩ :=
          evict_highest_kept_fin_spec (bR := bR) (bM := bM) lwE
            { c1 with early := r } hr_pos hinv_r.len_le
        have hlast' : last.val + 1 = r.len.val := hlast
        have hinv_drop : RunsInv lwE { r with len := last } lo hi :=
          runsInv_drop_len lwE r last lo hi hinv_r (by omega)
        have hev_early : ev.early = { r with len := last } := by rw [hev_eq]
        obtain ⟨added1, r2, hadd2, hinv_r2, hcap_r2, hidx_r2, -⟩ :=
          runs_add_at_idx_spec lwE { r with len := last } position i2 lo hi hinv_drop
            hlo (by omega)
        have hev_b : ev = { c1 with early := ev.early, incarnation.recv_cold := ev.recv_cold } := by
          rw [hev_eq]
        rw [hev_early] at hev_b
        simp only [hev, hev_early, hadd2, bind_ok, uncurry_apply_pair]
        cases added1 <;>
          exact hfin_evict ev r2 _ (by rw [hev_early]; exact hev_b) hinv_r2
            (by rw [hcap_r2]; show (lwE.view r.rows).length = _; rw [hcap_r, hc1_early]) hidx_r2

theorem arrive_hold_early_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (position : U64) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early lo hi)
    (hpos_ge : c.recv.next.val ≤ position.val)
    (hlo : lo ≤ position.val)
    (hseg : at_.val + text.val ≤ bytes.length)
    (hhi_fit : c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) ≤ hi)
    (hhi_u64 : hi ≤ U64.max) :
    ∃ c', arrive.Conn.hold_early bR bM eR eM c at_ text bytes position = ok c' ∧
      c' = { c with
        incarnation.ack_owed := true
        incarnation.cold_mask := c'.cold_mask
        incarnation.recv_cold := c'.recv_cold
        recv_buffer := c'.recv_buffer, early := c'.early } ∧
      RingWf lwB c'.recv_buffer ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      c'.recv_buffer.start = c.recv_buffer.start ∧
      c'.recv_buffer.len = c.recv_buffer.len ∧
      ringBytes lwB c'.recv_buffer = ringBytes lwB c.recv_buffer ∧
      RunsInv lwE c'.early lo hi ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  obtain ⟨c', hc', h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ :=
    arrive_hold_early_min_spec lwB lwE c at_ text bytes position lo hi hwf_buf hinv_early
      hpos_ge hlo hseg (Nat.le_trans (Nat.min_le_right _ _) hhi_fit) hhi_u64
  exact ⟨c', hc', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ## `arrive.Conn.take_text` -/

private theorem conn_eq_compose_write_join {B E : Type} (x y z : conn.Conn B E)
    (hy : y = { x with recv_buffer := y.recv_buffer })
    (hz : z = { y with
      incarnation.ack_owed := true
      incarnation.cold_mask := z.cold_mask
      incarnation.recv := { y.recv with next := z.recv.next }, recv_buffer := z.recv_buffer, early := z.early }) :
    z = { x with
      incarnation.ack_owed := z.ack_owed
      incarnation.cold_mask := z.cold_mask
      incarnation.recv := { x.recv with next := z.recv.next }, recv_buffer := z.recv_buffer, early := z.early } := by
  rw [hz, hy]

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
      unfold seq.min64; split <;> exact ⟨_, rfl⟩
    have hmv := TcpLayerArrive.min64_val _ _ _ hm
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
    simp only [hi8, Slice.index_SliceIndexRangeUsizeSliceInst, hs, hc1, hr1, hi7, arrive_has_spec, lift, bind_ok]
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
      obtain ⟨i2, hi2, hi2v⟩ := min64_spec (UScalar.cast .U64 off) win
      obtain ⟨rm, hrm, hrmv⟩ := conn_room_spec eR eM lwB c hwf_buf
      obtain ⟨i4, hi4, hi4v⟩ := min64_spec i2 rm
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

/-- The stored-FIN scan only indexes the active early-run entries. -/
theorem hold_fin_returns {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (at_ : U64)
    (fits : c.early.len.val ≤ (lwE.view c.early.rows).length) :
    ∃ next, arrive.Conn.hold_fin bR bM eR eM c at_ = ok next ∧ next.state = c.state := by
  unfold arrive.Conn.hold_fin
  split
  · exact ⟨_, rfl, rfl⟩
  · rw [lwE.as_ref, bind_ok]
    have scan : ∀ fuel : Nat, ∀ i : Usize, c.early.len.val - i.val ≤ fuel →
        ∃ mark, arrive.Conn.hold_fin_loop c.incarnation.recv_cold c.early.len at_
          (lwE.view c.early.rows) i = ok mark := by
      intro fuel
      induction fuel with
      | zero =>
        intro i left
        unfold arrive.Conn.hold_fin_loop
        have done : ¬ i < c.early.len := fun h => by
          have below : i.val < c.early.len.val := h
          omega
        simp only [done, ↓reduceIte]
        exact ⟨_, rfl⟩
      | succ fuel ih =>
        intro i left
        unfold arrive.Conn.hold_fin_loop
        split
        · rename_i live
          have below : i.val < c.early.len.val := live
          obtain ⟨r, run, _⟩ := ok_of_spec
            (Slice.index_usize_spec (lwE.view c.early.rows) i (by omega))
          rw [run, bind_ok]
          split
          · exact ⟨_, rfl⟩
          · have bound := c.early.len.hBounds
            obtain ⟨j, step, index⟩ := ok_of_spec
              (UScalar.add_spec (x := i) (y := 1#usize) (by
                rw [UScalar.max_def]
                have one : (1#usize : Usize).val = 1 := rfl
                omega))
            rw [step, bind_ok]
            apply ih j
            have one : (1#usize : Usize).val = 1 := rfl
            omega
        · exact ⟨_, rfl⟩
    obtain ⟨mark, run⟩ := scan _ 0#usize (Nat.le_refl _)
    rw [run, bind_ok]
    exact ⟨_, rfl, rfl⟩

/-- A duplicate peer FIN only writes ACK debt and may restart TIME-WAIT. -/
private theorem arrive_fin_already_received {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (finished : c.incarnation.recv.fin = true) :
    ∃ next, arrive.Conn.arrive_fin bR bM eR eM c = ok next := by
  unfold arrive.Conn.arrive_fin
  simp only [finished, ↓reduceIte]
  cases state : c.incarnation.state <;>
    simp only [state, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  all_goals first
    | exact ⟨_, rfl⟩
    | obtain ⟨tm, run, _⟩ := TcpLayerTopCloseArriveSpec.enter_time_wait_spec bR bM eR eM
        { c with incarnation.state := .TimeWait } c.now
      rw [run, bind_ok]
      exact ⟨_, rfl⟩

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
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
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
              by simp only [receives, Bool.false_eq_true, ↓reduceIte, same, arrive_has_spec,
                bind_ok, uncurry_apply_pair, owes], quiet, urgentEdge, runsLen⟩
          · exact ⟨{ urgent with incarnation.ack_owed := urgent.ack_owed }, false,
              by simp only [receives, Bool.false_eq_true, ↓reduceIte, same, arrive_has_spec,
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
    simp only [bind_ok, uncurry_apply_pair, liftRun, arrive_has_spec, lift, positionRun, eta]
    refine (congrArg (fun x => Std.bind x _) urgentRun).trans ?_
    simp only [bind_ok]
    refine (congrArg (fun x => Std.bind x _) (by simpa only [arrive_has_spec, bind_ok] using textRun)).trans ?_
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

#print axioms cast_u64_usize
#print axioms runsInv_mono_hi
#print axioms arrive_close_row_spec
#print axioms arrive_reset_sync_spec
#print axioms arrive_join_early_held_spec
#print axioms arrive_write_uncovered_spec
#print axioms arrive_hold_early_spec
#print axioms arrive_take_text_spec

end TcpLayerTopDataArriveText

#print axioms TcpLayerTopDataArriveText.evict_highest_kept_fin_spec
