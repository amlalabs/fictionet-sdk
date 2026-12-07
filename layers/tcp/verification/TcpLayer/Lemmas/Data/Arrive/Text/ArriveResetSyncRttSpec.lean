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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Data.Arrive.Core.ArriveNoteUrgentSpec
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Conn.ReopenStateHasSaved

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataArriveCore

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveText

/-! # Per-function `*_spec` lemmas for synchronized RX text assembly & reset (`arrive.rs`)

Total, invariant-independent per-function specifications for:
* `arrive.Conn.close_row`, `arrive.Conn.reset` (for `state ≠ .SynReceived`)
* `arrive.Conn.join_early_held`, `arrive.Conn.join_early`
* `arrive.Conn.hold_early`
* `arrive.Conn.take_text`

All proofs use named field projections (`c.field`, `{ c with ... }`) and compose
strictly through callee `*_spec` lemmas.
-/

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
        incarnation.retrans.first_handoff := .None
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
    have hcl_early : assemble.Runs.clear eR eM c2.early = ok { c2.early with len := 0#usize, dropped := 0#u64 } :=
      TcpEffect.runs_clear_eq eR eM c2.early
    have hcl_sack : assemble.Runs.clear eR eM c2.sacked = ok { c2.sacked with len := 0#usize, dropped := 0#u64 } :=
      TcpEffect.runs_clear_eq eR eM c2.sacked
    set c1 := { c2 with
      send_buffer := rtx
      recv_buffer := rrx, early := { c2.early with len := 0#usize, dropped := 0#u64 }
      sacked := { c2.sacked with len := 0#usize, dropped := 0#u64 } }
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
      simpa only [conn.ReopenState.has_saved_eq, hsav, lift, bind_ok, uncurry_apply_pair,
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
      simp [conn.Conn.state, conn.ReopenState.has_saved_eq, hs, ho, hsav, lift, bind_ok] at hne hc'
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

/-! ## `arrive.Conn.take_text` -/

theorem conn_eq_compose_write_join {B E : Type} (x y z : conn.Conn B E)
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

export TcpLayerTier1 (hold_fin_returns)

/-- A duplicate peer FIN only writes ACK debt and may restart TIME-WAIT. -/
theorem arrive_fin_already_received {B E : Type}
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

#print axioms cast_u64_usize
#print axioms runsInv_mono_hi
#print axioms arrive_close_row_spec
#print axioms arrive_reset_sync_spec
#print axioms arrive_join_early_held_spec
#print axioms arrive_write_uncovered_spec
end TcpLayerTopDataArriveText

#print axioms TcpLayerTopDataArriveText.evict_highest_kept_fin_spec
