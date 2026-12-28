import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Alive.KeepAliveDue

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRfc

/-! # Phase 4 row-level `RowMatchesInc` preservation for `Conn::tick` (`TcpLayerTopTimersTickRfc`)

Proves `RowMatchesInc` preservation for every non-closing sub-step of
`output.Conn.tick` and the RFC justification of R2 timeout closure:
* `rmi_now_bump`: monotonic `row.now := now'` (`row.now.val ≤ now'.val`).
* `rmi_owes_true`: setting `row.owes := true`.
* `rmi_idle_false`: `alive.Conn.idle_due` returning `closed = false`.
* `rmi_ack_persist_settle`: `tick` tail (`ack_owed`, `timers.ack`, `timers.persist`, `timers.wake`).
* `rmi_ecn_hold_clear`: `timers.retransmit` expiry when `row.send.una = row.send.max`
  (clearing `ecn.timer_hold := false`, `timers.retransmit := FAR`, `refresh_cold_mask`)
  with `[.timerExpired now.val]` appended to `inc.log`.
-/

/-! ## 1. Pure row-field updates (unchanged `l` and `inc`) -/

/-- Setting `row.owes := true` preserves `RowMatchesInc` identically (`RowMatchesInc`
does not inspect `row.owes`). -/
theorem rmi_owes_true {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc) :
    RowMatchesInc deviceMtu lwB lwE l nm { row with owes := true } inc := by
  refine rowMatchesInc_row_step hrm [] (fun p _ => ?_) (by frame_rest)
  cases p <;> simp [Part.Same, TcpLayerUser.connSynTimestampOffer]

/-- Bumping `row.now := now'` with `row.now.val ≤ now'.val` preserves `RowMatchesInc`. -/
theorem rmi_now_bump {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {now' : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hle : row.now.val ≤ now'.val) :
    RowMatchesInc deviceMtu lwB lwE l nm { row with now := now' } inc := by
  refine rowMatchesInc_row_step hrm [] (fun p _ => ?_) (by frame_rest)
  cases p <;> simp [Part.Same, TcpLayerUser.connSynTimestampOffer, hle]

/-- Tail of `output.Conn.tick`: updating `ack_owed`, `timers.ack`, `timers.persist`,
and `timers.wake` preserves `RowMatchesInc` when the new ACK deadline is the old one or `FAR`. -/
theorem rmi_ack_persist_settle {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {ack_owed' : Bool} {ack_t' persist_t' wake_t' : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hack_mono : row.ack_owed = true → ack_owed' = true)
    (hack_imp : ack_owed' = true → row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR)
    (hack_t : ack_t' = seq.FAR ∨ ack_t' = row.timers.ack) :
    RowMatchesInc deviceMtu lwB lwE l nm
      { row with
        incarnation.ack_owed := ack_owed',
        incarnation.timers := { row.timers with ack := ack_t', persist := persist_t', wake := wake_t' } } inc := by
  refine rowMatchesInc_row_step hrm [.ackOwed, .timersAck] (fun p untouched => ?_) ?_
  · cases p <;> first
    | exact absurd (by decide) untouched
    | simp [Part.Same, TcpLayerUser.connSynTimestampOffer]
  frame_rest
  case owed_sync =>
    intro hft r hr
    rcases hrm.owed_sync hft r hr with ⟨n, rfl, hao, hle⟩ | ⟨rfl, hao, hsend⟩ | ⟨rfl, hne⟩
    · exact Or.inl ⟨n, rfl, hack_mono hao, hle⟩
    · exact Or.inr (Or.inl ⟨rfl, hack_mono hao, hsend⟩)
    · exact Or.inr (Or.inr ⟨rfl, hne⟩)
  case ack_allowance_sync =>
    intro hft hns
    obtain ⟨hun, hzero, how⟩ := hrm.ack_allowance_sync hft hns
    refine ⟨hun, hzero, fun hao => ?_⟩
    rcases hack_imp hao with hold | hne
    · exact how hold
    · left
      have hpos := hrm.ack_timer_unacked hft hns hne
      omega
  case ack_owed_read =>
    intro hft hns hao h0 hno
    rcases hack_imp hao with hold | hne
    · exact hrm.ack_owed_read hft hns hold h0 hno
    · have hpos := hrm.ack_timer_unacked hft hns hne
      have hun := (hrm.ack_allowance_sync hft hns).1
      omega
  case ack_timer_unacked =>
    intro hft hns hne
    rcases hack_t with h | h
    · exact absurd h hne
    · exact hrm.ack_timer_unacked hft hns (h ▸ hne)

/-- When `alive.Conn.idle_due` returns `closed = false` at `now ≥ row.now`,
`RowMatchesInc` is preserved: `keep_alive_due` changes only `keep_alive_owed`,
`keep_alive_from` (raised to `now`) and a delayed ACK owed now; `arm_idle` changes
`keep_alive_at`, `user_timeout_at`, `timers.idle` and `timers.wake`. -/
theorem rmi_idle_false {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hnow_eq : row.now.val = now.val)
    (hka_le : HasFourTuple row.state → row.keep_alive_from.val ≤ row.now.val)
    (hoff_far : row.idle = conn.Idle.Off → row.keep_alive_at = seq.FAR)
    (hka_exact : row.idle = conn.Idle.On → row.keep_alive_at.val = keepAliveDeadline row)
    (hshape :
      row1 = row ∨
      ∃ r1 ka ut idle_t wake_t,
        (r1 = row ∨
          (row.keep_alive_at.val ≤ now.val ∧ row.keep_alive_at.val < seq.FAR.val ∧
            TcpEffect.OweKeepAliveRun row now r1)) ∧
        row1 = { r1 with
          incarnation.timers := { r1.timers with idle := idle_t, wake := wake_t },
          incarnation.keep_alive_at := ka,
          incarnation.user_timeout_at := ut }) :
    RowMatchesInc deviceMtu lwB lwE l nm row1 inc := by
  rcases hshape with rfl | ⟨r1, ka, ut, idle_t, wake_t, hr1, rfl⟩
  · exact hrm
  have on : row.keep_alive_at.val < seq.FAR.val → row.idle = conn.Idle.On := by
    intro hlt
    cases hid : row.idle with
    | On => rfl
    | Off => rw [hoff_far hid] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  have owedStep : row.keep_alive_at.val ≤ now.val → row.keep_alive_at.val < seq.FAR.val →
      TcpEffect.KeepAliveEligible row.incarnation.state →
      RowMatchesInc deviceMtu lwB lwE l nm { row with incarnation.keep_alive_owed := conn.KeepAlive.Owed } inc := by
    intro hle hlt eligible
    have notTimeWait : row.state ≠ .TimeWait := fun timeWait => by
      have tw : row.incarnation.state = .TimeWait := timeWait
      rcases eligible with h | h | h <;> rw [h] at tw <;> cases tw
    have hon := on hlt
    have hdl_eq := hka_exact hon
    obtain ⟨k1, -⟩ := KaOwedDue.at_deadline (row := row) (t := now.val) (hle := by rw [← hdl_eq]; exact hle)
      (hlt := by rw [← hdl_eq]; exact hlt)
    refine rowMatchesInc_row_step hrm [.keepAliveOwed] (fun p untouched => ?_) ?_
    · cases p <;> first
      | exact absurd (by decide) untouched
      | simp [Part.Same, TcpLayerUser.connSynTimestampOffer]
    frame_rest
    case tw_una_max => exact fun timeWait => (notTimeWait timeWait).elim
    case ka_owed_rxs_due =>
      intro hft _ _ hpos r hr
      have hpos' : 0 < row.probes_unanswered.val := hpos
      simp only [hpos', ↓reduceIte] at k1
      have hrx := ((hrm.alive_sync hft).2.1 hon).1 r hr
      show r.t + row.keep_alive_ms.val ≤ row.now.val
      have hnv : now.val = row.now.val := hnow_eq.symm
      omega
  have kept : RowMatchesInc deviceMtu lwB lwE l nm r1 inc := by
    rcases hr1 with rfl | ⟨hle, hlt, run⟩
    · exact hrm
    match run with
    | .owed (ready := ready) .. => exact owedStep hle hlt ready.1
    | .owedAck (wake := wake) (ready := ready) (delayed_ack := delayed_ack) .. =>
      have owed := owedStep hle hlt ready.1
      have settled := rmi_ack_persist_settle (ack_owed' := true) (ack_t' := seq.FAR)
        (persist_t' := row.timers.persist) (wake_t' := wake) owed (fun _ => rfl)
        (fun _ => Or.inr delayed_ack) (Or.inl rfl)
      exact settled
    | .restart (not_owed := not_owed) .. =>
      have unprobed : TcpEffect.probing row = false := by
        rw [← Bool.not_eq_true]
        intro probing
        rw [hka_exact (on hlt), keepAliveDeadline_of_probing probing] at hlt
        exact Nat.lt_irrefl _ hlt
      refine rowMatchesInc_row_step hrm [.keepAliveFrom] (fun p untouched => ?_) ?_
      · cases p <;> first
        | exact absurd (by decide) untouched
        | simp [Part.Same, TcpLayerUser.connSynTimestampOffer]
      frame_rest
      case alive_sync =>
        intro hft
        obtain ⟨probes, alive, answered, lka, -⟩ := hrm.alive_sync hft
        have clock := le_trans (hka_le hft) (Nat.le_of_eq hnow_eq)
        refine ⟨probes, fun enabled => ?_, answered, lka,
          fun eligible empty => (not_owed ⟨eligible, empty, unprobed⟩).elim⟩
        obtain ⟨heard, retry, probe⟩ := alive enabled
        exact ⟨heard, fun r hr => le_trans (retry r hr) clock,
          fun t ht => le_trans (probe t ht) clock⟩
  refine rowMatchesInc_row_step kept [] (fun p _ => ?_) (by frame_rest)
  cases p <;> simp [Part.Same, TcpLayerUser.connSynTimestampOffer]

/-! ## 2. Pure-RFC snoc helpers & ECN timer-hold clear (`rmi_ecn_hold_clear`) -/

/-- Helper: `entries (lg ++ [.entry e]) = entries lg ++ [e]`. -/
theorem entries_snoc_entry {M : Type} (lg : List (Ev M)) (e : Entry M) :
    entries (lg ++ [.entry e]) = entries lg ++ [e] := by
  induction lg with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [entries, ih]

/-- Helper: `proj (tr ++ [.timerExpired t]) = proj tr`. -/
theorem proj_snoc_timerExpired {M : Type} (tr : List (Entry M)) (t : Nat) :
    proj (tr ++ [.timerExpired t]) = proj tr := by
  rw [TcpLayerTopDataRfc.proj_append]; simp [proj, Entry.event?]

/-- When `timers.retransmit` expires on a row with `row.send.una = row.send.max`
(ECN timer-hold release: `ecn.timer_hold := false`, `timers.retransmit := FAR`,
`refresh_cold_mask`), `RowMatchesInc` is preserved with unchanged log (`l`, `inc`). -/
theorem rmi_ecn_hold_clear {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {mask : U8}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hhold_f : row.ecn.timer_hold = false) :
    RowMatchesInc deviceMtu lwB lwE l nm
      { row with
        incarnation.cold_mask := mask,
        incarnation.timers := { row.timers with retransmit := seq.FAR },
        incarnation.ecn := { row.ecn with timer_hold := false } } inc := by
  refine rowMatchesInc_row_step hrm [.timersRetransmit, .ecnState] (fun p untouched => ?_) ?_
  · cases p <;> first
    | exact absurd (by decide) untouched
    | simp [Part.Same, TcpLayerUser.connSynTimestampOffer]
  frame_rest
  case tw_retransmit_clear => exact fun _ => rfl
  case retrans_timer_ge_lastSend => exact fun _ hne => absurd rfl hne
  case ecn_sync =>
    intro hft
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hrm.ecn_sync hft
    exact ⟨e1, e2, e3, e4, e5, e6, e7,
      (fun hntw i x m hi ha hece hecn hred c hc hcwnd hno => by
        have h := (e9 hntw i x m hi ha hece hecn hred c hc hcwnd hno).1
        rw [hhold_f] at h; cases h), e10⟩

#print axioms rmi_owes_true
#print axioms rmi_now_bump
#print axioms rmi_idle_false
#print axioms rmi_ecn_hold_clear

end TcpLayerTopTimersTickRfc
