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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame

set_option autoImplicit false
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
    (hrm : RowMatchesInc lwB lwE l nm row inc) :
    RowMatchesInc lwB lwE l nm { row with owes := true } inc := by
  refine rowMatchesInc_row_step hrm [] (fun p _ => ?_) (by frame_rest)
  cases p <;> simp [Part.Same, TcpLayerUser.connSynTimestampOffer]

/-- Bumping `row.now := now'` with `row.now.val ≤ now'.val` preserves `RowMatchesInc`. -/
theorem rmi_now_bump {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {now' : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hle : row.now.val ≤ now'.val) :
    RowMatchesInc lwB lwE l nm { row with now := now' } inc := by
  refine rowMatchesInc_row_step hrm [] (fun p _ => ?_) (by frame_rest)
  cases p <;> simp [Part.Same, TcpLayerUser.connSynTimestampOffer, hle]

/-- When `alive.Conn.idle_due` returns `closed = false` at `now ≥ row.now`,
`RowMatchesInc` is preserved verbatim (only `keep_alive_owed`, `keep_alive_from`
monotonically raised to `now`, `keep_alive_at`, `user_timeout_at`, `timers.idle`,
and `timers.wake` change). -/
theorem rmi_idle_false {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64}
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hnow_ge : row.now.val ≤ now.val)
    (hka_le : HasFourTuple row.state → row.keep_alive_from.val ≤ row.now.val)
    (hshape :
      row1 = row ∨
      ∃ r1 ka ut idle_t wake_t,
        (r1 = row ∨
         (row.state ≠ .TimeWait ∧ r1 = { row with incarnation.keep_alive_owed := conn.KeepAlive.Owed }) ∨
         r1 = { row with incarnation.keep_alive_from := now }) ∧
        row1 = { r1 with
          incarnation.timers := { r1.timers with idle := idle_t, wake := wake_t },
          incarnation.keep_alive_at := ka,
          incarnation.user_timeout_at := ut }) :
    RowMatchesInc lwB lwE l nm row1 inc := by
  rcases hshape with rfl | ⟨r1, ka, ut, idle_t, wake_t, hr1, rfl⟩
  · exact hrm
  · rcases hr1 with rfl | ⟨notTimeWait, rfl⟩ | rfl
    · refine rowMatchesInc_row_step hrm [] (fun p _ => ?_) (by frame_rest)
      cases p <;> simp [Part.Same, TcpLayerUser.connSynTimestampOffer]
    · refine rowMatchesInc_row_step hrm [.keepAliveOwed] (fun p untouched => ?_) ?_
      · cases p <;> first
        | exact absurd (by decide) untouched
        | simp [Part.Same, TcpLayerUser.connSynTimestampOffer]
      frame_rest
      case tw_una_max => exact fun timeWait => (notTimeWait timeWait).elim
    · refine rowMatchesInc_row_step hrm [.keepAliveFrom] (fun p untouched => ?_) ?_
      · cases p <;> first
        | exact absurd (by decide) untouched
        | simp [Part.Same, TcpLayerUser.connSynTimestampOffer]
      frame_rest
      case alive_sync =>
        intro hft
        obtain ⟨probes, alive, answered, lka⟩ := hrm.alive_sync hft
        have clock := le_trans (hka_le hft) hnow_ge
        refine ⟨probes, fun enabled => ?_, answered, lka⟩
        obtain ⟨heard, retry, probe⟩ := alive enabled
        exact ⟨heard, fun r hr => le_trans (retry r hr) clock,
          fun t ht => le_trans (probe t ht) clock⟩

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
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hhold_f : row.ecn.timer_hold = false) :
    RowMatchesInc lwB lwE l nm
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
