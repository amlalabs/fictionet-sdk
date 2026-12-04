import TcpLayer.Lemmas.Row.Recovery.R1.Tick
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Row.Recovery.Rto
import TcpLayer.Lemmas.CongFloor
import TcpLayer.Lemmas.Handshake.SynSent.Due
import TcpLayer.Lemmas.Handshake.SynSent.Process
import TcpLayer.Lemmas.Handshake.SynSent.Compose
import TcpLayer.Lemmas.Data.PhaseSelect.Plus
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Residual
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.Timers
import TcpLayer.Lemmas.Row.Reads.Frame
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Keep
/-! # `SYN-SENT` due-tick arrival over the carried relation (`TcpLayerTopHandshakeSynSentDuePlus`)

Carries `TcpTopInvPlus` (`RowsInvPlus` = `RowsInv` + `RecordsInv`: `RowRecovery`,
`RowReads`, `RowPathCong`, `RowSackCong`, and `SavedEst`) across a due
`SYN-SENT` timer tick (`Tcp.tick_row_for_take` during `arrive`) and wires the
resulting post-tick `TcpTopInvPlus` state directly into the `SYN-SENT` process
and remainder continuations:

1. **`recordsInv_of_rowsEquiv` & `rowsInvPlus_of_rowsEquiv`**: transfer
   `RecordsInv` and `RowsInvPlus` across `TcpRowsEquiv`.
2. **`lastRecords_synSent_calm_tick`**: carries `LastRecords` (`RowRecords` +
   `SavedEst`) across the calm-tick branch of `Conn::tick` on a due sent
   `SYN-SENT` row unconditionally (using `SynSentFresh.ack_far` to show the
   delayed-ACK timer does not fire, so `rowRecords_of_same` applies with zero
   extra hypotheses).
3. **`rowRecords_synSent_rto_backoff` & `lastRecords_synSent_rto_backoff`**:
   carries `RowRecovery` (`RowRecovery.backoff`), `RowReads` (`RowReads.frame` +
   `synSent_of_same`), `RowPathCong` (`RowPathCong.of_same`), `RowSackCong`
   (`RowSackCong.of_empty`), and `SavedEst` (`SavedEst.of_not_synReceived`)
   across an RTO backoff on a due sent `SYN-SENT` row.
4. **`synSent_due_tick_plus`**: upgrades `synSent_arrival_due_tick` to preserve
   `RowsInvPlus` and `TcpTopInvPlus` across all four reachable branches of
   `Tcp.tick_row_for_take` on a due sent `SYN-SENT` row (idle close, R2 active
   abort, RTO backoff, and calm tick).
5. **`SynSentDuePlusInputs`, `arrive_synSent_due_sent_plus`,
   `synSent_due_arrive_plus`, and `synSentRemainder_of_plus`**: mirror
   `SynSentDueInputs` with `H : TcpTopInvPlus mem laws config key after l' h`
   handed to `processOwedPos` and `processTakenEmptyQueue`, and discharge the
   full `SYN-SENT` due-tick arrival arm and `SynSentRemainder`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerTopHandshakeSynSentDue
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopTimersTickRelOut (TickFrame)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads SynSentFresh OurSynIss)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickRtoOk
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerArrive (ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentDuePlus

/-! ## Section 1: `TcpRowsEquiv` transfer for `RecordsInv` and `RowsInvPlus` -/

theorem recordsInv_of_rowsEquiv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s0 s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (heq : TcpRowsEquiv mem s0 s) (hrec : RecordsInv laws s cs) :
    RecordsInv laws s0 cs :=
  recordsInv_of_rows hrec heq.2.2.2.2.2.2.2.2.2.2.2.2.1 heq.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem rowsInvPlus_of_rowsEquiv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (heq : TcpRowsEquiv mem s0 s) (hrows : RowsInvPlus mem laws config key s cs l) :
    RowsInvPlus mem laws config key s0 cs l :=
  ⟨rowsInv_of_rowsEquiv heq hrows.1, recordsInv_of_rowsEquiv heq hrows.2⟩

private theorem slot_row_eq {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

private theorem far_or_gt_of_not_due {t eff : U64}
    (h : ¬ (t.val ≤ eff.val ∧ t.val < seq.FAR.val)) :
    t = seq.FAR ∨ eff.val < t.val := by
  by_cases hlt : t.val < seq.FAR.val
  · right; omega
  · left
    have hfar : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
    have hb : t.val < 2 ^ 64 := t.hBounds
    exact UScalar.eq_of_val_eq (by omega)

private theorem idleKept_now {B E : Type} {row rowI : conn.Conn B E} {now : U64}
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E) rowI now) :
    rowI.now = now := by
  rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
  · rfl
  · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl

private theorem idleKept_user_timeout_at {B E : Type} {row rowI : conn.Conn B E} {now : U64}
    (hout : row.send.una.val < row.send.max.val)
    (hUtExact : row.idle = conn.Idle.On → row.user_timeout_at.val = userTimeoutDeadline row)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn B E) with owes := true } : conn.Conn B E) rowI now) :
    rowI.user_timeout_at = row.user_timeout_at := by
  rcases hk with rfl | ⟨hon, r1, ka, ut, it, wt, hr1, rfl, _, hut, _⟩
  · rfl
  · apply UScalar.eq_of_val_eq
    change ut.val = row.user_timeout_at.val
    rw [hut, hUtExact hon]
    rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;>
      simp only [userTimeoutDeadline, hout, ↓reduceIte]

private theorem runPre_of_slotInv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize} {row : conn.Conn Bf Rn}
    (hinv : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao slot row)
    (hft : HasFourTuple row.state) :
    TcpLayerTopTimersTickReturnRun.RunPre row := by
  have hfr := hinv.slot_wf.connected
  obtain ⟨_, a2, a3, a4, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hfr hft
  obtain ⟨e1, _, e3, e4, -⟩ := hinv.idle_deadlines_exact
  exact
    { iss := fun _ => a2
      una := Nat.le_trans a3 a4
      diff := (span_of_room a6)
      mss := a26.1
      cfg := hinv.rtt_min_floor.2
      valid := a17
      bounded := a18
      rto_lo := a19
      rto_hi := a20
      idle_exact := ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩ }

private theorem synSent_idle_not_due_after {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s' : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)} {l' : List (CallsEv Msg)}
    {slot : Usize} {row row1 : conn.Conn Bf Rn} {eff : U64}
    (nb' : NotBeforeInv mem laws s' cs' l')
    (slot' : SlotSome mem s' slot row1)
    (hss1 : row1.state = .SynSent)
    (hnoIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff)
    (hut_eq : row1.user_timeout_at = row.user_timeout_at) :
    row1.timers.idle = seq.FAR ∨ eff.val < row1.timers.idle.val := by
  obtain ⟨e1, _, e3, e4, -⟩ := nb'.idle_deadlines_exact slot row1 slot'
  have hut : row1.user_timeout_at = seq.FAR ∨ eff.val < row1.user_timeout_at.val := by
    rw [hut_eq]; exact far_or_gt_of_not_due hnoIdle.1
  cases hi : row1.idle with
  | Off =>
    have hka := (e3 hi).1
    have hutF := (e3 hi).2.1
    left
    apply UScalar.eq_of_val_eq
    rw [e1, hka, hutF, Nat.min_self]
  | On =>
    have hka : row1.keep_alive_at.val = seq.FAR.val := by
      rw [(e4 hi).1]; unfold keepAliveDeadline; simp [hss1]
    rcases hut with hutF | hutGt
    · left
      apply UScalar.eq_of_val_eq
      rw [e1, hka, hutF, Nat.min_self]
    · right
      have hfar := TcpLayerTopTimersTickRow.u64_val_le_far row1.user_timeout_at
      rw [e1, hka, Nat.min_eq_right hfar]
      exact hutGt

/-! ## Section 2: `LastRecords` across a `SYN-SENT` calm tick -/

/-- Across the calm-tick branch of `Conn::tick` on a `SYN-SENT` row, the delayed-ACK
timer is `seq.FAR` (`SynSentFresh.ack_far`), so the tail leaves `timers.ack` and
`ack_owed` unchanged and `rowRecords_of_same` carries `RowRecords` unconditionally. -/
theorem rowRecords_synSent_calm_tick {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row rowI row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64} {a' : Bool} {at' pt' wt' : U64}
    (old : RowRecords lwE row inc)
    (hss : row.state = .SynSent)
    (hle_now : row.now.val ≤ now.val)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hack_s : if rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = rowI.ack_owed ∧ at' = rowI.timers.ack)
    (hrow1 : row1 = { rowI with
      incarnation.ack_owed := a',
      incarnation.timers := { rowI.timers with ack := at', persist := pt', wake := wt' } })
    (hpt : pt' = seq.FAR ∨ pt' = rowI.timers.persist) :
    RowRecords lwE row1 inc := by
  have hack_far : row.timers.ack = seq.FAR := (old.2.1.syn_sent hss).ack_far
  -- SYN-SENT runs no persist timer (`RowReads.syn_timers_quiet`): the tail keeps it FAR
  have hptR : pt' = row.timers.persist := by
    have hper0 := (old.2.1.syn_timers_quiet (Or.inl hss)).2.1
    rcases hpt with h | h
    · rw [h, hper0]
    · rw [h]
      rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
      · rfl
      · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
  have hackI_far : rowI.timers.ack = seq.FAR := by
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · exact hack_far
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> exact hack_far
  have hnot_due_ack : ¬ (rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val) := by
    rw [hackI_far]; exact fun h => Nat.lt_irrefl _ h.2
  rw [ite_eq_right hnot_due_ack] at hack_s
  obtain ⟨ha', hat'⟩ := hack_s
  subst hrow1; subst ha'; subst hat'
  rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
  · exact rowRecords_of_append (es := []) (persist := hptR) old rfl rfl rfl rfl (SendColdKept.of_eq rfl)
      rfl rfl rfl rfl rfl hle_now rfl
      (fun st => TcpLayerTopRowReads.synSent_of_same old.2.1.syn_sent id id rfl rfl rfl rfl rfl rfl rfl id
        rfl rfl hle_now rfl rfl rfl id rfl rfl (fun o => TcpLayerTopRowReads.ourSynIss_of_send o rfl)
        rfl rfl id id id (fun _ => id) st)
      rfl rfl rfl id id id id rfl rfl rfl (by simp) (by simp) (by simp) id rfl rfl rfl rfl rfl rfl id
      rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl
  · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;>
      exact rowRecords_of_append (es := []) (persist := hptR) old rfl rfl rfl rfl (SendColdKept.of_eq rfl)
        rfl rfl rfl rfl rfl hle_now rfl
        (fun st => TcpLayerTopRowReads.synSent_of_same old.2.1.syn_sent id id rfl rfl rfl rfl rfl rfl rfl id
          rfl rfl hle_now rfl rfl rfl id rfl rfl (fun o => TcpLayerTopRowReads.ourSynIss_of_send o rfl)
          rfl rfl id id id (fun _ => id) st)
        rfl rfl rfl id id id id rfl rfl rfl (by simp) (by simp) (by simp) id rfl rfl rfl rfl rfl rfl id
        rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl

/-- `LastRecords` across the calm-tick branch of `Conn::tick` on a `SYN-SENT` row. -/
theorem lastRecords_synSent_calm_tick {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row rowI row1 : conn.Conn Bf Rn} {L : List (Inc Msg)}
    {now : U64} {a' : Bool} {at' pt' wt' : U64}
    (old : LastRecords lwE row L)
    (hss : row.state = .SynSent)
    (hst1 : row1.state = .SynSent)
    (hle_now : row.now.val ≤ now.val)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hack_s : if rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = rowI.ack_owed ∧ at' = rowI.timers.ack)
    (hrow1 : row1 = { rowI with
      incarnation.ack_owed := a',
      incarnation.timers := { rowI.timers with ack := at', persist := pt', wake := wt' } })
    (hpt : pt' = seq.FAR ∨ pt' = rowI.timers.persist) :
    LastRecords lwE row1 L :=
  ⟨fun inc hlast => rowRecords_synSent_calm_tick (old.last inc hlast) hss hle_now hk hack_s hrow1 hpt,
    SavedEst.of_not_synReceived (by rw [hst1]; exact fun h => nomatch h)⟩

/-! ## Section 3: `RowRecords` and `LastRecords` across a `SYN-SENT` RTO backoff -/

private theorem quiet_of_restKind {t : Nat} {e : Entry Msg}
    (h : RestKind t e) : TcpLayerTopRowRecovery.Quiet e := by
  rcases h with ⟨c, rfl⟩ | rfl | rfl | rfl
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inr ⟨t, rfl⟩, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩

/-- Extract the additional preserved fields (`send_cold.path_mss`, `retrans.probe_seen`,
`incarnation.last_send`, `retrans.first_handoff`, `retrans.probe_at` and
`send_cold.first_syn_ack`) across a non-closing RTO backoff from `IdleKept` and
`retransmit_timeout_spec`. -/
private theorem rto_backoff_extra_fields {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row rowI r2 row1 : conn.Conn Bf Rn} {a' : Bool} {at' pt' wt' : U64}
    (hinv : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao slot row)
    (hbr : TickRtoBackoff row clk)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := clk } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI clk)
    (hstep : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst rowI clk = ok r2)
    (hrow1 : row1 = { r2 with
      incarnation.ack_owed := a',
      incarnation.timers := { r2.timers with ack := at', persist := pt', wake := wt' } }) :
    row1.send_cold.path_mss = row.send_cold.path_mss ∧
      row1.retrans.probe_seen = row.retrans.probe_seen ∧
      row1.incarnation.last_send = row.incarnation.last_send ∧
      row1.retrans.first_handoff = row.retrans.first_handoff ∧
      row1.retrans.probe_at = row.retrans.probe_at ∧
      row1.send_cold.first_syn_ack = row.send_cold.first_syn_ack := by
  have ⟨_, hwk, noIdle, hrt, hlt, noR2⟩ := hbr
  have hcl := hinv.slot_wf.closed
  have hli := hinv.slot_wf.listener
  have hfr := hinv.slot_wf.connected
  have hft : HasFourTuple row.state := by
    have hwf : row.timers.wake ≠ seq.FAR := fun he => by
      have hlt_far := hwk.2
      rw [he] at hlt_far
      exact Nat.lt_irrefl _ hlt_far
    cases hs : row.state with
    | Closed => exact absurd (hcl hs).2.1 hwf
    | Listen => exact absurd (hli hs).1 hwf
    | _ => trivial
  obtain ⟨_, _, _, _, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hfr hft
  obtain ⟨_, _, _, _, _, _, f7, _, _, f10, _, _, _, _, _, _, _, _, f19, f20, f21⟩ :=
    TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
  have hI_eqs : rowI.send_cold = row.send_cold ∧
      rowI.incarnation.last_send = row.incarnation.last_send := by
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · exact ⟨rfl, rfl⟩
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> exact ⟨rfl, rfl⟩
  have hltI : rowI.send.una.val < rowI.send.max.val := by rw [f10]; exact hlt
  have flight : rowI.send.max ≠ rowI.send.una := fun same => by
    rw [same] at hltI; exact Nat.lt_irrefl _ hltI
  have noR2AfterIdle : ¬ RtoR2Hit rowI clk := fun reached =>
    noR2 ((rtoR2Hit_idleKept hk).mp reached)
  obtain ⟨rtoRow, rtoRun, _, backoff⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    rowI clk (Nat.le_of_lt hltI) (by rw [f10]; exact (span_of_room a6))
    (by rw [f19]; exact a26.1) (by rw [f21]; exact hinv.rtt_min_floor.2)
    (by rw [f21]; exact a17) (by rw [f20]; exact a18)
    (by rw [f20]; exact a19) (by rw [f20]; exact a20)
  have rtoEq : r2 = rtoRow := ok_inj (hstep.symm.trans rtoRun)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, afterRto, _⟩ :=
    ((backoff noR2AfterIdle).resolve_left (fun waiting => flight waiting.1)).2
  dsimp only at afterRto
  rw [hrow1, rtoEq]
  by_cases advice : RtoR1Due rowI clk <;>
    unfold RtoR1Due at advice <;>
    dsimp only at advice <;>
    simp only [advice, ↓reduceIte] at afterRto <;>
    rw [afterRto] <;>
    exact ⟨congrArg (·.path_mss) hI_eqs.1, congrArg (·.probe_seen) f7, hI_eqs.2,
      congrArg (·.first_handoff) f7, congrArg (·.probe_at) f7,
      congrArg (·.first_syn_ack) hI_eqs.1⟩

/-- On a `SYN-SENT` row (`row.state = .SynSent`, `row.send.iss < row.send.max`),
`established inc.agreed inc.proto = false` and `ectEver inc.proto = false`, so
an RTO backoff preserves `inc.proto` unchanged (`afterInc.proto = inc.proto`). -/
private theorem synSent_backoff_proto_eq {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (reads : RowReads row inc)
    (hss : row.state = .SynSent)
    (hsent : row.send.iss.val < row.send.max.val)
    (c' : congestion.Congestion) (clk : U64) :
    established inc.agreed inc.proto = false ∧
      ectEver inc.proto = false ∧
      (Inc.appendOwn inc ((rtoEntries inc row c' clk).map Ev.entry)).proto = inc.proto := by
  have hft : HasFourTuple row.state := by rw [hss]; trivial
  have hest : established inc.agreed inc.proto = false := by
    have hph := matched.phase_eq
    have hne := matched.not_ended
    unfold phase rowPhase at hph
    simp only [hne, hss, hsent, ↓reduceIte, Bool.false_eq_true] at hph
    cases he : established inc.agreed inc.proto
    · rfl
    · rw [he] at hph; simp at hph
  have hect : ectEver inc.proto = false := by
    have hecn_off : row.agreed.ecn = .Off := (reads.syn_sent hss).ecn_off
    cases he : ectEver inc.proto
    · rfl
    · have hon := (matched.ecn_sync hft).1 he
      rw [hecn_off] at hon; cases hon
  refine ⟨hest, hect, ?_⟩
  change proj (entries (Inc.appendOwn inc ((rtoEntries inc row c' clk).map Ev.entry)).log) = inc.proto
  rw [appendOwn_entries, entries_map_entry, rtoEntries, proj_backoff, hect, Bool.and_false]
  rfl

/-- **`RowRecords` across an RTO backoff on a `SYN-SENT` row.** -/
theorem rowRecords_synSent_rto_backoff {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    (hinv : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao slot row)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (old : RowRecords (runsLaw laws) row inc)
    (hss : row.state = .SynSent)
    (hsent : row.send.iss.val < row.send.max.val)
    (hbr : TickRtoBackoff row clk)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok row1)
    (retry : BackoffRetry (tcpLocalConfigOf config.receive_bytes key) inc row clk)
    (containsAfter :
      let es := rtoEntries inc row row1.congestion clk
      let after := Inc.appendOwn inc (es.map Ev.entry)
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row1.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto after.agreed (entries after.log)).estimate) :
    let es := rtoEntries inc row row1.congestion clk
    RowRecords (runsLaw laws) row1 (Inc.appendOwn inc (es.map Ev.entry)) := by
  dsimp only at containsAfter ⊢
  set es := rtoEntries inc row row1.congestion clk
  set afterInc := Inc.appendOwn inc (es.map Ev.entry)
  have hft : HasFourTuple row.state := by rw [hss]; trivial
  have hpre : TcpLayerTopTimersTickReturnRun.RunPre row := runPre_of_slotInv hinv hft
  obtain ⟨_, rowI, r2, a', at', pt', wt', ⟨hk, _⟩, hstep, hack_s, hpers_s, hwt, hrow1,
    hkarn_false, hdeadline, _, _, huna_since, hprobe_since, _, hack_timer, _, _, hnext_rto, _,
    hecn, hcong, hloss, fields, _, _, keptParts⟩ :=
    tick_rto_shape
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      hinv rfl hbr hrun
  obtain ⟨hpath_mss, hprobe_seen, hlast_send, hfirst_handoff, hprobe_at, hfsa⟩ :=
    rto_backoff_extra_fields hinv hbr hk hstep hrow1
  obtain ⟨hnest, _, hproto_eq⟩ :=
    synSent_backoff_proto_eq matched old.2.1 hss hsent row1.congestion clk
  have hstate : row1.state = row.state := keptParts .state (by decide)
  have hstSs : row1.state = .SynSent := hstate.trans hss
  have hiss : row1.send.iss = row.send.iss := keptParts .sendIss (by decide)
  have huna : row1.send.una = row.send.una := keptParts .sendUna (by decide)
  have hsmax : row1.send.max = row.send.max := keptParts .sendMax (by decide)
  have hunaEqIss : row.send.una = row.send.iss := (hinv.syn_una_iss_sync hft).1 (Or.inl hss)
  have houtstanding : row.send.una.val < row.send.max.val := hbr.2.2.2.2.1
  have hnow_le : row.now.val ≤ row1.now.val := by
    rw [fields.clock_eq]; exact hinv.row_now_le
  have hentries : entries afterInc.log = entries inc.log ++ es := by
    rw [appendOwn_entries, entries_map_entry]
  have hagreed : afterInc.agreed = inc.agreed := appendOwn_agreed _ _
  have hack_far0 : row.timers.ack = seq.FAR := (old.2.1.syn_sent hss).ack_far
  have hack_far1 : row1.timers.ack = seq.FAR := by
    rcases hack_timer with hfar | hsame
    · exact hfar
    · exact hsame.trans hack_far0
  have hack_eq : row1.timers.ack = row.timers.ack := hack_far1.trans hack_far0.symm
  -- 1. `RowRecovery row1 afterInc`
  have hRec1 : RowRecovery row1 afterInc := by
    have heo : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val) := by
      rw [TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched hft (hpre.iss hft)
        hpre.una hpre.diff, ite_eq_left houtstanding]
    have hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val :=
      (matched.snd_sync hft hsent).2.2.1
    have hrec_max : row1.congestion.recover.val + 1 = row.send.max.val := by
      have h0 := hcong.2.2.1
      omega
    have hcnt : row1.retrans.retransmissions.val =
        min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired clk.val])
          (UInt32.ofNat row.send.una.val)) U8.max := by
      rw [fields.counted_expiry]; exact retry.1
    let esRest : List (Entry Msg) := backoffRest clk.val (rtoCong inc row row1.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe row && ectEver inc.proto) (rtoR1Hit row clk) (rtoR1Report row clk)
    have hlog_cons : entries afterInc.log = entries inc.log ++ .timerExpired clk.val :: esRest := by
      rw [hentries]
      exact congrArg (entries inc.log ++ ·) (rtoBackoffEntries_eq _ _ _ _ _)
    have hquiet : ∀ e ∈ esRest, TcpLayerTopRowRecovery.Quiet e :=
      fun _ he => quiet_of_restKind (restKind_of_mem he)
    have htimeout : row1.congestion.recovery = .Timeout := by
      have h0 := hcong.2.2.2.1
      simp only [hunaEqIss, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte] at h0
      exact h0
    have hlastText : TcpLayerTopRowRecovery.lastTextSendAt (entries afterInc.log) =
        TcpLayerTopRowRecovery.lastTextSendAt (entries inc.log) := by
      unfold TcpLayerTopRowRecovery.lastTextSendAt
      have hproj : proj (entries afterInc.log) = proj (entries inc.log) := hproto_eq
      rw [hproj]
    exact old.1.of_rto
      (iwCount := fun _ => TcpLayerTopRowIwCount.IwCount.of_not_est (hproto_eq.symm ▸ hagreed.symm ▸ hnest))
      (ltCredit := fun _ => TcpLayerTopRowIwCount.LtCredit.of_not_est (hproto_eq.symm ▸ hagreed.symm ▸ hnest)) fields (fun _ => hft) heo hnxt hiss huna hsmax hpre.diff hrec_max
      huna_since.2 hcnt hagreed hlog_cons hquiet houtstanding
      (by rw [hnext_rto, huna]; simp_all) (fun _ => htimeout)
      (fun oldEst _ => containsAfter (oldEst hft))
      (fun oldLs => TcpLayerTopRowRecovery.lastSendLe_of_same oldLs (fun _ => hft) hlast_send hlastText)
      (fun o => TcpLayerTopRowRecovery.DeferredOriginRowInv.of_flight
        (by rw [huna, hsmax]; exact houtstanding)
        (by rw [hfirst_handoff]; exact o.flight_no_handoff houtstanding)
        (by
          rw [hagreed, hlog_cons, show entries inc.log ++ .timerExpired clk.val :: esRest =
            (entries inc.log ++ [.timerExpired clk.val]) ++ esRest by simp]
          exact TcpLayerTopRowRecovery.syn_prefix_sync_append_quiet inc.agreed _ _ hquiet
            (TcpLayerTopRowRecovery.syn_prefix_sync_snoc_timer inc.agreed _ clk.val o.syn_prefix_sync)))
      (fun u => u.of_armed hft (Or.inl houtstanding)
        (fun h0 => by have hlt := hbr.2.2.2.1.2; rw [h0] at hlt; exact Nat.lt_irrefl _ hlt)
        huna_since.2)
      (fun _ => TcpLayerTopRowRecovery.flightCover_of_syn_only
        (by rw [hsmax, hiss]; exact (hinv.pre_sync_clean.2.2 hss).2.2.1)
        (Nat.le_of_eq (by rw [hiss, huna, hunaEqIss])))
      (fun r => TcpLayerTopTimersTickRecordInputs.resentSync_backoff matched r (fun _ => hft) hft
        (hpre.iss hft) houtstanding heo hiss huna hsmax hloss.1 hcong.2.2.2.1 hagreed hlog_cons
        hquiet)
      (fun o => TcpLayerTopRowRecovery.FastGate.of_timeout o (fun _ => hft) (by rw [hstate])
        (by rw [show row1.agreed = row.agreed from keptParts .agreed (by decide)])
        (keptParts .repair (by decide)) (by rw [hsmax]; exact hrec_max)
        (fun hl => TcpLayerTopRowRecovery.LimitedOk.of_zero (fields.limited_zero hl))
        (by rw [htimeout]; exact fun h0 => nomatch h0))
        (TcpLayerTopRowRecovery.R1Row.tick_rto hinv matched old.1 hbr hrun retry)
  -- 2. `RowReads row1 afterInc`
  have hReads1 : RowReads row1 afterInc := by
    have hag : row1.agreed = row.agreed := keptParts .agreed (by decide)
    have hecn_eq : row1.agreed.ecn = row.agreed.ecn := congrArg (·.ecn) hag
    have hstamps_eq : row1.agreed.stamps = row.agreed.stamps := congrArg (·.stamps) hag
    have hece_eq : row1.ecn.ece_owed = row.ecn.ece_owed := hecn.1
    have hhold_eq : row1.ecn.timer_hold = row.ecn.timer_hold :=
      hecn.2.1.trans (old.2.1.syn_sent hss).hold_clear.symm
    have hece_clear1 : row1.ecn.ece_owed = false := hece_eq.trans (old.2.1.syn_sent hss).ece_clear
    have hprev_loss : row1.send_cold.prev_loss_end = row.send_cold.prev_loss_end :=
      (hloss.2.2 (old.2.1.syn_sent hss).not_fast).2
    have hts : row1.send_cold.ts_bytes = row.send_cold.ts_bytes ∧
        row1.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at :=
      keptParts .sendColdTs (by decide)
    have hsynFresh : (row.state = .SynSent → SynSentFresh row inc) →
        row1.state = .SynSent → SynSentFresh row1 afterInc :=
      fun oldSyn => TcpLayerTopRowReads.synSent_of_same oldSyn
        (fun credit => fields.limited_zero (fun nonzero => (nonzero credit).elim))
        (fun _ _ _ => by
          have h0 := hcong.2.2.2.1
          simp only [hunaEqIss, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte] at h0
          exact h0)
        hstate hack_eq
        (keptParts .recvUnack (by decide))
        (keptParts .recvColdUrgent (by decide)).1
        (keptParts .recvNext (by decide))
        (keptParts .recvEdge (by decide))
        (keptParts .recvColdFin (by decide))
        (fun ho => by rw [hagreed, hproto_eq]; exact ho)
        hts.1 hts.2 hnow_le hprev_loss hece_eq hhold_eq
        (fun hb => by rw [hproto_eq]; exact hb)
        hstamps_eq hprobe_since
        (fun hos => TcpLayerTopRowReads.ourSynIss_of_same hos hiss hsmax (by rw [hproto_eq]))
        hecn_eq (keptParts .opened (by decide))
        (fun _ => by
          -- the RTO sets `recover` to SND.MAX - 1, and SYN-SENT has SND.MAX = ISS + 1
          have h0 := hcong.2.2.1
          have hmax1 := ((hinv.pre_sync_clean).2.2 hss).2.2.1
          have hiv := congrArg UScalar.val hunaEqIss
          rw [hiss]
          apply UScalar.eq_of_val_eq
          omega)
        (TcpLayerTopRowReads.handoffSent_of_same hiss hsmax fields.handoff_eq)
        (fun _ => TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast hcong)
        (fun _ _ heq => by
          rw [hsmax, hiss, ← hunaEqIss] at heq
          exact (Nat.lt_irrefl _ (heq ▸ houtstanding)).elim)
    -- The row stays in SYN-SENT: only the clauses SYN-SENT leaves to prove.
    refine TcpLayerTopRowReads.RowReads.of_states [.SynSent]
      (TcpLayerTopRowReads.state_mem_single hstSs) ?_
    states_rest
    case first_syn_ack =>
      -- the RTO keeps `first_syn_ack`, and a SYN-SENT row does not owe the first <SYN,ACK>
      intro _
      refine ⟨fun sus => absurd sus (by rw [hstSs]; rintro (e | e | e) <;> cases e),
        fun ho => ?_⟩
      exact absurd hss ((old.2.1.first_syn_ack hft).2 (hfsa.symm.trans ho)).1
    case fin_past_iss =>
      exact TcpLayerTopRowReads.finPastIss_of_same old.2.1.fin_past_iss (fun f => hstate ▸ f)
        (keptParts .sendFin (by decide)) hiss hsmax
    case iss_guard =>
      -- the RTO clears the hold and puts the reduction marker at SND.MAX
      exact TcpLayerTopRowReads.issGuard_of_max hecn.2.1
        (Nat.le_of_eq (by rw [hecn.2.2.2, hsmax])) (by rw [huna, hsmax]; exact houtstanding)
    case fast_recover_lt_ru =>
      exact TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast
        (TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast hcong)
    case syn_timers_quiet =>
      -- the SYN expiry stops or keeps the delayed ACK, keeps the probes, and arms persist only
      -- once the SYN is acknowledged
      intro _
      obtain ⟨_, p0, q0⟩ := old.2.1.syn_timers_quiet (Or.inl hss)
      refine ⟨hack_far1, ?_, (keptParts .probesUnanswered (by decide)).trans q0⟩
      rcases fields.persist_eq with far | ⟨_, ne⟩ | same
      · exact far
      · exact absurd ((hinv.syn_una_iss_sync hft).1 (Or.inl hss)) ne
      · exact same.trans p0
    case fast_una_le =>
      exact TcpLayerTopRowReads.fastUnaLe_of_not_fast
        (TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast hcong)
    case timer_resend_cursor =>
      exact fun _ t => TcpLayerTopTimersTickRtoOk.timer_resend_cursor_backoff hinv hbr hrun t
    case syn_sent_timeout =>
      -- the SYN RTO sets cwnd := SMSS (no zero-window probe at SND.UNA = ISS)
      exact TcpLayerTopRowReads.synSentTimeoutCwnd_of_le
        (TcpLayerTopTimersTickRtoShape.CongestionBackoff.cwnd_le_mss hcong hunaEqIss)
    case mss_pos =>
      -- the RTO keeps SMSS (`CongestionBackoff`)
      exact fun _ => by rw [hcong.1]; exact old.2.1.mss_pos hft
    case cwnd_le_largest =>
      have hfr0 := hinv.slot_wf.connected
      obtain ⟨_, _, _, _, _, fl0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cw0, _⟩ :=
        hfr0 hft
      exact fun _ => TcpLayerTopTimersTickRtoShape.CongestionBackoff.le_largest hcong
        (old.2.1.cwnd_le_largest hft).1 (old.2.1.cwnd_le_largest hft).2 cw0.1 (span_of_room fl0)
    case cwnd_floor =>
      -- the RTO keeps ssthresh and cwnd at least SMSS (`backoff_floor`), SND.UNA and the probe
      intro _
      obtain ⟨ss0, cw0, ord0⟩ := old.2.1.cwnd_floor hft
      obtain ⟨s1, c1⟩ := TcpLayerTopCongFloor.backoff_floor hcong ss0 cw0
        (TcpLayerTopCongFloor.fast_una_lt_max old.1 old.2.1 hft
          (by rw [← hunaEqIss]; exact houtstanding))
      exact ⟨s1, fun _ => c1, by rw [hprobe_at, huna, hiss]; exact ord0⟩
    case ka_off_probes =>
      exact TcpLayerTopRowReads.kaOffProbes_of_same old.2.1.ka_off_probes hstate
        (keptParts .keepAliveMs (by decide)) (keptParts .probesUnanswered (by decide))
    case ecn_off_quiet =>
      exact TcpLayerTopRowReads.ecnOffQuiet_of_clear hece_clear1
    case challenge_sync =>
        rw [hagreed, hentries]
        exact TcpLayerTopRowReads.challengeSync_of_append old.2.1.challenge_sync hstate
          hnow_le fields.challenge_eq
    case syn_sent =>
      exact hsynFresh old.2.1.syn_sent
    case probe_sync =>
      exact TcpLayerTopRowReads.probeSync_of_same old.2.1.probe_sync hstate
        hprobe_seen (keptParts .probeAnswered (by decide))
        (by unfold TcpLayerTopRowReads.effProbeAny; rw [hagreed, hproto_eq])
    case fin_ack_owed =>
      exact TcpLayerTopRowReads.finAckOwed_of_far hack_far1
    case syn_unseen =>
      exact TcpLayerTopRowReads.synUnseen_of_same old.2.1.syn_unseen hstate hiss huna
        hprobe_seen
    case synack_head =>
      exact TcpLayerTopRowReads.synackHead_of_log old.2.1.synack_head hstate hagreed
        hproto_eq
    case seat_reads =>
      exact TcpLayerTopRowReads.seatReads_of_sent (fun heq => by
        rw [hsmax, hiss, ← hunaEqIss] at heq
        exact (Nat.lt_irrefl _ (heq ▸ houtstanding)).elim)
    case rto_armed =>
      exact TcpLayerTopRowReads.rtoArmed_of_deadline_val (by rw [fields.clock_eq]; exact hdeadline)
  -- 3. `RowPathCong row1 afterInc`
  have hPath1 : RowPathCong row1 afterInc :=
    old.2.2.1.of_same (RowPathCong.same_state hstate)
      (congrArg (·.network) (keptParts .ends (by decide)))
      hpath_mss hcong.1 (congrArg (·.stamps) (keptParts .agreed (by decide)))
      (fun _ => by rw [hproto_eq])
  -- 4. `RowSackCong (runsLaw laws) row1 afterInc`
  have hSack1 : RowSackCong (runsLaw laws) row1 afterInc :=
    RowSackCong.of_empty (by rw [fields.sacked_eq]; rfl)
      (fun _ => by
        rw [hagreed, hentries]
        exact TcpLayerTopTimersTickRtoRmiLog.sackedBlocks_rtoBackoff _ _ _ _ _ _ _)
      (by
        rcases fields.resend_none with hno | ⟨-, hnone⟩
        · exact TcpLayerTopRowSack.FirstOwed.of_not_first (by rw [hno]; intro h; cases h)
        · refine TcpLayerTopRowSack.FirstOwed.of_go_back (by rw [hnone]; intro h; cases h) (Nat.le_of_eq ?_)
          rw [hnext_rto, huna]
          by_cases hui : row.send.una = row.send.iss <;> simp [hui])
  exact ⟨hRec1, hReads1, hPath1, hSack1⟩

/-! ## Section 4: Four-branch Phase 4 due-tick dispatch carrying `RowsInvPlus` and `TcpTopInvPlus` -/

/-- Dispatch the four reachable branches of `Tcp.tick_row_for_take` on a
clock-stepped host `s0` holding a sent `SYN-SENT` row with a due timer at
`eff = s0.clock`, carrying `RowsInvPlus` (`RecordsInv`) and `TcpTopInvPlus`
across every branch. -/
theorem synSent_due_tick_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (hRel : TcpTopRel mem laws config key s0 l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s0 cs l)
    (hNB : NotBeforeInv mem laws s0 cs l)
    (hDue : DueInv mem laws s0 cs l)
    (hclk : s0.clock = eff)
    (hslot : SlotSome mem s0 slot row)
    (hss : row.state = .SynSent)
    (hsent : row.send.iss.val < row.send.max.val)
    (hwake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (hinputs : TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs slot row eff) :
    ∃ closed after current events cs',
      Tcp.tick_row_for_take mem s0 slot eff = ok (closed, after) ∧
      TickFrame mem s0 after slot ∧
      SlotSome mem after slot current ∧
      TcpTopInvPlus mem laws config key after (l ++ events) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ events)) cs' ∧
      RowsInvPlus mem laws config key after cs' (l ++ events) ∧
      NotBeforeInv mem laws after cs' (l ++ events) ∧
      DueInv mem laws after cs' (l ++ events) ∧
      (tcpHostForm config.receive_bytes key).At eff.val events ∧
      OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val ∧
      SynSentDueTickOutcome row eff closed current := by
  subst hclk
  have hRows := hRowsPlus.1
  have hRec := hRowsPlus.2
  have hdue : TcpLayerTopTimersTickEarly.TickDue row s0.clock := Or.inl ⟨hwake.1, hwake.2⟩
  have hinv := TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hNB hDue hslot
  have hft : HasFourTuple row.state := by rw [hss]; trivial
  have hunaEq : row.send.una = row.send.iss := (hinv.syn_una_iss_sync hft).1 (Or.inl hss)
  have houtstanding : row.send.una.val < row.send.max.val := by rw [hunaEq]; exact hsent
  have hnotTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row s0.clock := by
    intro htw; have := htw.1; rw [hss] at this; cases this
  obtain ⟨row1, back, closed, after, hrun0, hmut, htick, hdirect⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 s0.clock hinv hslot hdue
  have hrun_bumped : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock = ok row1 :=
    (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row s0.clock).trans hrun0
  have hle_now : row.now.val ≤ s0.clock.val := hinv.row_now_le
  have hpre : TcpLayerTopTimersTickReturnRun.RunPre row := runPre_of_slotInv hinv hft
  by_cases hidle : (row.user_timeout_at.val ≤ s0.clock.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row s0.clock
  · -- Branch 1: idle / user-timeout close (`closed = true`).
    obtain ⟨out, events, kept, atNow, _, cs', reads', rows', nb', due', off, onTime'⟩ :=
      TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
        hR hRows hNB hDue hRel rfl hslot (Or.inr ⟨⟨hwake.1, hwake.2⟩, hnotTw, hidle⟩) htick
    obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := id out
    obtain ⟨_, _, _, _, _, _, hrow1Cl, _, _⟩ :=
      TcpLayerTopTimersTickCloseIdle.tick_row_idle_rel_with_timing
        hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hwake.1, hwake.2⟩ hnotTw hidle
    have hnoLis : TcpLayerTopTimersTickTake.backToListen row.state row1.state = false := by
      rw [hrow1Cl, hss]; rfl
    have hcl_true : closed = true := by
      rw [(hdirect hnoLis).1, hrow1Cl]; rfl
    have hstClosed : cur.state = .Closed := closedIff.mp hcl_true
    subst hcl_true
    have hrec' : RecordsInv laws after cs' :=
      recordsInv_out_gone hRec hslot out
        (fun r hr => by rw [slot_row_eq hr currentSlot, hstClosed]; exact id) off
    have hplus' : TcpTopInvPlus mem laws config key after (l ++ events) h :=
      ⟨kept.kept, kept.clock_inv, kept.host_queue,
        ⟨cs', reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.no_rtt_cleared, kept.open_first⟩
    exact ⟨true, after, cur, events, cs', htick, frame, currentSlot, hplus', reads',
      ⟨rows', hrec'⟩, nb', due', atNow, onTime', .closed cur hstClosed⟩
  · have hnoIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row s0.clock :=
      ⟨fun x => hidle (Or.inl x), fun x => hidle (Or.inr x)⟩
    by_cases hret : row.timers.retransmit.val ≤ s0.clock.val ∧
        row.timers.retransmit.val < seq.FAR.val
    · by_cases hr2 : RtoR2Hit row s0.clock
      · -- Branch 2: R2 active abort (`closed = true`).
        have hnsr : ¬ (row.state = .SynReceived ∧
            ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
              row.opened = conn.Opened.Passive)) := by
          rintro ⟨hsr, _⟩; rw [hss] at hsr; cases hsr
        obtain ⟨out, events, kept, atNow, _, cs', reads', rows', nb', due', off, onTime'⟩ :=
          TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing_cs
            hR hRows hNB hDue hRel rfl hslot ⟨hwake.1, hwake.2⟩ hnoIdle hret houtstanding hr2
            (hinputs.2.1 hft houtstanding hr2).2 hnsr htick
        obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := id out
        obtain ⟨_, _, _, _, _, _, hrow1Cl, _, _⟩ :=
          TcpLayerTopTimersTickCloseR2.tick_row_r2_rel_with_timing_cs
            hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hwake.1, hwake.2⟩ hnoIdle
            hret houtstanding hr2 (hinputs.2.1 hft houtstanding hr2).2 hnsr
        have hnoLis : TcpLayerTopTimersTickTake.backToListen row.state row1.state = false := by
          rw [hrow1Cl, hss]; rfl
        have hcl_true : closed = true := by
          rw [(hdirect hnoLis).1, hrow1Cl]; rfl
        have hstCl : cur.state = .Closed := closedIff.mp hcl_true
        subst hcl_true
        have hrec' : RecordsInv laws after cs' :=
          recordsInv_out_gone hRec hslot out
            (fun r hr => by rw [slot_row_eq hr currentSlot, hstCl]; exact id) off
        have hplus' : TcpTopInvPlus mem laws config key after (l ++ events) h :=
          ⟨kept.kept, kept.clock_inv, kept.host_queue,
            ⟨cs', reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.no_rtt_cleared, kept.open_first⟩
        exact ⟨true, after, cur, events, cs', htick, frame, currentSlot, hplus', reads',
          ⟨rows', hrec'⟩, nb', due', atNow, onTime', .closed cur hstCl⟩
      · -- Branch 3: RTO backoff (stays `.SynSent`).
        have hbranch : TickRtoBackoff row s0.clock :=
          ⟨hnotTw, ⟨hwake.1, hwake.2⟩, hnoIdle, hret, houtstanding, hr2⟩
        obtain ⟨inc, hlast, matched, _⟩ :=
          TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
        obtain ⟨init, hcs_last⟩ := List.getLast?_eq_some_iff.mp hlast
        have hrange : TimerResentRange row inc := (hinputs.1 hbranch init inc hcs_last).1
        have hretry : BackoffRetry (tcpLocalConfigOf config.receive_bytes key) inc row s0.clock :=
          (hinputs.1 hbranch init inc hcs_last).2
        let nm := slotRecordId slot row
        let es := rtoEntries inc row row1.congestion s0.clock
        let evs := es.map (closeEv nm inc.pair)
        let tags := es.map (TcpLayerTopTimersTickReads.tickTag inc.pair)
        let afterInc := Inc.appendOwn inc (es.map Ev.entry)
        let records := TcpLayerTopTimersTickReads.csAppend cs nm init inc (es.map Ev.entry)
        let installed : Tcp M Bf Rn Rw Ow :=
          TcpLayerTopTimersTickTake.raiseFlags row1 { s0 with rows := back (some row1) }
        obtain ⟨_, rowI, r2, a', at', pt', wt', ⟨hk, _, _, _, hut_r1, _⟩, _, hack_s, hpers_s, _,
          hrow1_tail, _, hrt_val, hrto_val, _, _, _, _, _, _, _, _, _, _, _, _, fields, _, _,
          keptParts⟩ :=
          tick_rto_shape
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            hinv rfl hbranch hrun0
        have hstate : row1.state = row.state := keptParts .state (by decide)
        have hstSs : row1.state = .SynSent := hstate.trans hss
        have hlive : row.state ≠ .Closed := TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft hft
        have hnamed : nm ∈ names (toHostLog l) := matched.in_names
        have hmember : inc ∈ cs nm := by rw [hcs_last]; simp
        have hvalid : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
          (hR.1 nm hnamed).2.2.2.2.2.2.2.2 inc hmember
        have hsamples : RttSamplesOk inc.agreed (entries inc.log) := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sampleRule, _⟩ := hvalid
          exact sampleRule
        have holdTimes := hRel.clock_inv.host_time_le
        have htimed := TcpLayerTopTimersTickShared.ev_time_le_of_recReads (hR.1 nm hnamed)
          (fun ev found ta eq => holdTimes _ (TcpLayerTopRecoverable.mem_subLog found) ta eq)
          inc hmember
        have hresent := resent_by_timer_of_range matched hft (hpre.iss hft) houtstanding
          hpre.diff hrange
        have holdRec : RowRecords (runsLaw laws) row inc := (hRec slot row hslot).last inc hlast
        obtain ⟨hest_false, _, hproto_eq⟩ :=
          synSent_backoff_proto_eq matched holdRec.2.1 hss hsent row1.congestion s0.clock
        obtain ⟨validAfter, _, matchAfter, containsAfter⟩ :=
          row_matches_backoff hinv matched hbranch hrun0 hsamples hvalid htimed hresent hretry
            (fun he => by rw [hest_false] at he; cases he)
            (fun he => by rw [hest_false] at he; cases he)
        have hhostRead : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
            (toHostLog (l ++ evs)) records :=
          host_reads_backoff hR hnamed hcs_last holdTimes matched.not_ended validAfter
        have hactual : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row s0.clock row1 := by
          simp only [TcpLayerTopTimersTickTake.TickRun, show (row.timers.wake.val ≤ s0.clock.val ∧
            row.timers.wake.val < seq.FAR.val) ∨ (s0.clock = seq.FAR ∧ row.incarnation.tw_at_far = true)
            from Or.inl ⟨hwake.1, hwake.2⟩, ↓reduceIte]
          exact hrun_bumped
        have hliveResult : TcpLayerTopTimersTickTake.stateClosed row.state = false := by
          rw [hss]; rfl
        have hselectedTick : Tcp.tick_row_for_take mem s0 slot s0.clock = ok (false, installed) := by
          rw [TcpLayerTopTimersTickTake.tick_row_for_take_spec mem s0 slot s0.clock row row1 back
            hmut hactual, hstate, TcpLayerTopTimersTickRelOut.backToListen_same]
          simp only [Bool.false_eq_true, ↓reduceIte, hliveResult, installed]
        obtain ⟨hcl_eq, hinsta_eq⟩ := Prod.mk.inj (ok_inj (htick.symm.trans hselectedTick))
        subst hcl_eq; subst hinsta_eq
        obtain ⟨_, hframe, currentSlot, reportFlags, adviceFlags, step⟩ :=
          slot_step_backoff hinv hslot hmut hcs_last hbranch hrun0 hselectedTick
        have update := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
        have goodSlot := slot_inv_backoff hinv hbranch hrun0 reportFlags adviceFlags step matchAfter
        obtain ⟨_, _, _, pending, _⟩ := hRel.host_queue.pending_reports_match
        obtain ⟨pendingAfter, reportsAfter⟩ := backoff_reports fields (pending slot row hslot)
        have facts : ∀ e ∈ es,
            let x := closeEv nm inc.pair e
            let tag := TcpLayerTopTimersTickReads.tickTag inc.pair e
            x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s0.clock.val ∧
            tag.ev.isOpen = false ∧ tag.ev.time = some s0.clock.val ∧
            ∀ owed, owedStep owed x = some owed := by
          intro e found
          change e ∈ rtoEntries inc row row1.congestion s0.clock at found
          rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
        have quiet : ∀ x ∈ evs,
            x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s0.clock.val ∧
            ∀ owed, owedStep owed x = some owed := by
          intro x found
          obtain ⟨entry, member, rfl⟩ := (List.mem_map (f := closeEv nm inc.pair)).1 found
          obtain ⟨a, b, c, d, time, _, _, owed⟩ := facts entry member
          exact ⟨a, b, c, d, time, owed⟩
        have tagQuiet : ∀ x ∈ tags, x.ev.isOpen = false ∧ x.ev.time = some s0.clock.val := by
          intro x found
          obtain ⟨entry, member, rfl⟩ :=
            (List.mem_map (f := TcpLayerTopTimersTickReads.tickTag inc.pair)).1 found
          obtain ⟨_, _, _, _, _, openCall, time, _⟩ := facts entry member
          exact ⟨openCall, time⟩
        have hnewRec : RowRecords (runsLaw laws) row1 afterInc :=
          rowRecords_synSent_rto_backoff hinv matched holdRec hss hsent hbranch hrun0
            hretry containsAfter
        have hrec_nm : records (slotRecordId slot row) = init ++ [afterInc] := step.cs'_nm
        have hlastRec1 : LastRecords (runsLaw laws) row1 (records (slotRecordId slot row1)) := by
          rw [recordId_of_generation fields.generation_eq, hrec_nm]
          exact LastRecords.snoc hnewRec
            (SavedEst.of_not_synReceived (by rw [hstSs]; exact fun h => nomatch h))
        have framed : TcpTopRel mem laws config key installed (l ++ evs) h ∧
            ∃ cs',
              HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
                (toHostLog (l ++ evs)) cs' ∧
              RowsInv mem laws config key installed cs' (l ++ evs) ∧
              NotBeforeInv mem laws installed cs' (l ++ evs) ∧
              DueInv mem laws installed cs' (l ++ evs) ∧
              (∀ n, n ≠ slotRecordId slot row → cs' n = cs n) ∧ cs' = records := by
          refine TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log (xs := tags)
            (recordsFit := fun cs' => cs' = records)
            (hdtw := fun _ _ _ _ => TcpLayerTopInv.DeferredTwLive.of_ne (by rw [hstSs]; intro h0; cases h0))
            hRel hslot update
            TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao
            fields.generation_eq (keptParts .ends (by decide)) (keptParts .bound (by decide))
            fields.reset_eq hlive (Or.inl hstate)
            (fun _ bit => ⟨hlive, fields.deferred_eq ▸ bit⟩)
            (TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm inc.pair es)
            (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close (by
              intro e found _
              rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
                intro equal <;> cases equal)) (TcpLayerTopTimersTickCloseLog.closeEvs_no_rtt_cleared (by
              intro e found _
              rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
                intro equal <;> cases equal))
            (fun x found => (tagQuiet x found).1) (fun x found => (tagQuiet x found).2)
            (fun x found => by obtain ⟨a, b, c, d, _⟩ := quiet x found; exact ⟨a, b, c, d⟩)
            (fun x found => (quiet x found).2.2.2.2.1)
            (fun owed x found => (quiet x found).2.2.2.2.2 owed)
            reportsAfter pendingAfter hR hRows hNB hDue ?_
          intro _
          refine ⟨records, afterInc, hhostRead, step.cs'_other, ?_, ?_, ?_, ?_, goodSlot,
            (fun impossible => (hlive (hstate.symm.trans impossible)).elim),
            (fun _ => matchAfter), rfl⟩
          · intro c found
            have installedLast : records (slotRecordId slot row) = init ++ [afterInc] := step.cs'_nm
            rw [installedLast] at found
            rw [hcs_last, List.dropLast_concat]
            rcases List.mem_append.1 found with present | final
            · exact Or.inl present
            · exact Or.inr (List.mem_singleton.1 final)
          · exact hRows.reopen_no_syn_data nm hnamed inc hmember
          · intro listening
            have ended := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen
              afterInc.toConn listening
            change TcpProtoSpec.ended afterInc.proto = true at ended
            rw [hproto_eq, matched.not_ended] at ended
            cases ended
          · rw [hproto_eq]
            exact hRows.all_syns_ws nm hnamed inc hmember
        obtain ⟨kept, chosen, reads', rows', nb', due', off, rfl⟩ := framed
        have hrec' : RecordsInv laws installed records :=
          recordsInv_of_slotUpdate hRec update hslot off (fun _ => hlastRec1)
        have atNow : (tcpHostForm config.receive_bytes key).At s0.clock.val evs :=
          TcpLayerTopTimersTickShared.at_of_time_list _ (fun x found => (quiet x found).2.2.2.2.1)
        have own : ∀ e ∈ evs, (tcpHostForm config.receive_bytes key).Own e :=
          fun x found => ⟨(quiet x found).1, (quiet x found).2.1⟩
        have logEq : afterInc.proto = cwOpt (!TcpLayerTopTimersTickRtoShape.rtoProbe row && ectEver inc.proto) s0.clock.val inc.proto := by
          change proj (entries (Inc.appendOwn inc ((rtoEntries inc row row1.congestion s0.clock).map Ev.entry)).log) = _
          rw [appendOwn_entries, entries_map_entry, rtoEntries, proj_backoff]
          rfl
        have onTime' : OnTime (tcpHostForm config.receive_bytes key) l evs s0.clock.val s0.clock.val :=
          (onTime_backoff_of_step hRel hR hRows kept reads' rows' step update.clock hlive hstate
            logEq atNow own
            (fun _ found t feedback same => by
              obtain ⟨x, _, rfl⟩ := List.mem_map.1 found
              cases x <;> simp [TcpLayerTopTimersTickCloseLog.closeEv] at same)).2.2
        have hnowEq : row1.now = s0.clock := fields.clock_eq
        have hendsEq : row1.ends = row.ends := keptParts .ends (by decide)
        have hsent1 : row1.send.iss.val < row1.send.max.val := by
          have hissEq : row1.send.iss = row.send.iss := keptParts .sendIss (by decide)
          have hmaxEq : row1.send.max = row.send.max := keptParts .sendMax (by decide)
          rw [hissEq, hmaxEq]; exact hsent
        have hrtoGt : row1.timers.retransmit = seq.FAR ∨ s0.clock.val < row1.timers.retransmit.val := by
          have hrto_lo : 1000 ≤ row.rtt.rto.val := hpre.rto_lo
          have hpos : 0 < row1.rtt.rto.val := by rw [hrto_val]; omega
          by_cases hltF : s0.clock.val + row1.rtt.rto.val < seq.FAR.val
          · right; rw [hrt_val, Nat.min_eq_left (Nat.le_of_lt hltF)]; omega
          · left; apply UScalar.eq_of_val_eq; rw [hrt_val, Nat.min_eq_right (Nat.le_of_not_lt hltF)]
        have hackGt : row1.timers.ack = seq.FAR ∨ s0.clock.val < row1.timers.ack.val := by
          have h1 : row1.timers.ack = at' := by rw [hrow1_tail]
          rw [h1]
          split at hack_s
          · exact Or.inl hack_s.2
          · rename_i hna
            rw [hack_s.2]
            exact far_or_gt_of_not_due hna
        have htwFar : row1.timers.time_wait = seq.FAR :=
          (nb'.time_wait_only slot row1 currentSlot (by rw [hstSs]; exact conn.State.noConfusion)).1
        have hpersGt : row1.timers.persist = seq.FAR ∨ s0.clock.val < row1.timers.persist.val := by
          have h1 : row1.timers.persist = pt' := by rw [hrow1_tail]
          have hr2st : r2.state = .SynSent := by
            have : row1.state = r2.state := by rw [hrow1_tail]
            rw [← this, hstSs]
          rw [h1]
          split at hpers_s
          · exact Or.inl hpers_s
          · rename_i hnp
            rw [hpers_s]
            apply far_or_gt_of_not_due
            intro hdueP
            exact hnp ⟨hdueP, Or.inr (Or.inr (Or.inl hr2st))⟩
        have hut_eq : row1.user_timeout_at = row.user_timeout_at := by
          rw [hut_r1]
          exact idleKept_user_timeout_at houtstanding
            (fun hon => (hinv.idle_deadlines_exact.2.2.2.1 hon).2) hk
        have hidleGt : row1.timers.idle = seq.FAR ∨ s0.clock.val < row1.timers.idle.val :=
          synSent_idle_not_due_after nb' currentSlot hstSs hnoIdle hut_eq
        have hnotWake : ¬ (row1.timers.wake.val ≤ s0.clock.val ∧ row1.timers.wake < seq.FAR) :=
          synSent_stay_not_due_of_timers (nb'.timers_wake_eq slot row1 currentSlot)
            hrtoGt hackGt htwFar hpersGt hidleGt
        have hnotFar : ¬ (s0.clock = seq.FAR ∧ row1.incarnation.tw_at_far = true) := by
          intro hf
          have htf : row1.incarnation.tw_at_far = false :=
            (nb'.time_wait_only slot row1 currentSlot (by rw [hstSs]; exact conn.State.noConfusion)).2
          rw [htf] at hf; cases hf.2
        have hplus' : TcpTopInvPlus mem laws config key installed (l ++ evs) h :=
          ⟨kept.kept, kept.clock_inv, kept.host_queue,
            ⟨records, reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.no_rtt_cleared, kept.open_first⟩
        exact ⟨false, installed, row1, evs, records, hselectedTick, hframe, currentSlot,
          hplus', reads', ⟨rows', hrec'⟩, nb', due', atNow, onTime',
          .synSent row1 hstSs hnowEq hsent1 hendsEq hnotWake hnotFar⟩
    · -- Branch 4: Calm tick (stays `.SynSent`, logs `[]`).
      have hcalm : TcpLayerTopTimersTickCalm.TickCalm
          { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock := by
        change TcpLayerTopTimersTickCalm.TickCalm row s0.clock
        exact ⟨hnotTw, fun _ => ⟨hnoIdle.1, hnoIdle.2, hret⟩⟩
      obtain ⟨out, kept, rows', nb', due'⟩ :=
        TcpLayerTopTimersTickRelCalm.tick_row_out_calm_with_records
          hRel hR hRows hNB hDue rfl hslot hdue hcalm htick
      obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := id out
      have hle_b : row.now.val ≤ (if s0.clock > row.now then s0.clock else row.now).val := by
        split
        · rename_i hg; have : row.now.val < s0.clock.val := hg; omega
        · exact le_refl _
      have hclkB : (if s0.clock > row.now then s0.clock else row.now).val ≤ s0.clock.val := by
        split
        · exact le_refl _
        · exact hle_now
      obtain ⟨_, hstEq, hgenEq, hendsEq, _, _, _, _, _, _⟩ :=
        TcpLayerTopTimersTickCalm.slotInv_tick_calm _ _ _ _
          (TcpLayerTopTimersTickNow.slotInv_now_bump hinv hle_b hclkB) hft rfl hcalm hrun_bumped
      have hcurEq : cur = row1 := by
        have hnoLis : TcpLayerTopTimersTickTake.backToListen row.state row1.state = false := by
          rw [hstEq]; unfold TcpLayerTopTimersTickTake.backToListen; cases row.state <;> rfl
        have hafterEq := (hdirect hnoLis).2
        obtain ⟨_, hrowsB⟩ := laws.rows.2.1 s0.rows slot row back hmut row1
        obtain ⟨_, _, _, hreadC⟩ := currentSlot
        rw [hafterEq] at hreadC
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) slot = ok (some cur) at hreadC
        rw [hrowsB slot, ite_eq_left rfl] at hreadC
        exact (Option.some.inj (ok_inj hreadC)).symm
      subst cur
      have hstSs : row1.state = .SynSent := hstEq.trans hss
      have hclosedF : closed = false := by
        cases closed with
        | false => rfl
        | true => have := closedIff.mp rfl; rw [hstSs] at this; cases this
      subst hclosedF
      have hnowB : (if row.now.val < s0.clock.val then s0.clock else row.now) = s0.clock := by
        split
        · rfl
        · rename_i hn; exact UScalar.eq_of_val_eq (by omega)
      have hspec := TcpLayerTopTimersTickRto.output_tick_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s0.clock hpre.iss hpre.una hpre.diff hpre.mss hpre.cfg hpre.valid hpre.bounded
        hpre.rto_lo hpre.rto_hi hpre.idle_exact
      dsimp only at hspec; rw [hnowB] at hspec
      obtain ⟨row', htick', _, _, hwakeS⟩ := hspec
      have hr1eq : row1 = row' := ok_inj (hrun0.symm.trans htick')
      subst hr1eq
      obtain ⟨clI, rowI, hidl, _, hcf⟩ := hwakeS ⟨⟨hwake.1, hwake.2⟩, hnotTw⟩
      obtain ⟨rI', hI'⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept_of
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        s0.clock hpre.iss hpre.idle_exact hnoIdle
      have hpairI : (clI, rowI) = (false, rI') := ok_inj (hidl.symm.trans hI')
      have hclI : clI = false := (Prod.mk.inj hpairI).1
      have hrI : rowI = rI' := (Prod.mk.inj hpairI).2
      subst hclI; subst hrI
      obtain ⟨hk, _⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI s0.clock hpre.iss hpre.idle_exact hI'
      obtain ⟨f1, _, _, _, _, _, _, _, _, f10, _, _, _, _, f15, _, _, _, _, _, _⟩ :=
        TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
      obtain ⟨row2, hstep, a', at', pt', wt', hack_s, hpers_s, _, hrow1_tail⟩ := hcf rfl
      have hnoRtoI : ¬ (rowI.timers.retransmit.val ≤ s0.clock.val ∧
          rowI.timers.retransmit.val < seq.FAR.val) := by rw [f15]; exact hret
      have hrow2Eq : row2 = rowI := by
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnoRtoI)] at hstep; exact hstep
      subst row2
      have hrec' : RecordsInv laws after cs :=
        recordsInv_of_tickFrame hRec frame hslot currentSlot (fun _ _ => rfl)
          (fun old => by
            rw [recordId_of_generation hgenEq]
            exact lastRecords_synSent_calm_tick old hss hstSs hle_now hk hack_s hrow1_tail
              (by split at hpers_s <;> simp [hpers_s]))
      have hnowEq : row1.now = s0.clock := by
        rw [hrow1_tail]; change rowI.now = s0.clock; exact idleKept_now hk
      have hsent1 : row1.send.iss.val < row1.send.max.val := by
        have hsendEq : row1.send = row.send := by rw [hrow1_tail]; exact f10
        rw [hsendEq]; exact hsent
      have hrtoGt : row1.timers.retransmit = seq.FAR ∨ s0.clock.val < row1.timers.retransmit.val := by
        have hrtEq : row1.timers.retransmit = row.timers.retransmit := by rw [hrow1_tail]; exact f15
        rw [hrtEq]; exact far_or_gt_of_not_due hret
      have hackGt : row1.timers.ack = seq.FAR ∨ s0.clock.val < row1.timers.ack.val := by
        have h1 : row1.timers.ack = at' := by rw [hrow1_tail]
        rw [h1]
        split at hack_s
        · exact Or.inl hack_s.2
        · rename_i hna; rw [hack_s.2]; exact far_or_gt_of_not_due hna
      have htwFar : row1.timers.time_wait = seq.FAR :=
        (nb'.time_wait_only slot row1 currentSlot (by rw [hstSs]; exact conn.State.noConfusion)).1
      have hpersGt : row1.timers.persist = seq.FAR ∨ s0.clock.val < row1.timers.persist.val := by
        have h1 : row1.timers.persist = pt' := by rw [hrow1_tail]
        have hrIst : rowI.state = .SynSent := f1.trans hss
        rw [h1]
        split at hpers_s
        · exact Or.inl hpers_s
        · rename_i hnp; rw [hpers_s]
          exact far_or_gt_of_not_due (fun hdp => hnp ⟨hdp, Or.inr (Or.inr (Or.inl hrIst))⟩)
      have hut_eq : row1.user_timeout_at = row.user_timeout_at := by
        rw [hrow1_tail]; change rowI.user_timeout_at = row.user_timeout_at
        exact idleKept_user_timeout_at houtstanding
          (fun hon => (hinv.idle_deadlines_exact.2.2.2.1 hon).2) hk
      have hidleGt : row1.timers.idle = seq.FAR ∨ s0.clock.val < row1.timers.idle.val :=
        synSent_idle_not_due_after nb' currentSlot hstSs hnoIdle hut_eq
      have hnotWake : ¬ (row1.timers.wake.val ≤ s0.clock.val ∧ row1.timers.wake < seq.FAR) :=
        synSent_stay_not_due_of_timers (nb'.timers_wake_eq slot row1 currentSlot)
          hrtoGt hackGt htwFar hpersGt hidleGt
      have hnotFar : ¬ (s0.clock = seq.FAR ∧ row1.incarnation.tw_at_far = true) := by
        intro hf
        have htf : row1.incarnation.tw_at_far = false :=
          (nb'.time_wait_only slot row1 currentSlot (by rw [hstSs]; exact conn.State.noConfusion)).2
        rw [htf] at hf; cases hf.2
      have hplus' : TcpTopInvPlus mem laws config key after (l ++ []) h := by
        simpa only [List.append_nil] using
          (⟨kept.kept, kept.clock_inv, kept.host_queue,
            ⟨cs, hR, ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.no_rtt_cleared, kept.open_first⟩ :
            TcpTopInvPlus mem laws config key after l h)
      exact ⟨false, after, row1, [], cs, htick, frame, currentSlot, hplus',
        by simpa only [List.append_nil] using hR,
        ⟨by simpa only [List.append_nil] using rows', hrec'⟩,
        by simpa only [List.append_nil] using nb',
        by simpa only [List.append_nil] using due',
        fun _ h0 => absurd h0 List.not_mem_nil,
        fun hr => by simpa only [List.append_nil] using hr,
        .synSent row1 hstSs hnowEq hsent1 hendsEq hnotWake hnotFar⟩

/-! ## Section 5: `SynSentDuePlusInputs`, `arrive_synSent_due_sent_plus`, `synSent_due_arrive_plus`, and `synSentRemainder_of_plus` -/

private theorem quiet_synSent_partition {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn}
    {time : Nat} {flags : U8} {wireAck : U32}
    (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ time ∧ row.timers.wake < seq.FAR))
    (unaBound : row.send.una.val < 2 ^ 62)
    (capacity : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length) :
    QuietSynSentNonProcess laws s time row flags wireAck ∨
      QuietSynSentFullReset laws s time row flags wireAck ∨
      SynSentProcessGuard row flags wireAck := by
  have withoutReset (noRst : ((flags &&& arrive.RST) != 0#u8) = false)
      (acceptable : ((flags &&& arrive.ACK) != 0#u8) = true →
        ∀ ack, seq.lift_seq row.send.una wireAck = ok ack →
          ((ack <= row.send.iss) || (ack > row.send.max)) = false) :
      QuietSynSentNonProcess laws s time row flags wireAck ∨
        QuietSynSentFullReset laws s time row flags wireAck ∨
        SynSentProcessGuard row flags wireAck := by
    by_cases syn : ((flags &&& arrive.SYN) != 0#u8) = true
    · exact Or.inr (Or.inr ⟨syn, noRst, acceptable⟩)
    · refine Or.inl ⟨sent, quiet, .dropSilent, Or.inl (Bool.eq_false_iff.mpr syn), ?_⟩
      intro ackFlag ack lift
      exact (acceptable ackFlag ack lift).trans noRst.symm
  by_cases ackSet : ((flags &&& arrive.ACK) != 0#u8) = true
  · obtain ⟨ack, lifted, _⟩ := ok_of_spec (lift_seq_spec row.send.una wireAck unaBound)
    have check : ∀ picked, seq.lift_seq row.send.una wireAck = ok picked →
        ((picked <= row.send.iss) || (picked > row.send.max)) =
        ((ack <= row.send.iss) || (ack > row.send.max)) := by
      intro picked cameFrom
      obtain rfl := TcpLayerArrive.ok_inj (cameFrom.symm.trans lifted)
      rfl
    by_cases bad : ((ack <= row.send.iss) || (ack > row.send.max)) = true
    · by_cases rstSet : ((flags &&& arrive.RST) != 0#u8) = true
      · exact Or.inl ⟨sent, quiet, .dropSilent, Or.inr rstSet,
          fun _ picked native => (check picked native).trans (bad.trans rstSet.symm)⟩
      · have reply : SynSentReplyResetGuard row flags wireAck :=
          ⟨ackSet, Bool.eq_false_iff.mpr rstSet, fun picked native => (check picked native).trans bad⟩
        by_cases room : s.owed_len.val < ((owedLaw laws).view s.owed).length
        · exact Or.inl ⟨sent, quiet, .replyRst, reply, room⟩
        · have full : s.owed_len.val = ((owedLaw laws).view s.owed).length :=
            Nat.le_antisymm capacity (Nat.le_of_not_gt room)
          exact Or.inr (Or.inl ⟨full, sent, quiet, reply⟩)
    · have acceptable := fun picked native => (check picked native).trans (Bool.eq_false_iff.mpr bad)
      by_cases rstSet : ((flags &&& arrive.RST) != 0#u8) = true
      · exact Or.inl ⟨sent, quiet, .reset, ackSet, rstSet, acceptable⟩
      · exact withoutReset (Bool.eq_false_iff.mpr rstSet) (fun _ => acceptable)
  · by_cases rstSet : ((flags &&& arrive.RST) != 0#u8) = true
    · exact Or.inl ⟨sent, quiet, .dropSilent, Or.inr rstSet,
        fun ackFlag => False.elim (ackSet ackFlag)⟩
    · exact withoutReset (Bool.eq_false_iff.mpr rstSet) (fun ackFlag => False.elim (ackSet ackFlag))

/-- Named post-tick continuations for `arrive_synSent_due_sent_plus` over
`TcpTopInvPlus` — mirroring `TcpLayerTopHandshakeSynSentDue.SynSentDueInputs`
except `tickInputs` receives `RowsInvPlus` and `processOwedPos` /
`processTakenEmptyQueue` receive `H : TcpTopInvPlus mem laws config key after l' h`. -/
structure SynSentDuePlusInputs {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) (now : U64) : Prop where
  /-- Phase 4 `TickRecordInputsCs` for any due sent `SYN-SENT` row of `s` at `effNow s now`. -/
  tickInputs : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn),
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInvPlus mem laws config key s cs l →
    SlotSome mem s slot row → row.state = .SynSent →
    TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs slot row (effNow s now)
  /-- `Layer.prepare` totality for `0 < owed_len` on the ticked host `after`. -/
  prepareAfter : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
    TcpTopInvPlus mem laws config key after l' h →
    0 < after.owed_len.val → OwesPrepare (tcpTakes mem) after (effNow s now)
  /-- Open `SynSentProcessGuard` arm on a ticked quiet `SYN-SENT` row when `0 < after.owed_len.val`,
  receiving the carried `TcpTopInvPlus` invariant on `after`. -/
  processOwedPos : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn),
    0 < after.owed_len.val →
    TcpTopInvPlus mem laws config key after l' h →
    after.clock = effNow s now →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) →
    SlotSome mem after slot current →
    current.state = .SynSent →
    current.now = effNow s now →
    current.send.iss.val < current.send.max.val →
    ¬ (current.timers.wake.val ≤ (effNow s now).val ∧ current.timers.wake < seq.FAR) →
    SynSentProcessGuard current decoded.fields.flags decoded.fields.acknowledgment →
    ArriveObl mem laws config key after l' h (effNow s now) (.Upward (.Transport proto dg))
  /-- Open `SynSentProcessGuard` arm (taken) on a ticked quiet `SYN-SENT` row when
  `after.owed_len.val = 0`, receiving the carried `TcpTopInvPlus` invariant on `after`. -/
  processTakenEmptyQueue : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn),
    after.owed_len.val = 0 →
    TcpTopInvPlus mem laws config key after l' h →
    after.clock = effNow s now →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) →
    SlotSome mem after slot current →
    current.state = .SynSent →
    current.now = effNow s now →
    current.send.iss.val < current.send.max.val →
    ¬ (current.timers.wake.val ≤ (effNow s now).val ∧ current.timers.wake < seq.FAR) →
    SynSentProcessGuard current decoded.fields.flags decoded.fields.acknowledgment →
    TakenArriveObl mem laws config key after l' h (effNow s now) (.Upward (.Transport proto dg))


/-- **Main theorem (sent `<SYN>`, carried `TcpTopInvPlus`):** a decoded unicast
transport segment arriving for a `SYN-SENT` row whose `<SYN>` has already been
sent and whose timer is due at `(tcpHostForm config.receive_bytes key).clock l now`
satisfies `ArriveObl`, threading `TcpTopInvPlus` across the due tick into
`inputs.processOwedPos` and `inputs.processTakenEmptyQueue`. -/
theorem arrive_synSent_due_sent_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (inputs : SynSentDuePlusInputs mem laws config key s l h now) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      (row.send.iss.val < row.send.max.val ∧
        row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
        row.timers.wake < seq.FAR) →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hss ⟨hsent, hwake_le, hwake_lt⟩
  have rel : TcpTopRel mem laws config key s l h := H.toRel
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead,
    dataRead, synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below,
    _, _⟩ := arrive_transport_setup mem proto dg h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (haddr.symm.trans addrRead))
  obtain rfl := Option.some.inj (ok_inj (hnet.symm.trans netRead))
  obtain rfl := ok_inj (hbytes.symm.trans dataRead)
  obtain rfl := ok_inj (hsy.symm.trans synsRead)
  set wireSeg := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
  have hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept wireSeg) := by
    have h1 := hspec.1; revert h1; cases net <;> exact id
  have hseg_hdr : wireSeg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val } := hspec.2.1
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hsg, _, _, hsg_fl, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  have hign_sg : syn_ignored sg.flags sy net = ok false := by rw [hsg_fl]; exact hign
  obtain ⟨eff, s0, hstep_s, heq0, htk_eq⟩ :=
    TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 now net bytes sy ce decoded
      wireSeg rel
      (fun j rj hfj hsj => by
        rw [hfind] at hfj; obtain rfl := Option.some.inj (ok_inj hfj)
        obtain rfl := slot_row_eq hsj hslot
        rw [hss]; exact conn.State.noConfusion)
      hrec_raw hseg_hdr
  have heff_eq : eff = effNow s now := by
    have hs1 := step_clock_eq mem s now
    rw [hstep_s] at hs1
    exact (Prod.mk.inj (ok_inj hs1)).1
  subst heff_eq
  have heff_val : (effNow s now).val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  have heff_clk : (effNow s now).val = (tcpHostForm config.receive_bytes key).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  have hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce (effNow s now) = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) := by
    intro r final htg
    exact TcpLayerHost.arrive_take_unicast mem s now proto dg src dst net bytes sy ce r final
      haddr hnet (by cases net <;> exact hunicast) hbytes hsy ceRead (htk_eq.trans htg)
  let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  obtain ⟨cs, reads, rowsPlus, nb, due⟩ := H.witness
  have rows := rowsPlus.1
  have records := rowsPlus.2
  obtain ⟨_, sameRowsS, sameClockS, clockTimeS, steppedRel, steppedReads, steppedRows,
    steppedNB, steppedDue, atClock, onTimeClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows nb due
  have steppedRec : RecordsInv laws (stepped s now) cs :=
    recordsInv_of_rows_eq records sameRowsS
  have hsteppedEq : stepped s now = { s with clock := effNow s now } := by
    unfold stepped effNow; split <;> rfl
  have heq0_stepped : TcpRowsEquiv mem s0 (stepped s now) := by
    rw [hsteppedEq]; exact heq0
  have s0Rel := tcpTopRel_of_rowsEquiv heq0_stepped steppedRel
  have s0RowsPlus : RowsInvPlus mem laws config key s0 cs (l ++ clockEvents) :=
    rowsInvPlus_of_rowsEquiv heq0_stepped ⟨steppedRows, steppedRec⟩
  have s0Rows := s0RowsPlus.1
  have s0NB := notBeforeInv_of_rowsEquiv heq0_stepped steppedNB
  have s0Due := dueInv_of_rowsEquiv heq0_stepped steppedDue
  have hs0_clk_eq : s0.clock = effNow s now :=
    heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.1.trans (stepped_clock s now)
  have hs0_clk : Tcp.step_clock mem s0 (effNow s now) = ok (effNow s now, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hs0_clk_eq
  have hs0_owed : s0.owed = s.owed := heq0_stepped.1.trans (by rw [hsteppedEq])
  have hs0_owed_len : s0.owed_len = s.owed_len := heq0_stepped.2.2.1.trans (by rw [hsteppedEq])
  have hrowsSame0 : SameRows mem s0.rows s.rows :=
    ⟨heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [sameRowsS]),
      fun j => (heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.2 j).trans (by rw [sameRowsS])⟩
  have hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) :=
    find_for_congr_ok mem hrowsSame0 net _ _ hfind
  have hslot_s0 : SlotSome mem s0 slot row := by
    obtain ⟨n, hn, hlt, hr⟩ := hslot
    exact ⟨n, hrowsSame0.1.trans hn, hlt, (hrowsSame0.2 slot).trans hr⟩
  have htickInputs := inputs.tickInputs cs slot row reads rowsPlus hslot hss
  obtain ⟨closed, after, current, tickEvents, cs', htick, hframe, hslot_after,
    afterPlus, afterReads, afterRowsPlus, afterNB, afterDue, atTick, onTimeTick, outcome⟩ :=
    synSent_due_tick_plus s0Rel steppedReads s0RowsPlus s0NB s0Due hs0_clk_eq hslot_s0 hss hsent
      ⟨by rw [heff_clk]; exact hwake_le, hwake_lt⟩ htickInputs
  let events : List (CallsEv Msg) := clockEvents ++ tickEvents
  have hafter_clk : after.clock = effNow s now := hframe.clock.trans hs0_clk_eq
  have hPlus_after : TcpTopInvPlus mem laws config key after (l ++ events) h := by
    simpa only [events, List.append_assoc] using afterPlus
  have hRel_after : TcpTopRel mem laws config key after (l ++ events) h := hPlus_after.toRel
  have hAt : (tcpHostForm config.receive_bytes key).At (effNow s now).val events := by
    rw [← clockTimeS] at atClock
    intro e he t ht
    rcases List.mem_append.mp he with h1 | h2
    · exact atClock e h1 t ht
    · exact atTick e h2 t ht
  have hOT : OnTime (tcpHostForm config.receive_bytes key) l events
      (effNow s now).val (effNow s now).val := by
    rw [← clockTimeS] at onTimeClock
    intro hrec
    simpa only [events, List.append_assoc] using onTimeTick (onTimeClock hrec)
  have hRows_after : RowsInv mem laws config key after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterRowsPlus.1
  have hfour_s : HasFourTuple row.state := by rw [hss]; trivial
  have hofferRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  cases outcome with
  | closed _ hcl =>
    exact finish_synSent_due_closed_case rel prepare hofferRead haddr hnet hbytes hdec hsg
      hsy ceRead hign hign_sg hunicast hfind hslot hss hsent
      (by rw [heff_val]; exact Nat.le_max_left _ _)
      hs0_clk_eq hs0_owed hs0_owed_len s0Rows
      hfind_s0 hslot_s0 htick hframe hslot_after hcl hafter_clk heff_clk hRel_after hAt hOT hpublic
  | synSent _ hss1 hnowEq hsent1 hends hnotWake hnotFar =>
    have hfour_ss1 : HasFourTuple current.state := by rw [hss1]; trivial
    have hfind_after := find_for_after_same_ends hRows_after hslot_s0 hfour_s hslot_after hfour_ss1
      hends hfind_s0
    have hnotEst : current.state ≠ .Established := by rw [hss1]; exact conn.State.noConfusion
    have hneCl : current.state ≠ .Closed := by rw [hss1]; exact conn.State.noConfusion
    have hnotWakeVal : ¬ (current.timers.wake.val ≤ (effNow s now).val ∧
        current.timers.wake.val < seq.FAR.val) := fun hw => hnotWake ⟨hw.1, hw.2⟩
    have hclkAfter : (tcpHostForm config.receive_bytes key).clock (l ++ events) (effNow s now) =
        (effNow s now).val := by
      unfold Rfc.clock
      rw [← hRel_after.clock_inv.clock_eq, hafter_clk]; clock_max
    have hwf' := (hRows_after.slot_wf slot current hslot_after).connected hfour_ss1
    have huna' : current.send.una.val < 2 ^ 62 := by
      have hlim : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
      have hmax_lt := hwf'.max_lt_limit
      have : current.send.una.val ≤ current.send.max.val := Nat.le_trans hwf'.una_le_next hwf'.next_le_max
      omega
    rcases quiet_synSent_partition hsent1 hnotWake huna' hRel_after.clock_inv.owed_len_le
        (flags := decoded.fields.flags) (wireAck := decoded.fields.acknowledgment) with
        quiet | full | process
    · -- Branch 1: `QuietSynSentNonProcess` -> `arrive_synSent_quiet_taken` + `arriveObl_of_open_tick_taken`.
      let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
      have htarg_after : TargetsRow mem after (.Upward (.Transport proto dg)) slot current hasFin :=
        ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec,
          hsy, hign, hfind_after, hslot_after, rfl⟩
      obtain ⟨action, outcomeQuiet⟩ := quiet.2.2
      have htaken : TakenArriveObl mem laws config key after (l ++ events) h (effNow s now)
          (.Upward (.Transport proto dg)) := by
        have hstampsOff : current.agreed.stamps = .Off := by
          obtain ⟨cs_a, _, hRowsPlus_a, _, _⟩ := hPlus_after.witness
          obtain ⟨inc_a, hlast_a, _, _⟩ :=
            TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRowsPlus_a.rows hslot_after hfour_ss1
          exact ((hRowsPlus_a.reads hslot_after hlast_a).syn_sent hss1).stamps_off
        refine arrive_synSent_quiet_taken_of_stampsOff (outcome := action) hRel_after htarg_after hss1 hsent1
          (by rw [hclkAfter]; exact hnotWake) ?_ hstampsOff
        intro proto' dg' src' dst' net' bytes' decoded' transport addresses' network' datagram' decode'
        have sameDatagram : dg' = dg := by cases transport; rfl
        subst dg'
        rw [haddr] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
        rw [hnet] at network'; obtain rfl := Option.some.inj (ok_inj network')
        rw [hbytes] at datagram'; obtain rfl := ok_inj datagram'
        rw [hdec] at decode'
        have sameDecode : decoded = decoded' := by
          have equal := ok_inj decode'; cases equal; rfl
        subst decoded'
        exact outcomeQuiet
      exact arriveObl_of_open_tick_taken hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec
        hsg hsy ceRead hign_sg hrec_raw hseg_hdr hfind_s0 htick hfind_after hslot_after hnotEst hneCl
        hnotWakeVal hnotFar hnowEq hRel_after hAt hOT hpublic htaken
    · -- Branch 2: `QuietSynSentFullReset` -> `arrive_synSent_full_reset` + `arriveObl_of_open_tick_owed_pos`.
      have hpos_s : 0 < s.owed_len.val := by
        have hlenEq : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
        have howedEq : (owedLaw laws).view after.owed = (owedLaw laws).view s.owed :=
          congrArg (owedLaw laws).view (hframe.owed.trans hs0_owed)
        have hfullVal : after.owed_len.val = ((owedLaw laws).view after.owed).length := full.1
        rw [hlenEq, howedEq] at hfullVal
        rw [hfullVal]; exact rel.clock_inv.owed_cap_pos
      have hnoRst : ((sg.flags &&& arrive.RST) != 0#u8) = false := by
        rw [hsg_fl]; exact full.2.2.2.2.1
      have hfull_after : QuietSynSentFullReset laws after
          ((tcpHostForm config.receive_bytes key).clock (l ++ events) (effNow s now))
          current decoded.fields.flags decoded.fields.acknowledgment := by
        rw [hclkAfter]; exact full
      have hobl := TcpLayerTopHandshakeSynSentFolded.arrive_synSent_full_reset (proto := proto)
        hRel_after (inputs.prepareAfter hPlus_after) haddr hnet hbytes hdec hunicast hsy hign
        hfind_after hslot_after hss1 hfull_after
      exact arriveObl_of_open_tick_owed_pos rel hfind hslot hss hsent hpos_s prepare hs0_clk
        hafter_clk heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
        hfind_s0 htick hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq hRel_after
        hAt hOT hpublic hnoRst hobl
    · -- Branch 3: `SynSentProcessGuard`.
      have hnoRst : ((sg.flags &&& arrive.RST) != 0#u8) = false := by
        rw [hsg_fl]; exact process.2.1
      have hlenEq : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
      by_cases hpos_s : 0 < s.owed_len.val
      · have hpos_after : 0 < after.owed_len.val := by rw [hlenEq]; exact hpos_s
        have hobl := inputs.processOwedPos proto dg src dst net bytes decoded sy slot current
          hpos_after hPlus_after hafter_clk haddr hnet hbytes hdec hunicast hsy hign
          hfind_after hslot_after hss1 hnowEq hsent1 hnotWake process
        exact arriveObl_of_open_tick_owed_pos rel hfind hslot hss hsent hpos_s prepare hs0_clk
          hafter_clk heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
          hfind_s0 htick hfind_after hslot_after hnotEst hneCl hnotWakeVal hnotFar hnowEq hRel_after
          hAt hOT hpublic hnoRst hobl
      · have hzero_after : after.owed_len.val = 0 := by rw [hlenEq]; omega
        have htaken := inputs.processTakenEmptyQueue proto dg src dst net bytes decoded sy slot current
          hzero_after hPlus_after hafter_clk haddr hnet hbytes hdec hunicast hsy hign
          hfind_after hslot_after hss1 hnowEq hsent1 hnotWake process
        exact arriveObl_of_open_tick_taken hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec
          hsg hsy ceRead hign_sg hrec_raw hseg_hdr hfind_s0 htick hfind_after hslot_after hnotEst hneCl
          hnotWakeVal hnotFar hnowEq hRel_after hAt hOT hpublic htaken

/-- **Full due `SYN-SENT` arrival dispatcher over `TcpTopInvPlus`:** dispatches
unsent rows (`send.max ≤ send.iss`) to `unsent` and sent due rows to
`arrive_synSent_due_sent_plus`. -/
theorem synSent_due_arrive_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (unsent : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      row.send.max.val ≤ row.send.iss.val →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)))
    (inputs : SynSentDuePlusInputs mem laws config key s l h now) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
        row.timers.wake < seq.FAR) →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hss hwake
  by_cases hsent : row.send.iss.val < row.send.max.val
  · exact arrive_synSent_due_sent_plus H prepare inputs proto dg src dst net bytes decoded sy
      slot row haddr hnet hbytes hdec hunicast hsy hign hfind hslot hss ⟨hsent, hwake⟩
  · exact unsent proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
      hsy hign hfind hslot hss (Nat.le_of_not_gt hsent)

/-- **Discharge `TcpLayerTopHandshakeSynSentProcess.SynSentRemainder` from
`TcpTopInvPlus` and `SynSentDuePlusInputs`:** splits any non-quiet-partition
`SYN-SENT` arrival into the unsent `<SYN>` arm (`send.max ≤ send.iss`), the
due-timer arm (`arrive_synSent_due_sent_plus`), and the quiet peer-`<SYN>`
process arm (`synProcess`). -/
theorem synSentRemainder_of_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (unsent : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      row.send.max.val ≤ row.send.iss.val →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)))
    (inputs : SynSentDuePlusInputs mem laws config key s l h now)
    (synProcess : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      row.send.iss.val < row.send.max.val →
      ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
        row.timers.wake < seq.FAR) →
      SynSentProcessGuard row decoded.fields.flags decoded.fields.acknowledgment →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg))) :
    SynSentRemainder mem laws config key s l h now := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hss hcase
  rcases hcase with hunsent | hdue | hproc
  · exact unsent proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
      hsy hign hfind hslot hss hunsent
  · by_cases hsent : row.send.iss.val < row.send.max.val
    · exact arrive_synSent_due_sent_plus H prepare inputs proto dg src dst net bytes decoded sy
        slot row haddr hnet hbytes hdec hunicast hsy hign hfind hslot hss ⟨hsent, hdue⟩
    · exact unsent proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
        hsy hign hfind hslot hss (Nat.le_of_not_gt hsent)
  · by_cases hsent : row.send.iss.val < row.send.max.val
    · by_cases hdue : row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
          row.timers.wake < seq.FAR
      · exact arrive_synSent_due_sent_plus H prepare inputs proto dg src dst net bytes decoded sy
          slot row haddr hnet hbytes hdec hunicast hsy hign hfind hslot hss ⟨hsent, hdue⟩
      · exact synProcess proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec
          hunicast hsy hign hfind hslot hss hsent hdue hproc
    · exact unsent proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
        hsy hign hfind hslot hss (Nat.le_of_not_gt hsent)

#print axioms recordsInv_of_rowsEquiv
#print axioms rowsInvPlus_of_rowsEquiv
#print axioms rowRecords_synSent_calm_tick
#print axioms lastRecords_synSent_calm_tick
#print axioms rowRecords_synSent_rto_backoff
#print axioms synSent_due_tick_plus
#print axioms arrive_synSent_due_sent_plus
#print axioms synSent_due_arrive_plus
#print axioms synSentRemainder_of_plus

end TcpLayerTopHandshakeSynSentDuePlus
