import TcpLayer.Lemmas.Timers.Tick.Close.R2.Row
import TcpLayer.Lemmas.Timers.Rto.Rfc
import TcpLayer.Lemmas.Timers.Deferred
import TcpLayer.Lemmas.Timers.Tick.Bridges
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Return.Run
/-! # Phase 4 (`TcpLayerTopTimersTickCloseR2`): the R2 abort of a row tick

`Conn::tick` (`layers/tcp/src/output.rs` `pub fn tick`) at `now`, the wake reached,
TIME-WAIT not due and `idle_due` not closing, runs `retransmit_timeout` when the
retransmission timer is due with data outstanding. When R2 is reached
(`una_since + r2` for data, `una_since + r2_syn` for a SYN; not a zero-window stall whose
probes are answered) and the row is not one of the two SYN-RECEIVED returns (a TIME-WAIT
reopen goes back to TIME-WAIT, a passive open goes back to LISTEN), the connection is
aborted (RFC 9293 §3.8.3 (c), MUST-20): `CloseReport::Aborted`, the buffers cleared and
the TCB deleted (`close_row`). R1 is below R2, so R1 is reached in the same call: the
negative advice is owed, and the R1 report is queued the first time with reports on.

The record logs `closeEntries t true fresh true .timeout .aborted`: `.negativeAdvice t`,
the R1 report when `fresh`, then `timerCloseEntries t .r2Timeout` (`.timerExpired t`,
`.closed t .timeout`, the report `.aborted`).

`tick_row_r2_rel`: the arrival tick of such a row keeps `TcpTopRel` with the log grown by
those events, at the host clock, all the host's own. The row is not in TIME-WAIT
(`RowMatchesInc.tw_una_max` against SND.UNA < SND.MAX), and while our SYN is unacknowledged
no zero-window probe was answered (`RowMatchesInc.syn_probe_unanswered`).

The SYN stall clock and first transmission agree by the actual send-state fold.
A handshake retransmission is outside zero-window probe accounting.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseSlot
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopTimersTickCloseRow
open TcpLayerTopTimersTickCloseR2Row
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit)
open TcpLayerTopTimersTickRto (rtoExpiryCount)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickCloseR2

/-- The R2 abort's entries split into the R1 prefix and `timerCloseEntries t .r2Timeout`. -/
theorem closeEntries_r2 (t : Nat) (fresh : Bool) :
    closeEntries t true fresh true .timeout .aborted =
      ((Entry.negativeAdvice t :: (if fresh then [Entry.report t .excessiveRetransmission] else [])) ++
        timerCloseEntries t .r2Timeout : List (Entry Msg)) := by
  cases fresh <;> rfl

/-- **The endpoint log of the R2 abort.** The record's log grown by the negative advice,
the R1 report when fresh, and the R2 close entries is still a valid endpoint trace with no
pending obligations, retransmitted on every expiry, and with its active open sent. -/
theorem r2_close_entries_rfc {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Msg)) (reopened : Bool) (t : Nat) (fresh : Bool)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ y ∈ tr, y.time ≤ t)
    (hno_abort : tr.any Entry.abortCall = false)
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.closed t .timeout]))
    (hcond : TimerCloseCond cfg a tr t .r2Timeout)
    (wirePosition : ∀ y, earliestRtoPosition a tr = some y →
      earliestOutstanding a (proj tr) = some y)
    (hr1 : fresh = true →
      ∃ y, outstanding (sndState a (proj tr)) y = true ∧
        reached a tr y t (thresholds cfg a tr y).1 = true ∧
        probesAnswered a (proj tr) = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ closeEntries t true fresh true .timeout .aborted) reopened ∧
    NoPendingEndpointObligations cfg a
      (tr ++ closeEntries t true fresh true .timeout .aborted) reopened ∧
    RetransmittedOnExpiry a (tr ++ closeEntries t true fresh true .timeout .aborted) ∧
    ActiveOpenSentOk net a (tr ++ closeEntries t true fresh true .timeout .aborted) := by
  let pre : List (Entry Msg) :=
    Entry.negativeAdvice t :: (if fresh then [Entry.report t .excessiveRetransmission] else [])
  have hsplit : tr ++ closeEntries t true fresh true .timeout .aborted =
      (tr ++ pre) ++ timerCloseEntries t .r2Timeout := by
    rw [closeEntries_r2, List.append_assoc]
  have hpre : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ pre) reopened ∧
      NoPendingEndpointObligations cfg a (tr ++ pre) reopened ∧
      proj (tr ++ pre) = proj tr ∧
      (∀ y ∈ tr ++ pre, y.time ≤ t) ∧
      TimerCloseCond cfg a (tr ++ pre) t .r2Timeout := by
    cases fresh with
    | false =>
      obtain ⟨h1, h2, h3, h4, _, h6⟩ :=
        TcpLayerTopTimersTickCloseR2Rfc.r2_negAdv_rfc cfgOf secret net tolPpm cfg a tr reopened t
          htr hno ht wirePosition
      exact ⟨h1, h2, h3, h4, h6 _ (Or.inl rfl) hcond⟩
    | true =>
      obtain ⟨h1, h2, h3, h4, _, h6⟩ :=
        TcpLayerTopTimersTickBridges.r2_r1_prefix_rfc cfgOf secret net tolPpm cfg a tr reopened t
          htr hno ht (hr1 rfl) wirePosition
      exact ⟨h1, h2, h3, h4, h6 _ (Or.inl rfl) hcond⟩
  obtain ⟨htr1, hno1, hproj1, ht1, hcond1⟩ := hpre
  have hno_abort1 : (tr ++ pre).any Entry.abortCall = false := by
    rw [List.any_append, hno_abort, Bool.false_or]
    cases fresh <;> rfl
  have hvalid1 : ValidTraceUntimed cfgOf secret net tolPpm a
      (proj ((tr ++ pre) ++ timerCloseEntries t .r2Timeout)) := by
    rw [proj_timerCloseEntries, hproj1]; exact hvalid
  obtain ⟨a1, a2, _, _, _, a6, a7⟩ :=
    endpointTraceUntimed_and_noPending_append_timer_close cfgOf secret net tolPpm cfg a
      (tr ++ pre) reopened t .r2Timeout htr1 hno1 ht1 hno_abort1 hvalid1 hcond1
  rw [hsplit]
  exact ⟨a1, a2, a6, a7⟩

/-- The selected record carries the native retry clock and prospective count. -/
def R2RetryMatches {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (l : List (CallsEv Msg)) (at_ : Usize)
    (row : conn.Conn Bf Rn) (now : U64) : Prop :=
  ∀ inc, RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
    let pos := UInt32.ofNat row.send.una.val
    (rtoStallSince inc.agreed (entries inc.log) pos =
        some (if row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64
          then row.retrans.probe_since.val else row.retrans.retry_since.val)) ∧
      (rtoExpiryCount row).val =
        min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val]) pos) U8.max

/-- Selected-record R2 retry clock and prospective count on the slot's active incarnation in `cs`. -/
def R2RetryMatchesCs {Bf Rn : Type}
    (cs : Nat → List (Inc Msg)) (at_ : Usize)
    (row : conn.Conn Bf Rn) (now : U64) : Prop :=
  ∀ inc, (cs (slotRecordId at_ row)).getLast? = some inc →
    let pos := UInt32.ofNat row.send.una.val
    (rtoStallSince inc.agreed (entries inc.log) pos =
        some (if row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64
          then row.retrans.probe_since.val else row.retrans.retry_since.val)) ∧
      (rtoExpiryCount row).val =
        min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val]) pos) U8.max

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The R2 abort of a row tick (scoped to `cs`).** -/
theorem tick_row_r2_rel_with_timing_cs
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l)
    (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hwake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (hnut : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar row now)
    (hret : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (hmax : row.send.una.val < row.send.max.val)
    (hr2 : R2Hit row now)
    (retry : R2RetryMatchesCs cs at_ row now)
    (hnsr : ¬ (row.state = .SynReceived ∧
      ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
        row.opened = conn.Opened.Passive))) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val true
        (match row.retrans.r1_advised, row.settings.reports with
          | false, conn.ReportSwitch.On => true | _, _ => false) true .timeout .aborted).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  dsimp only [R2Hit] at hr2
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  have hutms := hS.slot_wf.user_timeout_ms_ok
  have hidle_iff := hS.slot_wf.idle_off_iff
  have hcl := hS.slot_wf.closed
  have hli := hS.slot_wf.listener
  have hft4 := hS.slot_wf.connected
  have hft : HasFourTuple row.state := by
    have hcl' : row.state ≠ .Closed := fun h0 => by
      have hw := (hcl h0).2.1; rw [hw] at hwake; exact lt_irrefl _ hwake.2
    have hli' : row.state ≠ .Listen := fun h0 => by
      have hw := (hli h0).1; rw [hw] at hwake; exact lt_irrefl _ hwake.2
    cases hst : row.state <;> first | exact absurd hst hcl' | exact absurd hst hli' | trivial
  -- a TIME-WAIT row has SND.UNA = SND.MAX (`RowMatchesInc.tw_una_max`), but data is outstanding
  have hnot_tw : row.state ≠ conn.State.TimeWait := fun htw => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, hrm0, _⟩ := hft4 hft
    rw [hrm0.tw_una_max htw] at hmax
    exact lt_irrefl _ hmax
  have hr2sv := hS.retrans_limits_wf
  -- `Conn::tick`: the wake reached, TIME-WAIT not due, `idle_due` not closing.
  rw [output_tick_bumped] at hrun
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := tick_premises hS hft
  have hspec := TcpLayerTopTimersTickRto.output_tick_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row now p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  dsimp only at hspec
  obtain ⟨row', htick, _, _, hwk⟩ := hspec
  rw [hrun] at htick
  have h1 : row1 = row' := ok_inj htick
  subst h1
  obtain ⟨closed, rowI, hidl, _, hcf⟩ := hwk ⟨hwake, fun h0 => hnot_tw h0.1⟩
  obtain ⟨closed', rowI', hI, hct', hcf'⟩ := TcpLayerTopTimersTickRow.idle_due_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { ({ row with now := if row.now.val < now.val then now else row.now } : conn.Conn Bf Rn) with
      owes := true } now p1 (by simpa [keepAliveDeadline, userTimeoutDeadline] using p10)
  have hpair : (closed, rowI) = (closed', rowI') := ok_inj (hidl.symm.trans hI)
  obtain ⟨hcc, hrr⟩ := Prod.mk.inj hpair
  subst hcc
  subst hrr
  have hcf0 : closed = false := by
    cases hc : closed
    · rfl
    · exfalso
      obtain ⟨hreach, _⟩ := hct' hc
      rcases hreach with ⟨_, hle, hlt, _⟩ | hfar
      · exact hnut.1 ⟨hle, hlt⟩
      · exact hnut.2 hfar
  obtain ⟨_, hshape⟩ := hcf' hcf0
  obtain ⟨k, f, it, wt, ka, ut, hIeq⟩ := idle_kept_shape hshape
  -- the retransmission timer is due with data outstanding: `retransmit_timeout`.
  obtain ⟨row2, hrow2_spec, ack_owed', ack_t', persist_t', wake_t', hack_s, hpers_s, hwakev,
    hrow'⟩ := hcf hcf0
  have hret' : rowI.timers.retransmit.val ≤ now.val ∧ rowI.timers.retransmit.val < seq.FAR.val := by
    rw [hIeq]; exact hret
  have hmax' : rowI.send.una.val < rowI.send.max.val := by rw [hIeq]; exact hmax
  have nonempty : rowI.send.max ≠ rowI.send.una := by
    intro equal
    exact (Nat.ne_of_lt hmax') (congrArg UScalar.val equal).symm
  have nonemptyNative : rowI.incarnation.send.max ≠ rowI.incarnation.send.una := nonempty
  rw [ite_eq_left hret'] at hrow2_spec
  simp only [nonemptyNative, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrow2_spec
  obtain ⟨row2', hok2, hR2, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    rowI now (by rw [hIeq]; exact p2) (by rw [hIeq]; exact p3) (by rw [hIeq]; exact p4)
    (by rw [hIeq]; exact p5) (by rw [hIeq]; exact p6) (by rw [hIeq]; exact p7)
    (by rw [hIeq]; exact p8) (by rw [hIeq]; exact p9)
  have h22 : row2 = row2' := ok_inj (hrow2_spec.symm.trans hok2)
  subst h22
  obtain ⟨_, _, habort⟩ := hR2 (by rw [hIeq]; exact hr2)
  obtain ⟨rs, hrs, hrow2⟩ := habort (by rw [hIeq]; exact hnsr)
  obtain ⟨rs0, hrs0, _, hftw0⟩ := TcpLayerTopTimersTickRow.reopenState_none_total
  have hrs_eq : rs = rs0 := hrs.symm.trans hrs0
  subst hrs_eq
  rw [tick_tail_closed (by rw [hrow2]) hack_s hpers_s hwakev] at hrow'
  -- R1 is below R2, so the R1 write happened in the same call.
  have hite : ∀ {P : Prop} {_ : Decidable P} (a b : conn.Conn Bf Rn), P → (if P then a else b) = a :=
    fun _ _ hp => ite_eq_left hp
  rw [hite _ _ ?hr1] at hrow2
  case hr1 =>
    rw [hIeq]
    dsimp only
    exact ⟨hr2.1, Nat.le_of_lt hr2.2.1, hr2.2.2.2.2⟩
  have hrowF := hrow'.trans hrow2
  let cleared := TcpLayerTopTimersTickRto.clearLimitedTransmit rowI
  have hcm : ColdMaskSound cleared := coldMaskSound_clearLimitedTransmit rowI (by
    rw [hIeq]
    exact hS.cold_mask_sound)
  have hclk : row1.now.val ≤ s.clock.val := by
    rw [hrowF, hIeq]; exact bumped_le hnow (hRel.clock_inv.row_now_le at_ row hslot)
  have hcold : ColdMaskSound row1 := coldMaskSound_r2_cleared hcm
    (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW))
    (by unfold conn.COLD_DEFERRED conn.COLD_IW conn.COLD_TX; decide)
    (by unfold conn.COLD_DEFERRED conn.COLD_IW conn.COLD_RX; decide)
    (by rw [hrowF])
    (fun hc => coldTx_close_row (row := cleared) (row1 := row1) hc (by rw [hrowF])
      (by rw [hrowF]) (by rw [hrowF]) (by rw [hrowF]) (by rw [hrowF])
      (by rw [hrowF]) (by rw [hrowF])
      (by rw [hrowF]; simp [cleared])
      (by rw [hrowF]))
    (fun ha hc => coldRx_close_row (row := cleared) (row1 := row1) hc (by rw [hrowF])
      (by rw [hrowF])
      (by rw [hrowF]; simp [cleared])
      (by rw [hrowF]; exact hftw0)
      (by rw [hrowF]; exact ha.symm) (by rw [hrowF]) (by rw [hrowF])
      (by rw [hrowF]) (by rw [hrowF]))
  obtain ⟨hrel, hat, hown, post⟩ := tick_close_rel_of_cs (row := row) (row1 := row1)
    (adv := true)
    (fresh := match row.retrans.r1_advised, row.settings.reports with
      | false, conn.ReportSwitch.On => true
      | _, _ => false)
    (expired := true) (cause := .timeout) (r := .aborted) (crRow := .Aborted)
    hRel hR hRows oldNotBefore oldDue hnow hslot hmut hft (by rw [hrowF, hIeq]) (by rw [hrowF, hIeq]) (by rw [hrowF, hIeq])
    (by rw [hrowF, hIeq]) (by rw [hrowF]) (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by rw [hrowF])
    (by rw [hrowF])
    (by
      rw [hrowF, hIeq]; dsimp only
      cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl)
    (by
      rw [hrowF, hIeq]; dsimp only
      cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl)
    (by
      rw [hrowF, hIeq]; dsimp only
      cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl)
    (by
      rw [hrowF, hIeq]; dsimp only
      cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl)
    (by
      rw [hrowF, hIeq]; dsimp only
      cases row.retrans.r1_advised <;> cases row.settings.reports <;> simp)
    (fun h0 => by cases h0) (fun _ h0 => by cases h0)
    (fun cs0 hold cs' l' => by
      exact slotInv_closed (row0 := row) (row1 := row1) hold hft (by rw [hrowF]) hclk
        (fun h0 => (Bool.or_eq_false_iff.1 h0).1) (fun h0 => (Bool.or_eq_false_iff.1 h0).1)
        hcold
        (by rw [hrowF, hIeq]) (by rw [hrowF, hIeq]) (by rw [hrowF, hIeq]) (by rw [hrowF, hIeq])
        (by rw [hrowF, hIeq]; exact ringWf_cleared hold.slot_wf.recv_ring)
        (by rw [hrowF, hIeq]; exact ringWf_cleared hold.slot_wf.send_ring)
        (by rw [hrowF]; exact runsInv_cleared _ _ _ _)
        (by rw [hrowF]; exact runsInv_cleared _ _ _ _)
        (by rw [hrowF, hIeq]) (by rw [hrowF, hIeq]) (by rw [hrowF, hIeq]) (by rw [hrowF, hIeq])
        (by rw [hrowF, hIeq]) (by rw [hrowF, hIeq]) (by rw [hrowF, hIeq]) (by rw [hrowF, hIeq])
        (by rw [hrowF, hIeq]) (by rw [hrowF, hIeq]) (by rw [hrowF]; rfl) (by rw [hrowF])
        (by rw [hrowF]; exact (TcpLayerTopCloseHelpers.coldMask_clear_deferred_iw _).1)
        (by rw [hrowF]) (by rw [hrowF]) (by rw [hrowF]) (by rw [hrowF]))
    (fun inc net hold hlast hrmi hnet htr0 htimes => by
      have hft4 := hold.slot_wf.connected
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hus, _, _, _, _, _, _,
        hps, _⟩ := hft4 hft
      have hrnow := hold.row_now_le
      rw [hnow] at hrnow
      have hss := hrmi.snd_sync hft (by have := p1 hft; omega)
      have hiss := p1 hft
      have hsyn_acked : (sndState inc.agreed inc.proto).synAcked = false ↔
          row.send.una = row.send.iss := by
        rw [hss.2.2.2.1]
        constructor
        · intro h0
          have hnlt : ¬ row.send.iss.val < row.send.una.val := by simpa using h0
          exact UScalar.eq_of_val_eq (by omega)
        · intro h0; rw [h0]; simp
      have hsyn_no_pa : row.send.una = row.send.iss →
          probesAnswered inc.agreed inc.proto = false := fun hsyn => by
        cases hpa : probesAnswered inc.agreed inc.proto
        · rfl
        · obtain ⟨_, hpaY⟩ := ((hrmi.alive_sync hft).2.2.1 hnot_tw).mpr hpa
          rw [hrmi.syn_probe_unanswered hft hsyn] at hpaY
          cases hpaY
      have hFp : 0 < seq.FAR.val := by rw [TcpLayerTopTimersTickRow.seq_FAR_nat]; decide
      have hguard : now = seq.FAR → row.user_timeout_ms ≠ seq.FAR →
          row.send.una.val < row.send.max.val →
          row.outstanding_since.val + row.user_timeout_ms.val ≠ seq.FAR.val := by
        intro hfar hne hm heq
        apply hnut.2
        have hutb : row.user_timeout_ms.val ≤ seq.FAR.val / 4 := by
          rcases hutms with h0 | h0
          · exact absurd h0 hne
          · exact h0.2
        have timeoutBelow : row.user_timeout_ms.val < seq.FAR.val := by omega
        have reached : row.user_timeout_ms.val ≤ seq.FAR.val - row.outstanding_since.val := by omega
        refine ⟨hfar, timeoutBelow, hft, hnot_tw, fun ⟨hw0, hpa, hlt⟩ =>
          hr2.2.2.2.2 ⟨fun he => by rw [he] at hlt; exact lt_irrefl _ hlt, hw0, hpa⟩, hm, ?_⟩
        rw [hfar]
        exact reached
      have hut_false : userTimeoutExpiredAt inc.agreed (entries inc.log) now.val = false :=
        TcpLayerTopTimersTickRow.userTimeoutExpiredAt_eq_false_of_not_reached now hrmi hft
          hnot_tw hiss p2 p3 hidle_iff (fun hon => (p10.2.2 hon).2)
          (fun hon hm => (hrmi.retrans_sync hft hm).2.1 hon) hnut.1 hguard
      have hece_ok : ∀ i x m, (entries inc.log)[i]? = some (.received x m) →
          x.d.action = .process → x.seg.header.flags.ece = true →
          ecnMayMark (proj ((entries inc.log).take i)) = true →
          reducedThisWindow inc.agreed ((entries inc.log).take i) = false →
          ∀ c, congestionNow ((entries inc.log).take i) = some c → c.cwnd ≤ c.smss →
          (∀ j, i < j → j < (entries inc.log).length → ∀ e', (entries inc.log)[j]? = some e' →
            (e'.ecnHoldExpiry? = none)) →
          (x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto inc.agreed (entries inc.log) i ≤
            (now.val : Rat) := by
        intro i x m hi ha hece hecn hred c hc hcwnd hno_te
        obtain ⟨_, hle⟩ := (hrmi.ecn_sync hft).2.2.2.2.2.2.2.1 hnot_tw i x m hi ha hece hecn
          hred c hc hcwnd hno_te
        have hrn : (row.timers.retransmit.val : Rat) ≤ (now.val : Rat) := by
          exact_mod_cast hret.1
        exact (ecnDeadline_le_of_finite hret.2 hle).trans hrn
      obtain ⟨logicalClock, countRead⟩ := retry inc hlast
      have counted := hr2.2.1
      have r1Limit : conn.R1_RETRANSMISSIONS.val = 3 := by rw [conn.R1_RETRANSMISSIONS]; rfl
      rw [r1Limit] at counted
      rw [countRead] at counted
      have countAfter : 4 ≤ retransmissionTimeouts inc.agreed
          (entries inc.log ++ [.timerExpired now.val]) (UInt32.ofNat row.send.una.val) := by
        omega
      have hcond := TcpLayerTopTimersRtoRfc.r2_timeout_close_of_logical_clock now hrmi hft
        hnot_tw hiss hmax p3 hr2sv hsyn_acked hsyn_no_pa hut_false hece_ok
        htimes logicalClock countAfter
        ⟨hr2.1, hr2.2.2⟩
      have flight : earliestOutstanding inc.agreed (proj (entries inc.log)) =
          some (UInt32.ofNat row.send.una.val) := by
        change earliestOutstanding inc.agreed inc.proto = _
        have found := TcpLayerTopTimersTickRow.earliestOutstanding_of_row
          hrmi hft hiss (Nat.le_of_lt hmax) p3
        rwa [ite_eq_left hmax] at found
      have position : earliestRtoPosition inc.agreed (entries inc.log) =
          some (UInt32.ofNat row.send.una.val) := by simp [earliestRtoPosition, flight]
      have wirePosition : ∀ y, earliestRtoPosition inc.agreed (entries inc.log) = some y →
          earliestOutstanding inc.agreed (proj (entries inc.log)) = some y := by
        intro y hy
        rw [position] at hy
        exact flight.trans hy
      have hr1_cond : ∃ y, outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
          reached inc.agreed (entries inc.log) y now.val
            (thresholds tcpEndpointConfig inc.agreed (entries inc.log) y).1 = true ∧
          probesAnswered inc.agreed (proj (entries inc.log)) = false := by
        obtain ⟨_, ⟨y, _, hpa, selected, _, _, _⟩, _⟩ := hcond.2
        rw [position] at selected
        obtain rfl := (Option.some.inj selected).symm
        refine ⟨_, TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding flight, ?_, hpa⟩
        have hth := TcpLayerTopTimersRtoRfc.thresholds_of_row hrmi hft hiss hmax hr2sv hsyn_acked
        dsimp only at hth
        rw [hth]
        change decide (3 ≤ retransmissionTimeouts inc.agreed (entries inc.log)
          (UInt32.ofNat row.send.una.val)) = true
        apply decide_eq_true
        rw [retransmissionTimeouts_snoc_timeout, position] at countAfter
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at countAfter
        split at countAfter <;> omega
      have hvalid : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
          inc.agreed (proj (entries inc.log) ++ [.closed now.val .timeout]) := by
        obtain ⟨_, _, hsla, hsofa⟩ := hrmi.state_sync hft
        exact validTraceUntimed_snoc_closed _ _ net 0 inc.agreed inc.proto now.val .timeout
          htr0.2.2.2.2.1 (TcpLayerTopHandshakeReclaim.entry_time_le_of_proj htimes)
          hrmi.not_ended hrmi.not_awaiting_rst hrmi.not_pending_abort
          (fun h1 h2 => by
            rw [hsla] at h1; rw [hsofa] at h2
            cases hs : row.state <;> simp [hs] at h1 h2)
          (fun h1 _ => by
            have h2 : timeWait inc.agreed inc.proto = false := hcond.1
            rw [h1] at h2; cases h2)
          hcond.1
      exact r2_close_entries_rfc (tcpLocalConfigOf config.receive_bytes) key net 0
        tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened now.val _ htr0
        hrmi.no_pending_obl htimes hrmi.no_abort_call hvalid hcond.2 wirePosition (fun _ => hr1_cond))
  exact ⟨_, hrel, hat, hown, by rw [hrowF, hIeq], by rw [hrowF, hIeq], by rw [hrowF], rfl, post⟩

/-- **The R2 abort of a row tick.** -/
theorem tick_row_r2_rel_with_timing
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l)
    (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hwake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (hnut : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar row now)
    (hret : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (hmax : row.send.una.val < row.send.max.val)
    (hr2 : R2Hit row now)
    (retry : R2RetryMatches laws l at_ row now)
    (hnsr : ¬ (row.state = .SynReceived ∧
      ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
        row.opened = conn.Opened.Passive))) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val true
        (match row.retrans.r1_advised, row.settings.reports with
          | false, conn.ReportSwitch.On => true | _, _ => false) true .timeout .aborted).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  refine tick_row_r2_rel_with_timing_cs hRel hR hRows oldNotBefore oldDue hnow hslot hmut hrun
    hwake hnut hret hmax hr2 (fun inc hlast => ?_) hnsr
  have hcl := (hRows.slot_wf at_ row hslot).closed
  have hli := (hRows.slot_wf at_ row hslot).listener
  have hft4 := (hRows.slot_wf at_ row hslot).connected
  have hft : HasFourTuple row.state := by
    have hcl' : row.state ≠ .Closed := fun h0 => by rw [(hcl h0).2.1] at hwake; exact lt_irrefl _ hwake.2
    have hli' : row.state ≠ .Listen := fun h0 => by rw [(hli h0).1] at hwake; exact lt_irrefl _ hwake.2
    cases hst : row.state <;> first | exact absurd hst hcl' | exact absurd hst hli' | trivial
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc0, last0, rmi0, _⟩ := hft4 hft
  rw [hlast] at last0
  obtain rfl := Option.some.inj last0
  exact retry inc rmi0

theorem tick_row_r2_rel_with_reads
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l)
    (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hwake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (hnut : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar row now)
    (hret : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (hmax : row.send.una.val < row.send.max.val)
    (hr2 : R2Hit row now)
    (retry : R2RetryMatches laws l at_ row now)
    (hnsr : ¬ (row.state = .SynReceived ∧
      ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
        row.opened = conn.Opened.Passive))) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val true
        (match row.retrans.r1_advised, row.settings.reports with
          | false, conn.ReportSwitch.On => true | _, _ => false) true .timeout .aborted).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨es, holds, atNow, own, gen, ends, state, events, cs', reads, rows, notBefore, due, other, _⟩ :=
    tick_row_r2_rel_with_timing hRel hR hRows oldNotBefore oldDue hnow hslot hmut hrun hwake hnut hret hmax hr2 retry hnsr
  exact ⟨es, holds, atNow, own, gen, ends, state, events, cs', reads, rows, notBefore, due, other⟩

theorem tick_row_r2_rel
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hwake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (hnut : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar row now)
    (hret : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (hmax : row.send.una.val < row.send.max.val)
    (hr2 : R2Hit row now)
    (retry : R2RetryMatches laws l at_ row now)
    (hnsr : ¬ (row.state = .SynReceived ∧
      ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
        row.opened = conn.Opened.Passive))) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed := by
  obtain ⟨cs, hR, hRows, oldNotBefore, oldDue⟩ := hRel.witness
  obtain ⟨es, relation, atNow, own, generation, ends, closed, _, _⟩ :=
    tick_row_r2_rel_with_reads hRel hR hRows oldNotBefore oldDue hnow hslot hmut hrun hwake hnut hret hmax hr2 retry hnsr
  exact ⟨es, relation, atNow, own, generation, ends, closed⟩

#print axioms tick_row_r2_rel_with_timing_cs
#print axioms tick_row_r2_rel_with_timing
#print axioms tick_row_r2_rel_with_reads


/-- The direct R2 close of the actual arrival tick (scoped to `cs`), including an unacknowledged SYN. -/
theorem tick_row_out_r2_with_timing_cs
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l)
    (oldDue : DueInv mem laws s cs l)
    (rel : TcpTopRel mem laws config key s l h) (clock : s.clock = now)
    (slot : SlotSome mem s at_ row)
    (wake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (notIdle : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar row now)
    (retransmit : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (outstanding : row.send.una.val < row.send.max.val)
    (reached : R2Hit row now)
    (retry : R2RetryMatchesCs cs at_ row now)
    (direct : ¬ (row.state = .SynReceived ∧
      ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
        row.opened = conn.Opened.Passive)))
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
        RowsInv mem laws config key (s') cs' (l ++ es) ∧
        NotBeforeInv mem laws (s') cs' (l ++ es) ∧
        DueInv mem laws (s') cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue hRows oldNotBefore oldDue slot
  have live := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv (Or.inl wake)
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows at_
  have mutableRead : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ =
      ok (some row, back) := by
    obtain ⟨_, _, _, slotRead⟩ := slot
    rw [read] at slotRead
    rw [readMut, ok_inj slotRead]
  obtain ⟨row1, actual⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst now inv live
  have run := (output_tick_bumped _ _ _ _ row now).trans actual
  have dispatch : (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ row.tw_at_far = true) := Or.inl wake
  have step : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    simpa [TickRun, dispatch] using run
  obtain ⟨es, holds, atNow, own, _, _, state, _, post⟩ :=
    tick_row_r2_rel_with_timing_cs rel hR hRows oldNotBefore oldDue clock slot mutableRead run wake notIdle retransmit outstanding reached retry direct
  have noListen : backToListen row.state row1.state = false := by
    rw [state]; cases row.state <;> rfl
  have selected := tick_row_for_take_spec mem s at_ now row row1 back mutableRead step
  rw [noListen] at selected
  simp only [Bool.false_eq_true, ↓reduceIte] at selected
  have installedEq : s' = raiseFlags row1 { s with rows := back (some row1) } :=
    congrArg Prod.snd (ok_inj (tick.symm.trans selected))
  refine ⟨TcpLayerTopTimersTickRelOut.tick_row_out_of_due slot mutableRead (Or.inl wake) step
      (Or.inr state) ⟨es, holds, atNow, own⟩ tick, es, ?_, atNow, own, ?_⟩
  · simpa only [installedEq] using holds
  · simpa only [installedEq] using post

/-- The direct R2 close of the actual arrival tick, including an unacknowledged SYN. -/
theorem tick_row_out_r2_with_timing
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l)
    (oldDue : DueInv mem laws s cs l)
    (rel : TcpTopRel mem laws config key s l h) (clock : s.clock = now)
    (slot : SlotSome mem s at_ row)
    (wake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (notIdle : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar row now)
    (retransmit : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (outstanding : row.send.una.val < row.send.max.val)
    (reached : R2Hit row now)
    (retry : R2RetryMatches laws l at_ row now)
    (direct : ¬ (row.state = .SynReceived ∧
      ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
        row.opened = conn.Opened.Passive)))
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
        RowsInv mem laws config key (s') cs' (l ++ es) ∧
        NotBeforeInv mem laws (s') cs' (l ++ es) ∧
        DueInv mem laws (s') cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  refine tick_row_out_r2_with_timing_cs hR hRows oldNotBefore oldDue rel clock slot wake notIdle
    retransmit outstanding reached (fun inc hlast => ?_) direct tick
  have hcl := (hRows.slot_wf at_ row slot).closed
  have hli := (hRows.slot_wf at_ row slot).listener
  have hft4 := (hRows.slot_wf at_ row slot).connected
  have hft : HasFourTuple row.state := by
    have hcl' : row.state ≠ .Closed := fun h0 => by rw [(hcl h0).2.1] at wake; exact lt_irrefl _ wake.2
    have hli' : row.state ≠ .Listen := fun h0 => by rw [(hli h0).1] at wake; exact lt_irrefl _ wake.2
    cases hst : row.state <;> first | exact absurd hst hcl' | exact absurd hst hli' | trivial
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc0, last0, rmi0, _⟩ := hft4 hft
  rw [hlast] at last0
  obtain rfl := Option.some.inj last0
  exact retry inc rmi0

theorem tick_row_out_r2_with_reads
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l)
    (oldDue : DueInv mem laws s cs l)
    (rel : TcpTopRel mem laws config key s l h) (clock : s.clock = now)
    (slot : SlotSome mem s at_ row)
    (wake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (notIdle : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar row now)
    (retransmit : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (outstanding : row.send.una.val < row.send.max.val)
    (reached : R2Hit row now)
    (retry : R2RetryMatches laws l at_ row now)
    (direct : ¬ (row.state = .SynReceived ∧
      ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
        row.opened = conn.Opened.Passive)))
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
        RowsInv mem laws config key (s') cs' (l ++ es) ∧
        NotBeforeInv mem laws (s') cs' (l ++ es) ∧
        DueInv mem laws (s') cs' (l ++ es) ∧
        ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨out, es, holds, atNow, own, cs', reads, rows, notBefore, due, other, _⟩ :=
    tick_row_out_r2_with_timing hR hRows oldNotBefore oldDue rel clock slot wake notIdle
      retransmit outstanding reached retry direct tick
  exact ⟨out, es, holds, atNow, own, cs', reads, rows, notBefore, due, other⟩

theorem tick_row_out_r2
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h) (clock : s.clock = now)
    (slot : SlotSome mem s at_ row)
    (wake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (notIdle : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar row now)
    (retransmit : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (outstanding : row.send.una.val < row.send.max.val)
    (reached : R2Hit row now)
    (retry : R2RetryMatches laws l at_ row now)
    (direct : ¬ (row.state = .SynReceived ∧
      ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
        row.opened = conn.Opened.Passive)))
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row now closed s'  := by
  obtain ⟨cs, hR, hRows, oldNotBefore, oldDue⟩ := rel.witness
  exact (tick_row_out_r2_with_reads hR hRows oldNotBefore oldDue rel clock slot wake notIdle retransmit outstanding reached retry direct tick).1

#print axioms tick_row_out_r2_with_timing_cs
#print axioms tick_row_out_r2_with_timing
#print axioms tick_row_out_r2_with_reads

/-- Before SYN acknowledgment, the R2 clock and limit come from the actual SYN send fold. -/
theorem tick_row_out_syn_r2
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h) (clock : s.clock = now)
    (slot : SlotSome mem s at_ row)
    (wake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (notIdle : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar row now)
    (retransmit : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (outstanding : row.send.una.val < row.send.max.val)
    (syn : row.send.una = row.send.iss)
    (elapsed : row.retrans.retry_since.val < seq.FAR.val ∧
      180000 ≤ now.val - row.retrans.retry_since.val)
    (counted : conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val)
    (retry : R2RetryMatches laws l at_ row now)
    (direct : ¬ (row.state = .SynReceived ∧
      ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
        row.opened = conn.Opened.Passive)))
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row now closed s' := by
  obtain ⟨cs, _, rows, notBefore, due⟩ := rel.witness
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore due slot
  have limit := inv.retrans_limits_wf
  apply tick_row_out_r2 rel clock slot wake notIdle retransmit outstanding ?_ retry direct tick
  simp only [R2Hit, syn, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    limit, ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true]
  exact ⟨elapsed.1, counted, by rw [TcpLayerTopTimersWake.far_val]; decide, elapsed.2⟩

/-- A SYN-SENT R2 expiry closes directly; its invariant supplies the unacknowledged SYN. -/
theorem tick_row_out_syn_sent_r2
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h) (clock : s.clock = now)
    (slot : SlotSome mem s at_ row) (state : row.state = .SynSent)
    (wake : row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val)
    (notIdle : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∧
      ¬ idleUtAtFar row now)
    (retransmit : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (outstanding : row.send.una.val < row.send.max.val)
    (elapsed : row.retrans.retry_since.val < seq.FAR.val ∧
      180000 ≤ now.val - row.retrans.retry_since.val)
    (counted : conn.R1_RETRANSMISSIONS.val < (rtoExpiryCount row).val)
    (retry : R2RetryMatches laws l at_ row now)
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row now closed s' := by
  obtain ⟨cs, _, rows, notBefore, due⟩ := rel.witness
  have inv := slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore due slot
  have live : HasFourTuple row.state := by rw [state]; trivial
  have syn := (inv.syn_una_iss_sync live).1 (Or.inl state)
  apply tick_row_out_syn_r2 rel clock slot wake notIdle retransmit outstanding syn elapsed counted retry ?_ tick
  rintro ⟨same, _⟩
  rw [state] at same
  cases same

end

end TcpLayerTopTimersTickCloseR2

#print axioms TcpLayerTopTimersTickCloseR2.tick_row_out_r2
#print axioms TcpLayerTopTimersTickCloseR2.tick_row_out_syn_r2
#print axioms TcpLayerTopTimersTickCloseR2.tick_row_out_syn_sent_r2
